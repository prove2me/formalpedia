-- Prove2me | solution 1 for GibbsCongestion.relaxed_logit_mixing
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T15:08:58.520961+00:00
-- url     : https://prove2.me/submissions/9f549b86-4254-4baa-aa90-5a59c9d848bd

import Theorems.hex_cf.hex_2a.Thm_GibbsCongestion_gibbs_inv_le
import Mathlib
import Definitions.hex_4f.hex_f8.Def_GibbsCongestion_IsEPFamily
import Definitions.hex_b4.hex_b7.Def_GibbsCongestion_gibbs
import Definitions.hex_11.hex_45.Def_GibbsCongestion_relaxedLogit
import Definitions.hex_75.hex_b7.Def_mm_mixing
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset
noncomputable section
namespace GC

variable {α : Type*} [Fintype α] [Nonempty α]
abbrev Op (α : Type*) := (α → ℝ) →ₗ[ℝ] (α → ℝ)
variable {L : Op α} {u v : α → ℝ}

def Pos (x : α → ℝ) := ∀ i, 0 < x i
def Strict (L : Op α) := ∀ x, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) → Pos (L x)
def Sym (L : Op α) := ∀ x y, x ⬝ᵥ L y = y ⬝ᵥ L x
def AF (L : Op α) := ∀ x y, Pos y →
  (x ⬝ᵥ L x) * (y ⬝ᵥ L y) ≤ (x ⬝ᵥ L y)^2

lemma Strict.pos (h : Strict L) (hu : Pos u) : Pos (L u) :=
  h _ (fun i => (hu i).le) ⟨Classical.arbitrary α,hu _⟩
lemma pdot (hu : Pos u) (hv : Pos v) : 0 < u ⬝ᵥ v :=
  Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) univ_nonempty

lemma shift (h : Sym L) (x y : α → ℝ) (c : ℝ) :
    (x - c • y) ⬝ᵥ L (x - c • y) = x ⬝ᵥ L x - 2*c*(x ⬝ᵥ L y) + c^2*(y ⬝ᵥ L y) := by
  rw [map_sub,map_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,h y x]
  simp only [smul_eq_mul]; ring

lemma af_core (s : Sym L) (p : Strict L) (f : (α → ℝ) →ₗ[ℝ] ℝ) (_hu : Pos u)
    (_hf : 0 < f u) (hn : ∀ x, f x = 0 → x ⬝ᵥ L x ≤ 0) : AF L := by
  have neg (x y : α → ℝ) (hy : Pos y) (hxy : x ⬝ᵥ L y = 0) : x ⬝ᵥ L x ≤ 0 := by
    have hyy := pdot hy (p.pos hy)
    have ne : f y ≠ 0 := fun e => hyy.not_ge (hn _ e)
    let c := f x / f y
    have a := hn (x-c • y) (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self])
    rw [shift s,hxy] at a
    nlinarith [mul_nonneg (sq_nonneg c) hyy.le]
  intro x y hy
  have hyy := pdot hy (p.pos hy)
  let c := (x ⬝ᵥ L y)/(y ⬝ᵥ L y)
  have hc : c*(y ⬝ᵥ L y) = x ⬝ᵥ L y := div_mul_cancel₀ _ hyy.ne'
  have a := neg (x-c • y) y hy (by rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,hc,sub_self])
  rw [shift s] at a
  have b := mul_le_mul_of_nonneg_right a hyy.le
  calc
    _ ≤ 2 * c * (x ⬝ᵥ L y) * (y ⬝ᵥ L y) - c^2 * (y ⬝ᵥ L y)^2 := by linarith
    _ = 2 * (c * (y ⬝ᵥ L y)) * (x ⬝ᵥ L y) - (c * (y ⬝ᵥ L y))^2 := by ring
    _ = _ := by rw [hc]; ring

def avgOp (L : Op α) (u : α → ℝ) : Op α where
  toFun x i := u i * L x i / L u i
  map_add' x y := by ext i; simp [mul_add,add_div]
  map_smul' c x := by ext i; simp; ring

lemma af_step (s : Sym L) (p : Strict L) (hu : Pos u)
    (loc : ∀ x, x ⬝ᵥ L x ≤ avgOp L u x ⬝ᵥ L x) : AF L := by
  let H := avgOp L u
  let f : (α → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun x => x ⬝ᵥ L u
    map_add' := fun x y => add_dotProduct ..
    map_smul' := fun c x => smul_dotProduct .. }
  have pu := p.pos hu
  have fu : 0 < f u := pdot hu pu
  have orth (x) : f (x-H x) = 0 := by
    rw [map_sub]
    change x ⬝ᵥ L u - H x ⬝ᵥ L u = 0
    rw [s x u,sub_eq_zero]
    exact sum_congr rfl (fun i _ => (div_mul_cancel₀ _ (pu i).ne').symm)
  have ker (x) (hx : x = H x) (zero : f x = 0) : x = 0 := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => x i / u i) univ_nonempty
    let c := x j / u j
    have h (i) : 0 ≤ (c • u - x) i := sub_nonneg.mpr ((div_le_iff₀ (hu i)).mp (hj i (mem_univ _)))
    have eq : c • u - x = 0 := by
      by_contra! hn
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      have b := p (c • u - x) h ⟨i,lt_of_le_of_ne (h i) (Ne.symm hi)⟩ j
      have a : x j = u j * L x j / L u j := congrFun hx j
      rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at b
      have ce : c*L u j = L x j := by
        change x j / u j * _ = _
        rw [div_mul_eq_mul_div,div_eq_iff (hu j).ne',← (div_eq_iff (pu j).ne').mp a.symm,mul_comm]
      linarith
    rw [← sub_eq_zero.mp eq,map_smul,smul_eq_mul] at zero
    rw [← sub_eq_zero.mp eq,(mul_eq_zero.mp zero).resolve_right fu.ne',zero_smul]
  let F : Op α := LinearMap.id - H + f.smulRight u
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    change x - H x + (f x) • u = 0 at hx
    have b := congrArg f hx
    rw [map_add,orth,map_smul,smul_eq_mul,zero_add,map_zero] at b
    have e := (mul_eq_zero.mp b).resolve_right fu.ne'
    rw [e,zero_smul,add_zero] at hx
    exact ker _ (sub_eq_zero.mp hx) e
  apply af_core s p f hu fu
  intro y hy
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) y
  change x - H x + (f x) • u = y at hx
  have b := congrArg f hx
  rw [map_add,orth,map_smul,smul_eq_mul,zero_add,hy] at b
  rw [(mul_eq_zero.mp b).resolve_right fu.ne',zero_smul,add_zero] at hx
  rw [← hx,map_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,s x (H x)]
  suffices a : H x ⬝ᵥ L (H x) ≤ H x ⬝ᵥ L x by
    have h : x ⬝ᵥ L x ≤ H x ⬝ᵥ L x := loc x
    linarith
  let z := H x
  let w := fun i => z i ^ 2 / u i
  have ub (i) : 2*z i*L z i ≤ w i * L u i + u i * L w i := by
    let q := w i • u + u i • w - (2*z i) • z
    have nn (j) : 0 ≤ q j := by
      simp only [q,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,w]
      have hi := hu i
      have hj := hu j
      field_simp
      nlinarith [sq_nonneg (z i * u j - z j * u i)]
    have b : 0 ≤ L q i := by
      by_cases e : q = 0
      · simp [e]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp e
      exact (p _ nn ⟨j,lt_of_le_of_ne (nn j) (Ne.symm hj)⟩ i).le
    simp only [q,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at b
    linarith
  have b : 2 * (z ⬝ᵥ L z) ≤ w ⬝ᵥ L u + u ⬝ᵥ L w := by
    simp only [dotProduct,mul_sum,← sum_add_distrib,← mul_assoc]
    exact sum_le_sum (fun i _ => ub i)
  have e : w ⬝ᵥ L u = z ⬝ᵥ L x := by
    apply sum_congr rfl
    intro i _
    change (u i * L x i / L u i)^2 / u i * L u i = (u i * L x i / L u i) * L x i
    have hu' := hu i
    have pu' := pu i
    field_simp
  rw [s u w,e] at b
  change z ⬝ᵥ L z ≤ z ⬝ᵥ L x
  linarith
end GC
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
namespace GC
variable {ι : Type} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {w : (ι → α) → ℝ} {i j k : ι}

def rot (i j : ι) (s : ι → α) := s ∘ Equiv.swap i j
lemma rot2 (i j : ι) (s : ι → α) : rot i j (rot i j s) = s := by
  ext a; simp [rot]
lemma rsum (i j : ι) (f : (ι → α) → ℝ) :
    (∑ s, f (rot i j s)) = ∑ s, f s :=
  Equiv.sum_comp (⟨rot i j,rot i j,rot2 i j,rot2 i j⟩ : (ι → α) ≃ (ι → α)) f

def Inv (w : (ι → α) → ℝ) (i j : ι) := ∀ s, w (rot i j s) = w s
def slice (w : (ι → α) → ℝ) (i : ι) (a : α) (s : ι → α) := if s i = a then w s else 0

lemma splitSum (w : (ι → α) → ℝ) (i : ι) (f : (ι → α) → ℝ) :
    ∑ a, ∑ s, slice w i a s * f s = ∑ s, w s * f s := by
  rw [sum_comm]
  simp [slice,ite_mul]

def form (w : (ι → α) → ℝ) (i j : ι) : Op α where
  toFun y a := ∑ s, slice w i a s * y (s j)
  map_add' x y := by ext a; simp [mul_add,sum_add_distrib]
  map_smul' c x := by ext a; simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring

lemma eval (w : (ι → α) → ℝ) (i j : ι) (x y : α → ℝ) :
    x ⬝ᵥ form w i j y = ∑ s, w s * (x (s i) * y (s j)) := by
  change ∑ a, x a * (∑ s, slice w i a s * y (s j)) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  simp only [slice,ite_mul,mul_ite,zero_mul,mul_zero]
  simp [mul_left_comm]

lemma sym_form (h : Inv w i j) : Sym (form w i j) := by
  intro x y
  rw [eval,eval,← rsum i j (fun s => w s * (x (s i)*y (s j)))]
  apply sum_congr rfl
  intro s _
  rw [h]
  simp [rot,mul_comm]

lemma strict_form (nn : ∀ s, 0 ≤ w s)
    (h : ∀ a b, ∃ s, 0 < w s ∧ s i = a ∧ s j = b) : Strict (form w i j) := by
  rintro x hx ⟨b,hb⟩ a
  obtain ⟨s,hs,ha,hj⟩ := h a b
  apply sum_pos'
  · intro t _
    exact mul_nonneg (by unfold slice; split_ifs; exact nn _; exact le_rfl) (hx _)
  exact ⟨s,mem_univ _,mul_pos (by simpa [slice,ha] using hs) (hj.symm ▸ hb)⟩

lemma local_step [Nonempty α] (hij : Inv w i j) (hik : Inv w i k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (nn : ∀ s, 0 ≤ w s)
    (full : ∀ a b, ∃ s, 0 < w s ∧ s i = a ∧ s j = b)
    (localAF : ∀ a, AF (form (slice w i a) j k)) (u : α → ℝ) (hu : Pos u) :
    AF (form (fun s => w s * u (s k)) i j) := by
  let L := form (fun s => w s * u (s k)) i j
  have sy : Sym L := by
    apply sym_form
    intro s
    dsimp
    rw [hij]; simp [rot,Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm]
  have pp : Strict L := strict_form (fun s => mul_nonneg (nn s) (hu _).le) (by
    intro a b
    obtain ⟨s,hs,h1,h2⟩ := full a b
    exact ⟨s,mul_pos hs (hu _),h1,h2⟩)
  apply af_step sy pp hu
  intro x
  let B (a : α) := form (slice w i a) j k
  have e (v : α → ℝ) (a) : v ⬝ᵥ B a u = L v a := by
    unfold B; rw [eval]
    change _ = ∑ s, slice (fun s => w s * u (s k)) i a s * v (s j)
    apply sum_congr rfl
    intro s _
    unfold slice
    split_ifs <;> ring
  have eq : x ⬝ᵥ L x = ∑ a, u a * (x ⬝ᵥ B a x) := by
    unfold L B
    simp_rw [eval,mul_sum]
    rw [← rsum i k (fun s => w s * u (s k) * (x (s i)*x (s j))),sum_comm (s:=univ) (t:=univ) (f:=fun a s => u a * (slice w i a s * (x (s j)*x (s k))))]
    apply sum_congr rfl
    intro s _
    rw [hik]
    simp only [slice,ite_mul,mul_ite,zero_mul,mul_zero]
    simp [rot,Equiv.swap_apply_of_ne_of_ne ij.symm jk]
    <;> ring
  rw [eq]
  apply sum_le_sum
  intro a _
  have le : (x ⬝ᵥ B a x) * (u ⬝ᵥ B a u) ≤ (x ⬝ᵥ B a u)^2 := localAF a x u hu
  rw [e,e] at le
  change _ ≤ u a * L x a / L u a * L x a
  rw [div_mul_eq_mul_div,le_div_iff₀ (pp.pos hu a)]
  nlinarith [mul_le_mul_of_nonneg_left le (hu a).le]
end GC
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace GC
variable {ι : Type} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
    {W : (ι → α) → ℝ} {b : ι → α} {I J : Finset ι} {i j k : ι}

def fits (I : Finset ι) (b s : ι → α) := ∀ l, l ∉ I → s l = b l
open Classical in
def cyl (W : (ι → α) → ℝ) (I : Finset ι) (b s : ι → α) :=
  if fits I b s then W s else 0

def PairwiseAF (W : (ι → α) → ℝ) :=
  ∀ i j, i ≠ j → ∀ b, AF (form (cyl W {i,j} b) i j)

structure Game (W : (ι → α) → ℝ) : Prop where
  pos : Pos W
  sym : ∀ i j, Inv W i j
  af : PairwiseAF W

lemma cyl_nn (h : Pos W) (I : Finset ι) (b s : ι → α) : 0 ≤ cyl W I b s := by
  unfold cyl; split
  · exact (h s).le
  exact le_rfl

lemma cyl_pos (h : Pos W) (I : Finset ι) (b : ι → α) : 0 < cyl W I b b := by
  simpa [cyl,fits] using h b

lemma cyl_slice (W : (ι → α) → ℝ) (hi : i ∈ I) (b : ι → α) (a : α) :
    slice (cyl W I b) i a = cyl W (I.erase i) (Function.update b i a) := by
  funext s
  have h : fits (I.erase i) (Function.update b i a) s ↔ s i = a ∧ fits I b s := by
    constructor
    · intro p
      refine ⟨by simpa using p i (by simp),?_⟩
      intro j hj
      have ji : j ≠ i := by rintro rfl; contradiction
      simpa [ji] using p j (by simp [hj])
    rintro ⟨e,q⟩ j hj
    by_cases l : j = i
    · simpa [l] using e
    rw [Function.update_of_ne l]
    exact q j (fun p => hj (mem_erase.mpr ⟨l,p⟩))
  simp only [slice,cyl,h]
  split_ifs <;> tauto

lemma cyl_inv (s : Inv W i j) (hi : i ∈ I) (hj : j ∈ I) (b : ι → α) :
    Inv (cyl W I b) i j := by
  intro x
  have h : fits I b (rot i j x) ↔ fits I b x := by
    unfold fits
    apply forall_congr'
    intro l
    by_cases hl : l ∈ I
    · simp [hl]
    have li : l ≠ i := by rintro rfl; contradiction
    have lj : l ≠ j := by rintro rfl; contradiction
    simp [rot,Equiv.swap_apply_of_ne_of_ne li lj]
  unfold cyl; rw [s x]; split_ifs <;> tauto

lemma cyl_full (p : Pos W) (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) (b : ι → α)
    (a c : α) : ∃ s, 0 < cyl W I b s ∧ s i = a ∧ s j = c := by
  let s := Function.update (Function.update b i a) j c
  have h : fits I b s := by
    intro l hl
    have li : l ≠ i := by rintro rfl; contradiction
    have lj : l ≠ j := by rintro rfl; contradiction
    simp [s,li,lj]
  exact ⟨s,by simpa [cyl,h] using p s,by simp [s,ne],by simp [s]⟩

def wt (w : (ι → α) → ℝ) (J : Finset ι) (z : α → ℝ) (s : ι → α) :=
  w s * ∏ l ∈ J, z (s l)

lemma wt_inv (s : Inv W i j) (hi : i ∉ J) (hj : j ∉ J) (z : α → ℝ) :
    Inv (wt W J z) i j := by
  intro x
  simp only [wt,s x]
  congr 1
  apply prod_congr rfl
  intro l hl
  have li : l ≠ i := by rintro rfl; contradiction
  have lj : l ≠ j := by rintro rfl; contradiction
  simp [rot,Equiv.swap_apply_of_ne_of_ne li lj]

lemma cyl_af (h : Game W) (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) (b : ι → α)
    (sub : J ⊆ I) (ni : i ∉ J) (nj : j ∉ J) (z : α → ℝ) (hz : Pos z) :
    AF (form (wt (cyl W I b) J z) i j) := by
  induction I using Finset.strongInductionOn generalizing i j b J with
  | _ I ih =>
    by_cases e : I = {i,j}
    · have eJ : J = ∅ := by
        ext k
        have hh := @sub k
        rw [e] at hh
        simp only [mem_insert,mem_singleton] at hh
        simp; grind
      subst I
      rw [eJ,show wt (cyl W {i,j} b) ∅ z = cyl W {i,j} b by ext; simp [wt]]
      exact h.af i j ne b
    obtain ⟨k,hk,ik,jk⟩ : ∃ k ∈ I, i ≠ k ∧ j ≠ k := by
      by_contra! g
      apply e
      ext k
      simp only [mem_insert,mem_singleton]
      grind
    let U := J.erase k
    let w := wt (cyl W I b) U z
    let u : α → ℝ := if k ∈ J then z else fun _ => 1
    have hu : Pos u := by unfold u; split; exact hz; exact fun _ => one_pos
    have eq : wt (cyl W I b) J z = fun s => w s * u (s k) := by
      ext s
      by_cases p : k ∈ J
      · simp only [wt,w,U,u,if_pos p,mul_assoc,prod_erase_mul _ _ p]
      simp [wt,w,U,u,p]
    rw [eq]
    have ui : i ∉ U := fun p => ni (mem_of_mem_erase p)
    have uj : j ∉ U := fun p => nj (mem_of_mem_erase p)
    have uk : k ∉ U := by simp [U]
    have pp (s : ι → α) : 0 < ∏ l ∈ U, z (s l) := prod_pos (fun _ _ => hz _)
    apply local_step (wt_inv (cyl_inv (h.sym _ _) hi hj b) ui uj z)
      (wt_inv (cyl_inv (h.sym _ _) hi hk b) ui uk z) ne ik jk
      (fun s => mul_nonneg (cyl_nn h.pos _ _ _) (pp s).le) _ _ _ hu
    · intro a c
      obtain ⟨s,hs,p,q⟩ := cyl_full h.pos hi hj ne b a c
      exact ⟨s,mul_pos hs (pp s),p,q⟩
    intro a
    have l : slice w i a = wt (cyl W (I.erase i) (Function.update b i a)) U z := by
      rw [← cyl_slice W hi]
      ext s; simp [w,slice,wt,ite_mul]
    rw [l]
    exact ih (I.erase i) (erase_ssubset hi) (mem_erase.mpr ⟨ne.symm,hj⟩)
      (mem_erase.mpr ⟨ik.symm,hk⟩) jk _ (fun l hl => mem_erase.mpr
        ⟨by rintro rfl; contradiction,sub (mem_of_mem_erase hl)⟩) uj uk
end GC
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace GC
variable {ι : Type} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
    {W w : (ι → α) → ℝ} {b : ι → α} {I J : Finset ι} {i j k : ι}

def mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) := ∑ s, w s
def val {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) := ∑ s, w s * f s
def mean {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) := val w f / mass w

lemma mp (p : Pos W) (I : Finset ι) (b : ι → α) : 0 < mass (cyl W I b) :=
  sum_pos' (fun s _ => cyl_nn p _ _ _) ⟨b,mem_univ _,cyl_pos p I b⟩
lemma mass_wt_pos (p : Pos W) (I : Finset ι) (b : ι → α) (J : Finset ι) {z : α → ℝ}
    (hz : Pos z) : 0 < mass (wt (cyl W I b) J z) :=
  sum_pos' (fun _ _ => mul_nonneg (cyl_nn p _ _ _) (prod_nonneg (fun _ _ => (hz _).le)))
    ⟨b,mem_univ _,mul_pos (cyl_pos p I b) (prod_pos (fun _ _ => hz _))⟩

lemma ins (w : (ι → α) → ℝ) (ni : i ∉ J) (z : α → ℝ) :
    mass (wt w (insert i J) z) = val (wt w J z) (fun s => z (s i)) := by
  unfold mass val wt
  apply sum_congr rfl
  intro s _
  rw [prod_insert ni]; ring

lemma val_inv (h : Inv w i j) (z : α → ℝ) :
    val w (fun s => z (s i)) = val w (fun s => z (s j)) := by
  unfold val
  rw [← rsum i j (fun s => w s * z (s i))]
  exact sum_congr rfl (fun s _ => by rw [h]; simp [rot])

lemma prod_step (h : Game W) (b : ι → α) {z : α → ℝ} (hz : Pos z)
    (h1 : ∀ i ∈ I, val (cyl W I b) (fun s => z (s i)) = mass (cyl W I b))
    (sub : J ⊆ I) (hi : i ∈ I) (ni : i ∉ J) :
    mass (wt (cyl W I b) (insert i J) z) ≤ mass (wt (cyl W I b) J z) := by
  induction J using Finset.induction_on generalizing i with
  | empty =>
    rw [ins _ ni]
    simpa [show wt (cyl W I b) ∅ z = cyl W I b by ext; simp [wt]] using (h1 i hi).le
  | @insert j J nj ih =>
    have ji := (insert_subset_iff.mp sub).1
    have sub' := (insert_subset_iff.mp sub).2
    simp only [mem_insert,not_or] at ni
    obtain ⟨ne,ni'⟩ := ni
    have ni : i ∉ insert j J := by simp [ne,ni']
    let w := wt (cyl W I b) J z
    have af := cyl_af h hi ji ne b sub' ni' nj z hz z (fun _ => 1) (fun _ => one_pos)
    have a : z ⬝ᵥ form w i j z = mass (wt (cyl W I b) (insert i (insert j J)) z) := by
      rw [eval]; unfold mass w wt
      apply sum_congr rfl
      intro s _
      rw [prod_insert ni,prod_insert nj]; ring
    have c : (fun _ => (1:ℝ)) ⬝ᵥ form w i j (fun _ => 1) = mass w := by
      simp [eval,mass]
    have f : z ⬝ᵥ form w i j (fun _ => 1) = mass (wt (cyl W I b) (insert j J) z) := by
      rw [eval,ins _ nj,← val_inv (wt_inv (cyl_inv (h.sym _ _) hi ji b) ni' nj z)]
      simp [val,w]
    rw [a,c,f] at af
    have l := ih sub' ji nj
    have p := mass_wt_pos h.pos I b (insert j J) hz
    apply le_of_mul_le_mul_right _ (mass_wt_pos h.pos I b J hz)
    exact af.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left l p.le)

lemma prod_bound (h : Game W) (b : ι → α) {z : α → ℝ} (hz : Pos z)
    (h1 : ∀ i ∈ I, val (cyl W I b) (fun s => z (s i)) = mass (cyl W I b)) :
    val (cyl W I b) (fun s => ∏ i ∈ I, z (s i)) ≤ mass (cyl W I b) := by
  suffices ∀ J ⊆ I, mass (wt (cyl W I b) J z) ≤ mass (cyl W I b) from this _ (Subset.refl _)
  intro J
  induction J using Finset.induction_on with
  | empty => simp [mass,wt]
  | @insert i J ni ih =>
    intro l
    obtain ⟨hi,s⟩ := insert_subset_iff.mp l
    exact (prod_step h b hz h1 s hi ni).trans (ih s)
end GC
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Finset GibbsCongestion
noncomputable section
namespace GC
variable {E : Type*} {α : Type*} [DecidableEq E] [DecidableEq α] {P Q : Finset (Finset E)}
def overlap (b : E → ℝ) (x y : Finset E) := ∏ e ∈ x ∩ y, b e
def quad (b : E → ℝ) (s : Finset α) (a : α → ℝ) (f : α → Finset E) :=
  ∑ i ∈ s, ∑ j ∈ s, a i * a j * (1 - overlap b (f i) (f j))

lemma arc_mem {x : Finset E} (hx : x ∈ P) : x ⊆ P.sup id := le_sup (f:=id) hx
lemma no_common (b : E → ℝ) (h : Disjoint (P.sup id) (Q.sup id))
    {x y : Finset E} (hx : x ∈ P) (hy : y ∈ Q) : overlap b x y = 1 := by
  have l : Disjoint x y := h.mono (arc_mem hx) (arc_mem hy)
  simp [overlap,disjoint_iff_inter_eq_empty.mp l]

lemma split_quad (b : E → ℝ) (s t : Finset α) (a : α → ℝ) (f : α → Finset E)
    (d : Disjoint s t) (hs : ∀ i ∈ s, f i ∈ P) (ht : ∀ i ∈ t, f i ∈ Q)
    (h : Disjoint (P.sup id) (Q.sup id)) :
    quad b (s ∪ t) a f = quad b s a f + quad b t a f := by
  unfold quad
  simp_rw [sum_union d,sum_add_distrib]
  have z1 : (∑ i ∈ s, ∑ j ∈ t, a i * a j * (1-overlap b (f i) (f j))) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => by rw [no_common b h (hs i hi) (ht j hj)]; ring
  have z2 : (∑ i ∈ t, ∑ j ∈ s, a i * a j * (1-overlap b (f i) (f j))) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => by rw [no_common b h.symm (ht i hi) (hs j hj)]; ring
  rw [z1,z2,add_zero,zero_add]

lemma qconst (s : Finset α) (a : α → ℝ) (c : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, a i * a j * c) = (∑ i ∈ s, a i)^2 * c := by
  simp only [sq,sum_mul,mul_sum]; rw [sum_comm]

lemma psd (b : E → ℝ) (hb : ∀ e, 0 ≤ b e ∧ b e ≤ 1)
    (ep : IsEPFamily P) (s : Finset α) (a : α → ℝ) (f : α → Finset E)
    (hf : ∀ i ∈ s, f i ∈ P) : 0 ≤ quad b s a f := by
  induction ep generalizing s f with
  | arc e =>
    have q : quad b s a f = (∑ i ∈ s,a i)^2*(1-b e) := by
      rw [← qconst]
      exact sum_congr rfl (fun i hi => sum_congr rfl fun j hj => by
        simp [mem_singleton.mp (hf _ hi),mem_singleton.mp (hf _ hj),overlap])
    rw [q]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hb _).2)
  | @parallel P Q _ _ hd ih jh =>
    let L := s.filter (fun i => f i ∈ P)
    let R := s.filter (fun i => f i ∉ P)
    have hl : ∀ i ∈ L, f i ∈ P := fun _ hi => (mem_filter.mp hi).2
    have hr : ∀ i ∈ R, f i ∈ Q := fun i hi =>
      (mem_union.mp (hf i (mem_filter.mp hi).1)).resolve_left (mem_filter.mp hi).2
    have l : L ∪ R = s := by ext; simp [L,R]; tauto 
    have d : Disjoint L R := by rw [disjoint_left]; simp [L,R]; tauto
    rw [← l,split_quad b L R a f d hl hr hd]
    exact add_nonneg (ih L f hl) (jh R f hr)
  | @series P e _ he ih =>
    let g (i : α) := (f i).erase e
    have aux (i) (hi : i ∈ s) : g i ∈ P ∧ f i = insert e (g i) := by
      obtain ⟨x,hx,h⟩ := mem_image.mp (hf i hi)
      have n : e ∉ x := fun p => he (arc_mem hx p)
      unfold g
      rw [← h,erase_insert n]
      exact ⟨hx,rfl⟩
    have q : quad b s a f = (∑ i ∈ s, a i)^2 * (1-b e) + b e * quad b s a g := by
      rw [← qconst]
      unfold quad
      simp only [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have o : overlap b (f i) (f j) = b e * overlap b (g i) (g j) := by
        unfold overlap
        have l : f i ∩ f j = insert e (g i ∩ g j) := by
          rw [(aux i hi).2,(aux j hj).2]
          ext; simp; tauto
        rw [l,prod_insert (by simp [g])]
      rw [o]; ring
    rw [q]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hb _).2))
      (mul_nonneg (hb e).1 (ih s g (fun i hi => (aux i hi).1)))

lemma neg_overlap (b : E → ℝ) (hb : ∀ e, 0 ≤ b e ∧ b e ≤ 1) (ep : IsEPFamily P)
    (a : P → ℝ) (h : ∑ i,a i = 0) :
    (∑ i, ∑ j, a i * a j * overlap b i j) ≤ 0 := by
  have l := psd b hb ep univ a Subtype.val (fun i _ => i.property)
  unfold quad at l
  simp only [mul_sub,sum_sub_distrib] at l
  rw [qconst,h] at l
  linarith
end GC

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open Finset GibbsCongestion
noncomputable section
namespace GC
variable {ι : Type} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

def duo (s : ι → α) (i j : ι) (x y : α) := Function.update (Function.update s i x) j y

lemma pair_sum (W : (ι → α) → ℝ) {i j : ι} (ne : i ≠ j) (s : ι → α) (f g : α → ℝ) :
    f ⬝ᵥ form (cyl W {i,j} s) i j g = ∑ x, ∑ y, W (duo s i j x y) * (f x * g y) := by
  classical
  rw [eval,← Fintype.sum_prod_type (fun p : α × α => W (duo s i j p.1 p.2) * (f p.1 * g p.2))]
  have eq : ∑ x, cyl W {i,j} s x * (f (x i)*g (x j)) =
      ∑ x ∈ univ.filter (fits {i,j} s), W x * (f (x i)*g (x j)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    unfold cyl
    split_ifs <;> simp_all
  rw [eq]
  refine sum_bij' (fun b _ => (b i,b j)) (fun p _ => duo s i j p.1 p.2)
    (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro p _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro k hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    simp [duo,hk.1,hk.2]
  · intro b hb
    funext k
    by_cases h : k = j
    · simp [duo,h]
    by_cases l : k = i
    · simp [duo,l,ne]
    simpa [duo,h,l] using ((mem_filter.mp hb).2 k (by simp [h,l])).symm
  · intro p _; simp [duo,ne]
  intro b hb
  have eq : duo s i j (b i) (b j) = b := by
    funext k
    by_cases h : k = j
    · simp [duo,h]
    by_cases l : k = i
    · simp [duo,l,ne]
    simpa [duo,h,l] using ((mem_filter.mp hb).2 k (by simp [h,l])).symm
  simp only [eq]

variable {E : Type*} [Fintype E] [DecidableEq E] {P : Finset (Finset E)}
  {n : ℕ} {i j : Fin n} {c : E → ℕ → ℝ} {T : ℝ}

def rest (s : Fin n → P) (i j : Fin n) (e : E) :=
  ∑ k ∈ (univ.erase i).erase j, if e ∈ (s k : Finset E) then 1 else (0:ℕ)

lemma load_duo (s : Fin n → P) (ne : i ≠ j) (x y : P) (e : E) :
    resourceLoad (duo s i j x y) e = rest s i j e +
      (if e ∈ (x : Finset E) then 1 else 0) + (if e ∈ (y : Finset E) then 1 else 0) := by
  unfold resourceLoad
  rw [card_filter,← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)]
  have h : (∑ k ∈ (univ.erase i).erase j, if e ∈ ((duo s i j x y) k : Finset E) then 1 else (0:ℕ)) =
      rest s i j e := by
    apply sum_congr rfl
    intro k hk
    simp only [mem_erase] at hk
    simp [duo,hk.1,hk.2.1]
  rw [h]
  simp [duo,ne,add_right_comm]

lemma cost2 (d : ℕ → ℝ) (l : ℕ) (p q : Prop) [Decidable p] [Decidable q] :
    (∑ k ∈ Icc 1 (l + (if p then 1 else 0) + (if q then 1 else 0)), d k) =
    (∑ k ∈ Icc 1 l, d k) + (if p then d (l+1) else 0) + (if q then d (l+1) else 0) +
    (if p ∧ q then d (l+2) - d (l+1) else 0) := by
  by_cases h : p <;> by_cases g : q <;> simp [h,g,sum_Icc_succ_top] <;> ring

lemma factor (s : Fin n → P) (ne : i ≠ j) (hc : ∀ e, Monotone (c e)) (ht : 0 ≤ T) :
    ∃ (C : ℝ) (u : P → ℝ) (b : E → ℝ), 0 < C ∧ Pos u ∧ (∀ e, 0 ≤ b e ∧ b e ≤ 1) ∧
      ∀ x y : P, Real.exp (-T * potential c (duo s i j x y)) = C * u x * u y * overlap b x y := by
  let l := rest s i j
  let D := ∑ e, ∑ k ∈ Icc 1 (l e), c e k
  let a (x : P) := ∑ e : E, if e ∈ (x : Finset E) then c e (l e+1) else 0
  let d (e : E) := c e (l e+2) - c e (l e+1)
  refine ⟨Real.exp (-T*D),fun x => Real.exp (-T*a x),fun e => Real.exp (-T*d e),
    Real.exp_pos _,fun _ => Real.exp_pos _,fun e => ⟨(Real.exp_pos _).le,?_⟩,?_⟩
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_nonneg.mpr (hc e (by omega))))
  intro x y
  have h : potential c (duo s i j x y) =
      D + a x + a y + ∑ e ∈ (x : Finset E) ∩ y, d e := by
    unfold potential D a
    rw [show (x : Finset E) ∩ y = univ.filter (fun e => e ∈ (x : Finset E) ∧ e ∈ (y : Finset E)) by ext; simp,
      sum_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [load_duo s ne,cost2]
  rw [h]
  unfold overlap
  rw [← Real.exp_sum,← mul_sum]
  simp only [mul_add,Real.exp_add]
end GC
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Finset GibbsCongestion
noncomputable section
namespace GC
variable {E : Type*} [Fintype E] [DecidableEq E] {P : Finset (Finset E)} [Nonempty P]
  {n : ℕ} {i j : Fin n} {c : E → ℕ → ℝ} {T : ℝ}

def Z (P : Finset (Finset E)) (n : ℕ) (c : E → ℕ → ℝ) (T : ℝ) :=
  ∑ s : Fin n → P, Real.exp (-T * potential c s)
lemma Zpos : 0 < Z P n c T := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
lemma gpos : Pos (gibbs P n c T) := fun _ => div_pos (Real.exp_pos _) Zpos
lemma gsum : mass (gibbs P n c T) = 1 := by
  unfold mass gibbs
  rw [← sum_div]
  exact div_self Zpos.ne'

lemma ginv : Inv (gibbs P n c T) i j := by
  intro s
  have eq (e) : resourceLoad (rot i j s) e = resourceLoad s e := by
    unfold resourceLoad
    rw [card_filter,card_filter]
    exact Equiv.sum_comp (Equiv.swap i j) (fun k => if e ∈ (s k : Finset E) then 1 else (0:ℕ))
  simp [gibbs,potential,eq]

lemma game (ep : IsEPFamily P) (hc : ∀ e, Monotone (c e)) (ht : 0 ≤ T) :
    Game (gibbs P n c T) := by
  refine ⟨gpos,fun _ _ => ginv,?_⟩
  intro i j ne s
  let W := gibbs P n c T
  let w := cyl W {i,j} s
  obtain ⟨C,u,b,hC,hu,hb,eq⟩ := factor s ne hc ht
  let f : (P → ℝ) →ₗ[ℝ] ℝ := {
    toFun x := x ⬝ᵥ u
    map_add' := fun _ _ => add_dotProduct ..
    map_smul' := fun _ _ => smul_dotProduct .. }
  have hi : i ∈ ({i,j} : Finset _) := by simp
  have hj : j ∈ ({i,j} : Finset _) := by simp
  apply af_core (sym_form (cyl_inv ginv hi hj s))
    (strict_form (cyl_nn gpos _ _) (cyl_full gpos hi hj ne s))
    f (u:=u) hu (pdot hu hu)
  intro x hx
  rw [pair_sum _ ne]
  let a := fun i => x i * u i
  have l := neg_overlap b hb ep a hx
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos (div_pos hC (Zpos (P:=P) (n:=n) (c:=c) (T:=T))).le l)
  simp only [mul_sum]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  change Real.exp (-T * potential c (duo s i j p q)) / Z P n c T * _ = _
  rw [eq]; unfold a; ring
end GC
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open Finset Real
noncomputable section
namespace GC
variable {Ω : Type*} [Fintype Ω] {w g f D : Ω → ℝ} {x y z a b : ℝ}

structure Law (w : Ω → ℝ) : Prop where
  nn : ∀ s, 0 ≤ w s
  pos : 0 < mass w

lemma Law.mean_pos (h : Law w) (hg : Pos g) : 0 < mean w g := by
  apply div_pos _ h.pos
  have e : ∃ s, 0 < w s := by
    by_contra! l
    have a : mass w ≤ 0 := sum_nonpos (fun s _ => l s)
    exact h.pos.not_ge a
  obtain ⟨s,hs⟩ := e
  exact sum_pos' (fun i _ => mul_nonneg (h.nn _) (hg _).le) ⟨s,mem_univ _,mul_pos hs (hg _)⟩

lemma Law.scale (h : Law w) (g : Ω → ℝ) : mass w * mean w g = val w g :=
  mul_div_cancel₀ _ h.pos.ne'
lemma val_const (w : Ω → ℝ) (a : ℝ) : val w (fun _ => a) = mass w * a := (sum_mul ..).symm
lemma Law.mean_const (h : Law w) (a : ℝ) : mean w (fun _ => a) = a := by
  rw [mean,val_const,mul_div_cancel_left₀ _ h.pos.ne']

def kl (x y : ℝ) := x * (log x - log y) - x + y
def gain (x y z : ℝ) := x * (log y - log z) - y + z
def dev (w g f : Ω → ℝ) := val w (fun s => kl (g s) (f s))
def ent (w g : Ω → ℝ) := dev w g (fun _ => mean w g)

lemma kl_nn (hx : 0 < x) (hy : 0 < y) : 0 ≤ kl x y := by
  have a := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at a
  have b := mul_le_mul_of_nonneg_right a hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at b
  unfold kl; linarith

lemma dev_nn (h : Law w) (hg : Pos g) (hf : Pos f) : 0 ≤ dev w g f :=
  sum_nonneg (fun _ _ => mul_nonneg (h.nn _) (kl_nn (hg _) (hf _)))
lemma ent_nn (h : Law w) (hg : Pos g) : 0 ≤ ent w g :=
  dev_nn h hg (fun _ => h.mean_pos hg)

lemma tangent (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    x * (log a - log b) - y * (a/b) + y ≤ kl x y := by
  have h := kl_nn hx (mul_pos hy (div_pos ha hb))
  unfold kl at *
  rw [log_mul hy.ne' (div_pos ha hb).ne',log_div ha.ne' hb.ne'] at h
  linarith

lemma dev_lower (h : Law w) (hg : Pos g) (hf : Pos f) :
    mass w * kl (mean w g) (mean w f) ≤ dev w g f := by
  let a := mean w g
  let b := mean w f
  have ha := h.mean_pos hg
  have hb := h.mean_pos hf
  have l := sum_le_sum (s:=univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (tangent (hg s) (hf s) ha hb) (h.nn s))
  simp only [mul_add,mul_sub,← mul_assoc,sum_add_distrib,sum_sub_distrib,← sum_mul] at l
  change val w g * log a - val w g * log b - val w f * (a / b) + val w f ≤ _ at l
  rw [← h.scale,← h.scale,mul_assoc (mass w) (mean w f) (a/b),mul_div_cancel₀ _ hb.ne'] at l
  unfold dev val kl
  unfold a b at l
  change _ ≤ ∑ s, w s * (g s * (log (g s) - log (f s)) - g s + f s)
  simpa only [kl,mul_add,mul_sub,← mul_assoc] using l

lemma val_gain (w g : Ω → ℝ) (a b : ℝ) :
    val w (fun s => gain (g s) a b) = val w g * (log a - log b) - mass w*a + mass w*b := by
  unfold val gain mass
  simp only [mul_add,mul_sub,← mul_assoc,sum_add_distrib,sum_sub_distrib,← sum_mul]

lemma dev_const (h : Law w) (g : Ω → ℝ) (a : ℝ) :
    dev w g (fun _ => a) = ent w g + mass w * kl (mean w g) a := by
  have e : dev w g (fun _ => a) =
      ent w g + val w (fun s => gain (g s) (mean w g) a) := by
    unfold ent dev val
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro s _
    unfold kl gain; ring
  rw [e,val_gain,← h.scale]
  unfold kl; ring

lemma pay (h : Law w) (_hg : Pos g) (hf : Pos f) (hd : Pos D)
    (e : val w f = val w g) (a : ℝ) :
    dev w g (fun _ => a) ≤ ent w g + dev w f D +
      val w (fun s => gain (g s) (mean w D) a) := by
  have l := dev_lower h hf hd
  have eq : mean w f = mean w g := by unfold mean; rw [e]
  rw [eq] at l
  rw [dev_const h,val_gain,← h.scale]
  unfold kl at l ⊢
  linarith
end GC
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Finset Real
noncomputable section
namespace GC

variable {ι : Type} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
    {W w g f D : (ι → α) → ℝ} {b : ι → α} {I J : Finset ι} {i j k : ι}

lemma cyl_law (p : Pos W) (I : Finset ι) (b : ι → α) : Law (cyl W I b) := ⟨cyl_nn p I b,mp p I b⟩
lemma slice_law (p : Pos W) (hi : i ∈ I) (b : ι → α) (a : α) :
    Law (slice (cyl W I b) i a) := by rw [cyl_slice _ hi]; exact cyl_law p _ _

lemma val_slice (w : (ι → α) → ℝ) (i : ι) (f : α → (ι → α) → ℝ) :
    ∑ a, val (slice w i a) (f a) = val w (fun s => f (s i) s) := by
  unfold val
  rw [sum_comm]
  simp [slice,ite_mul]

lemma normalize (h : Law w) (hg : Pos g) (f : (ι → α) → ℝ) (hf : Pos f)
    (r : ℝ) (hr : 0 < r) (e : val w f = mass w * r) :
    val w (fun s => gain (g s) (f s) (mean w g)) ≤
    val w (fun s => g s * log (f s / r)) := by
  let z := mean w g
  have eq : val w (fun s => gain (g s) (f s) z) =
      val w (fun s => g s * log (f s / r)) + val w (fun s => gain (g s) r z) -
      val w f + val w (fun _ => r) := by
    unfold val
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    dsimp only
    rw [log_div (hf s).ne' hr.ne']
    unfold gain; ring
  rw [eq,val_gain,val_const,← h.scale g,e]
  have l := mul_nonneg h.pos.le (kl_nn (h.mean_pos hg) hr)
  unfold z; unfold kl at l
  linarith

lemma multi_gain (hw : Law w) (hg : Pos g) {z : α → ℝ} (hz : Pos z)
    (p : val w (fun s => ∏ i ∈ I,z (s i)) ≤ mass w) :
    ∑ i ∈ I,val w (fun s => g s * log (z (s i))) ≤ ent w g := by
  let u (s : ι → α) := ∏ i ∈ I,z (s i)
  let r := mean w g
  have hr := hw.mean_pos hg
  have l : val w (fun s => g s * log (u s)) ≤ ent w g + r * val w u - r * mass w := by
    unfold ent dev val mass
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro s _
    have hu : 0 < u s := prod_pos (fun _ _ => hz _)
    have a := kl_nn (hg s) (mul_pos hr hu)
    unfold kl at a ⊢
    rw [log_mul hr.ne' hu.ne'] at a
    unfold r
    linarith [mul_nonneg (hw.nn s) a]
  have e : ∑ i ∈ I,val w (fun s => g s * log (z (s i))) = val w (fun s => g s * log (u s)) := by
    unfold val
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    unfold u
    dsimp only
    rw [Real.log_prod (fun i _ => (hz (s i)).ne'),mul_sum,mul_sum]
  rw [e]
  exact l.trans (by have : r * val w u ≤ r * mass w := mul_le_mul_of_nonneg_left p hr.le; linarith)

lemma gain_bound (h : Game W) (b : ι → α) (hg : Pos g) (hj : j ∈ I)
    (q : α → ℝ) (hq : Pos q) :
    ∑ i ∈ I, val (cyl W I b) (fun s => gain (g s) (q (s i)) (mean (cyl W I b) g)) ≤
      ent (cyl W I b) g := by
  let w := cyl W I b
  have hw := cyl_law h.pos I b
  let r := mean w (fun s => q (s j))
  have hr : 0 < r := hw.mean_pos (fun _ => hq _)
  have e (i) (hi : i ∈ I) : val w (fun s => q (s i)) = mass w * r :=
    (val_inv (cyl_inv (h.sym i j) hi hj b) q).trans (hw.scale _).symm
  let z (a : α) := q a / r
  have hz : Pos z := fun a => div_pos (hq _) hr
  have n (i) (hi : i ∈ I) : val w (fun s => z (s i)) = mass w := by
    unfold z val
    simp only [← mul_div_assoc,← sum_div]
    rw [show (∑ s,w s*q (s i)) = mass w * r from e i hi,mul_div_cancel_right₀ _ hr.ne']
  exact le_trans (sum_le_sum (fun i hi =>
    normalize hw hg (fun s => q (s i)) (fun _ => hq _) r hr (e i hi)))
    (multi_gain hw hg hz (prod_bound h b hz n))
end GC
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace GC
variable {ι : Type} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
    {W w g f D : (ι → α) → ℝ} {b : ι → α} {I J : Finset ι} {i j k : ι}
    {A : ι → (ι → α) → ℝ}

structure Updates (W g : (ι → α) → ℝ) (A : ι → (ι → α) → ℝ) : Prop where
  pos : ∀ i, Pos (A i)
  preserve : ∀ I, ∀ i ∈ I, ∀ b, val (cyl W I b) (A i) = val (cyl W I b) g
  base : ∀ i b, ent (cyl W {i} b) g = dev (cyl W {i} b) g (A i)

def condH (w g : (ι → α) → ℝ) (i : ι) := ∑ a, ent (slice w i a) g
def swapLoss (w g D : (ι → α) → ℝ) (j i : ι) := dev w g (fun s => D (rot j i s))
def pairs (I : Finset ι) (f : ι → ι → ℝ) := ∑ j ∈ I, ∑ i ∈ I.erase j, f j i

lemma slice_pay (h : ∀ a, Law (slice w i a)) (hg : Pos g) (hf : Pos f) (hd : Pos D)
    (e : ∀ a, val (slice w i a) f = val (slice w i a) g)
    {q : α → ℝ} (eq : ∀ a, mean (slice w i a) D = q a) :
    ent w g ≤ condH w g i + dev w f D +
      val w (fun s => gain (g s) (q (s i)) (mean w g)) := by
  have l := sum_le_sum (s:=univ) (fun a _ => pay (h a) hg hf hd (e a) (mean w g))
  simp_rw [eq,sum_add_distrib] at l
  unfold condH
  rw [val_slice w i (fun a s => gain (g s) (q a) (mean w g))] at l
  unfold dev at l
  rw [val_slice w i (fun _ s => kl (g s) (mean w g)),val_slice w i (fun _ s => kl (f s) (D s))] at l
  exact l

lemma swap_mean (h : Inv w j i) (a : α) :
    mean (slice w i a) (fun s => D (rot j i s)) = mean (slice w j a) D := by
  have e (s) : slice w i a (rot j i s) = slice w j a s := by
    simp only [slice,h s]; simp [rot]
  unfold mean val mass
  congr 1
  · rw [← rsum j i (fun s => slice w i a s * D (rot j i s))]
    simp [e,rot2]
  rw [← rsum j i (slice w i a)]; simp [e]

lemma row_pay (h : Game W) (hg : Pos g) (hd : Pos D) (u : Updates W g A) (b : ι → α)
    (hj : j ∈ I) (hl : 2 ≤ I.card) :
    ((I.card:ℝ) - 1) * ent (cyl W I b) g ≤
    (∑ i ∈ I, condH (cyl W I b) g i) +
    (∑ i ∈ I.erase j, swapLoss (cyl W I b) g D j i) +
    (∑ i ∈ I.erase j, dev (cyl W I b) (A i) D) := by
  let w := cyl W I b
  let q (x : α) := mean (slice w j x) D
  have hq : Pos q := fun x => (slice_law h.pos hj b x).mean_pos hd
  let Y (i : ι) := val w (fun s => gain (g s) (q (s i)) (mean w g))
  have yg : ∑ i ∈ I,Y i ≤ ent w g := gain_bound h b hg hj q hq
  have e : (I.erase j).Nonempty := card_pos.mp (by rw [card_erase_of_mem hj]; omega)
  obtain ⟨k,hk⟩ := e
  have l : ent w g ≤ condH w g j + dev w (A k) D + Y j := by
    apply slice_pay (slice_law h.pos hj b) hg (u.pos k) hd _ (fun _ => rfl)
    intro a
    rw [cyl_slice W hj]
    exact u.preserve _ k hk _
  have v (i) (hi : i ∈ I.erase j) :
      ent w g ≤ condH w g i + swapLoss w g D j i + Y i := by
    have m := mem_of_mem_erase hi
    exact slice_pay (slice_law h.pos m b) hg hg (fun _ => hd _) (fun _ => rfl)
      (fun a => swap_mean (cyl_inv (h.sym _ _) hj m b) a)
  have z := sum_le_sum v
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hj,
    Nat.cast_sub (by omega),Nat.cast_one] at z
  have l' : dev w (A k) D ≤ ∑ i ∈ I.erase j, dev w (A i) D :=
    single_le_sum (f:=fun i => dev w (A i) D)
      (fun i _ => dev_nn (cyl_law h.pos I b) (u.pos i) hd) hk
  have t := sum_erase_add I Y hj
  have t' := sum_erase_add I (condH w g) hj
  change ((I.card:ℝ)-1) * ent w g ≤ (∑ i ∈ I, condH w g i) +
    (∑ i ∈ I.erase j, swapLoss w g D j i) + ∑ i ∈ I.erase j, dev w (A i) D
  linarith only [t,t',l',z,l,yg]

lemma sum_missing (I : Finset ι) (f : ι → ℝ) :
    (∑ j ∈ I, ∑ i ∈ I.erase j, f i) = (I.card - 1:ℝ) * ∑ i ∈ I,f i := by
  have e : ∀ j ∈ I, ∑ i ∈ I.erase j, f i = (∑ i ∈ I, f i) - f j :=
    fun j hj => eq_sub_of_add_eq (sum_erase_add I f hj)
  rw [sum_congr rfl e,sum_sub_distrib,sum_const,nsmul_eq_mul]; ring

lemma main_rec (h : Game W) (hg : Pos g) (hd : Pos D) (u : Updates W g A) (b : ι → α)
    (hl : 2 ≤ I.card) :
    I.card * ((I.card:ℝ)-1) * ent (cyl W I b) g ≤
    I.card * (∑ i ∈ I, condH (cyl W I b) g i) +
    pairs I (swapLoss (cyl W I b) g D) +
    ((I.card:ℝ)-1) * ∑ i ∈ I, dev (cyl W I b) (A i) D := by
  have p := sum_le_sum (s:=I) (fun j hj => row_pay h hg hd u b hj hl)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    sum_missing,← mul_assoc] at p
  exact p
end GC
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace GC
variable {ι : Type} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
    {W w g f D : (ι → α) → ℝ} {b : ι → α} {I J : Finset ι} {i j k : ι}
    {A : ι → (ι → α) → ℝ}

lemma pairs_missing (I : Finset ι) (f : ι → ι → ℝ) :
    ∑ i ∈ I,pairs (I.erase i) f = (I.card - 2:ℝ) * pairs I f := by
  have swap (F : ι → ι → ℝ) : (∑ i ∈ I, ∑ j ∈ I.erase i,F i j) =
      ∑ j ∈ I, ∑ i ∈ I.erase j,F i j := by
    have eq (i) : I.erase i = I.filter (fun j => j ≠ i) := by ext; simp [and_comm]
    simp_rw [eq,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    by_cases e : i = j
    · simp [e]
    simp [e,Ne.symm e]
  unfold pairs
  rw [swap (fun i j => ∑ k ∈ (I.erase i).erase j, f j k),mul_sum]
  apply sum_congr rfl
  intro j hj
  have eq (i) : (I.erase i).erase j = (I.erase j).erase i := erase_right_comm
  simp_rw [eq]
  rw [sum_missing,card_erase_of_mem hj,Nat.cast_sub (card_pos.mpr ⟨j,hj⟩),Nat.cast_one]
  ring

def Ls (I : Finset ι) (w g : (ι → α) → ℝ) (A : ι → (ι → α) → ℝ) := ∑ i ∈ I,dev w g (A i)
def Rs (I : Finset ι) (w D : (ι → α) → ℝ) (A : ι → (ι → α) → ℝ) := ∑ i ∈ I,dev w (A i) D

lemma base_sum (u : Updates W g A) (b : ι → α) (h : I.card = 2) :
    ∑ i ∈ I,condH (cyl W I b) g i = Ls I (cyl W I b) g A := by
  let w := cyl W I b
  have e (i) (hi : i ∈ I) : condH w g i = ∑ j ∈ I.erase i, dev w g (A j) := by
    have p : (I.erase i).card = 1 := by rw [card_erase_of_mem hi,h]
    obtain ⟨j,hj⟩ := card_eq_one.mp p
    rw [hj,sum_singleton,condH,dev,← val_slice w i (fun _ s => kl (g s) (A j s))]
    apply sum_congr rfl
    intro x _
    unfold w
    rw [cyl_slice _ hi,hj]
    exact u.base j _
  rw [sum_congr rfl e,sum_missing,h]
  norm_num [w,Ls]

lemma slice_sum (I : Finset ι) (w g D : (ι → α) → ℝ) (A : ι → (ι → α) → ℝ) (i : ι) :
    (∑ a, ((I.card:ℝ)-1) * (Ls (I.erase i) (slice w i a) g A +
      Rs (I.erase i) (slice w i a) D A) + ∑ a, pairs (I.erase i) (swapLoss (slice w i a) g D)) =
    ((I.card:ℝ)-1)*(Ls (I.erase i) w g A + Rs (I.erase i) w D A) + pairs (I.erase i) (swapLoss w g D) := by
  rw [← mul_sum,sum_add_distrib]
  unfold Ls Rs pairs swapLoss dev
  rw [sum_comm (s:=univ) (t:=I.erase i),sum_comm (s:=univ) (t:=I.erase i),sum_comm (s:=univ) (t:=I.erase i)]
  congr 1
  · congr 2 <;> apply sum_congr rfl <;> intro j _ <;> exact splitSum w i _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact splitSum w i _

lemma entropy_arith (m H C L R S : ℝ) (hm : 2 ≤ m) (hL : 0 ≤ L) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h : m*(m-1)*H ≤ m*C + S + (m-1)*R)
    (hc : 2*C ≤ (m-1)^2 * (L+R) + (m-2)*S) :
    2*H ≤ m*(L+R) + S := by
  have hm' : 0 < m*(m-1) := by nlinarith
  apply le_of_mul_le_mul_left _ hm'
  have a := mul_nonneg (show 0 ≤ m*(m-1) by linarith) hL
  have b := mul_nonneg (show 0 ≤ (m-1)*(m-2) by nlinarith) hR
  have c := mul_nonneg (show 0 ≤ m-2 by linarith) hS
  linarith only [a,b,c,h,mul_le_mul_of_nonneg_left hc (show 0 ≤ m by linarith)]

lemma tensor (h : Game W) (hg : Pos g) (hd : Pos D) (u : Updates W g A) (b : ι → α)
    (hl : 2 ≤ I.card) :
    2*ent (cyl W I b) g ≤ (I.card:ℝ)*(Ls I (cyl W I b) g A + Rs I (cyl W I b) D A) +
      pairs I (swapLoss (cyl W I b) g D) := by
  induction I using Finset.strongInductionOn generalizing b with
  | _ I ih =>
    let w := cyl W I b
    have hw := cyl_law h.pos I b
    have l : 0 ≤ Ls I w g A := sum_nonneg (fun _ _ => dev_nn hw hg (u.pos _))
    have r : 0 ≤ Rs I w D A := sum_nonneg (fun _ _ => dev_nn hw (u.pos _) hd)
    have s : 0 ≤ pairs I (swapLoss w g D) :=
      sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => dev_nn hw hg (fun _ => hd _)))
    have recu := main_rec h hg hd u b hl
    by_cases p : I.card = 2
    · rw [base_sum u b p,p] at recu
      rw [p]
      unfold w Rs at r
      unfold Rs
      norm_num at recu ⊢
      linarith
    apply entropy_arith _ _ _ _ _ _ (by exact_mod_cast hl) l r s recu
    have c (i) (hi : i ∈ I) : 2 * condH w g i ≤
        ((I.card:ℝ)-1)*(Ls (I.erase i) w g A + Rs (I.erase i) w D A) +
        pairs (I.erase i) (swapLoss w g D) := by
      rw [← slice_sum,← sum_add_distrib,condH,mul_sum]
      apply sum_le_sum
      intro a _
      unfold w
      rw [cyl_slice W hi]
      have l' := ih _ (erase_ssubset hi) (Function.update b i a) (by rw [card_erase_of_mem hi]; omega)
      rw [card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one] at l'
      exact l'
    have cc := sum_le_sum c
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,pairs_missing] at cc
    unfold Ls Rs at cc ⊢
    rw [sum_missing,sum_missing] at cc
    unfold w at cc
    linarith only [cc]
end GC
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace GC
variable {ι : Type} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
    {W w g f D : (ι → α) → ℝ} {b : ι → α} {I J : Finset ι} {i j k : ι}

def partZ (W : (ι → α) → ℝ) (i : ι) (s : ι → α) := ∑ a, W (Function.update s i a)
def upd (W g : (ι → α) → ℝ) (i : ι) (s : ι → α) :=
  (∑ a,W (Function.update s i a) * g (Function.update s i a)) / partZ W i s

lemma part_pos (h : Pos W) (i : ι) (s : ι → α) : 0 < partZ W i s :=
  sum_pos (fun _ _ => h _) univ_nonempty
lemma upd_pos (h : Pos W) (hg : Pos g) (i : ι) : Pos (upd W g i) :=
  fun s => div_pos (sum_pos (fun _ _ => mul_pos (h _) (hg _)) univ_nonempty) (part_pos h i s)

lemma upd_eq (W g : (ι → α) → ℝ) (i : ι) (s : ι → α) (a : α) :
    upd W g i (Function.update s i a) = upd W g i s := by simp [upd,partZ]

lemma singleSum (W : (ι → α) → ℝ) (i : ι) (s : ι → α) (f : (ι → α) → ℝ) :
    val (cyl W {i} s) f = ∑ a,W (Function.update s i a) * f (Function.update s i a) := by
  classical
  have l {b} (h : fits {i} s b) : Function.update s i (b i) = b := by
    ext j
    by_cases a : j = i
    · simp [a]
    rw [Function.update_of_ne a]
    exact (h j (by simp [a])).symm
  have eq : val (cyl W {i} s) f = ∑ b ∈ univ.filter (fits {i} s), W b * f b := by
    rw [sum_filter]
    unfold val
    apply sum_congr rfl
    intro x _
    unfold cyl; split_ifs <;> simp_all
  rw [eq]
  refine sum_bij' (fun b _ => b i) (fun a _ => Function.update s i a) (fun _ _ => mem_univ _)
    ?_ (fun _ hb => l (mem_filter.mp hb).2) (by simp) (fun b hb => by rw [l (mem_filter.mp hb).2])
  intro a _
  exact mem_filter.mpr ⟨mem_univ _,fun j hj => Function.update_of_ne (by simpa using hj) _ _⟩

lemma singleMean (W g : (ι → α) → ℝ) (i : ι) (s : ι → α) :
    mean (cyl W {i} s) g = upd W g i s := by
  have l := singleSum W i s (fun _ => 1)
  simp only [val,mul_one] at l
  unfold mean upd
  rw [singleSum]
  exact congrArg (_ / ·) l

lemma heat_base (W g : (ι → α) → ℝ) (i : ι) (s : ι → α) :
    ent (cyl W {i} s) g = dev (cyl W {i} s) g (upd W g i) := by
  unfold ent dev
  rw [singleMean,singleSum,singleSum]
  simp [upd_eq]

def flipAt (i : ι) (p : (ι → α) × α) := (Function.update p.1 i p.2,p.1 i)

lemma heat_balance (h : Pos W) (g f : (ι → α) → ℝ) (i : ι) :
    val W (fun s => f s * upd W g i s) = val W (fun s => g s * upd W f i s) := by
  let E : ((ι → α) × α) ≃ ((ι → α) × α) :=
    ⟨flipAt i,flipAt i,by intro p; simp [flipAt],by intro p; simp [flipAt]⟩
  let F (f g : (ι → α) → ℝ) (p : (ι → α) × α) :=
    W p.1 * (f p.1 * (W (Function.update p.1 i p.2) * g (Function.update p.1 i p.2) / partZ W i p.1))
  have e (f g) : val W (fun s => f s * upd W g i s) = ∑ p, F f g p := by
    rw [Fintype.sum_prod_type]
    simp only [val,upd,F,sum_div,mul_sum]
  rw [e,e]
  apply Fintype.sum_equiv E
  intro p
  simp [F,E,flipAt,partZ]
  <;> ring

lemma heat_inv (h : Pos W) (g f : (ι → α) → ℝ) (i : ι)
    (e : ∀ s a, f (Function.update s i a) = f s) :
    val W (fun s => f s * upd W g i s) = val W (fun s => f s * g s) := by
  rw [heat_balance h]
  have l (s) : upd W f i s = f s := by
    simp only [upd,e,← sum_mul]
    exact mul_div_cancel_left₀ _ (part_pos h i s).ne'
  simp [l,mul_comm]

lemma heat_preserve (h : Pos W) (g : (ι → α) → ℝ) (hi : i ∈ I) (b : ι → α) :
    val (cyl W I b) (upd W g i) = val (cyl W I b) g := by
  classical
  let f (s) := if fits I b s then (1:ℝ) else 0
  have e (s a) : f (Function.update s i a) = f s := by
    have l : fits I b (Function.update s i a) ↔ fits I b s := by
      unfold fits
      apply forall_congr'
      intro j
      by_cases m : j = i
      · simp [m,hi]
      simp [m]
    unfold f; split_ifs <;> tauto
  have a (G) : val (cyl W I b) G = val W (fun s => f s * G s) := by
    unfold val
    apply sum_congr rfl
    intro s _
    dsimp only
    unfold cyl f
    split_ifs <;> simp_all
  rw [a,a,heat_inv h g f i e]

lemma updates (h : Pos W) (hg : Pos g) : Updates W g (upd W g) :=
  ⟨upd_pos h hg,fun _ _ hi b => heat_preserve h g hi b,heat_base W g⟩

lemma heat_dev (h : Pos W) (g : (ι → α) → ℝ) (i : ι) (z : ℝ) :
    dev W (upd W g i) (fun _ => z) + dev W g (upd W g i) = dev W g (fun _ => z) := by
  have l := heat_inv h g (fun s => Real.log (upd W g i s) - Real.log z) i (by simp [upd_eq])
  simp only [val] at l
  unfold dev val
  rw [← sum_add_distrib]
  have l' := sub_eq_zero.mpr l
  rw [← sum_sub_distrib] at l'
  rw [← sub_eq_zero]
  rw [← sum_sub_distrib,← l']
  apply sum_congr rfl
  intro s _
  dsimp only
  unfold kl
  ring
end GC
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Finset Real
noncomputable section
namespace GC
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {n : ℕ}
  {W g f D : (Fin n → α) → ℝ}

def av (n : ℕ) (a : Fin n → ℝ) (b : Fin n → Fin n → ℝ) :=
  (1/2:ℝ) * (1/(n:ℝ) * ∑ i,a i) + 1/2*(1/((n:ℝ)*(n-1)) * pairs univ b)

lemma av_const (hn : 2 ≤ n) (x : ℝ) : av n (fun _ => x) (fun _ _ => x) = x := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have a : (n:ℝ) ≠ 0 := by linarith
  have b : (n:ℝ) - 1 ≠ 0 := by linarith
  have e (j : Fin n) : ((univ.erase j).card : ℝ) = (n:ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
  simp only [av,pairs,sum_const,nsmul_eq_mul,e,card_univ,Fintype.card_fin]
  field_simp; ring

lemma av_sub (a c : Fin n → ℝ) (b d : Fin n → Fin n → ℝ) :
    av n a b - av n c d = av n (fun i => a i - c i) (fun i j => b i j - d i j) := by
  simp only [av,pairs,sum_sub_distrib]
  ring

lemma av_mul (a : Fin n → ℝ) (b : Fin n → Fin n → ℝ) (x : ℝ) :
    x * av n a b = av n (fun i => x * a i) (fun i j => x * b i j) := by
  simp only [av,pairs,← mul_sum]
  ring

lemma av_sum {β : Type*} [Fintype β] (a : β → Fin n → ℝ) (b : β → Fin n → Fin n → ℝ) :
    (∑ s,av n (a s) (b s)) =
      av n (fun i => ∑ s,a s i) (fun i j => ∑ s,b s i j) := by
  simp only [av,pairs,sum_add_distrib,← mul_sum]
  congr 3
  · rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

def nextD (W g : (Fin n → α) → ℝ) (s : Fin n → α) :=
  av n (fun i => upd W g i s) (fun i j => g (rot i j s))

lemma next_pos (hn : 2 ≤ n) (p : Pos W) (hg : Pos g) : Pos (nextD W g) := by
  intro s
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have a : 0 < (n:ℝ) := by linarith
  have b : 0 < (n:ℝ) - 1 := by linarith
  let : NeZero n := ⟨by omega⟩
  have l : 0 < ∑ i,upd W g i s := sum_pos (fun _ _ => upd_pos p hg _ _) univ_nonempty
  have r : 0 ≤ pairs univ (fun i j => g (rot i j s)) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => (hg _).le))
  unfold nextD av
  positivity

lemma val_next (W g f : (Fin n → α) → ℝ) :
    val W (fun s => f s * nextD W g s) =
      av n (fun i => val W (fun s => f s * upd W g i s))
        (fun i j => val W (fun s => f s * g (rot i j s))) := by
  simp only [val,nextD,av_mul]
  exact av_sum _ _

lemma balance (h : Game W) (f g : (Fin n → α) → ℝ) :
    val W (fun s => f s * nextD W g s) = val W (fun s => g s * nextD W f s) := by
  rw [val_next,val_next]
  congr 1
  · exact funext (heat_balance h.pos g f)
  funext i j
  unfold val
  rw [← rsum i j (fun s => W s * (f s*g (rot i j s)))]
  exact sum_congr rfl (fun s _ => by rw [h.sym i j,rot2,mul_comm (f _)])

lemma next_one (hn : 2 ≤ n) (h : Pos W) : nextD W (fun _ => 1) = fun _ => 1 := by
  have l (i s) : upd W (fun _ => 1) i s = 1 := by
    simp only [upd,mul_one]
    exact div_self (part_pos h i s).ne'
  funext s
  simp only [nextD,l,av_const hn]

lemma next_mean (hn : 2 ≤ n) (h : Game W) (g : (Fin n → α) → ℝ) :
    val W (nextD W g) = val W g := by
  simpa only [next_one hn h.pos,one_mul,mul_one] using balance h (fun _ => 1) g

lemma gain_av (hn : 2 ≤ n) (a : Fin n → ℝ) (b : Fin n → Fin n → ℝ) (y z : ℝ) :
    gain (av n a b) y z =
      av n (fun i => gain (a i) y z) (fun i j => gain (b i j) y z) := by
  unfold gain
  rw [mul_comm, av_mul,show ∀ x : ℝ, x-y+z=x-(y-z) by intros; ring]
  conv_lhs => rhs; rw [← av_const hn (y-z)]
  rw [av_sub]
  simp only [sub_sub_eq_add_sub]
  simp [mul_comm,sub_add_eq_add_sub]

lemma drop (hn : 2 ≤ n) (h : Game W) (g : (Fin n → α) → ℝ) (z : ℝ) :
    dev W g (fun _ => z) - dev W (nextD W g) (fun _ => z) =
      av n (fun i => dev W g (upd W g i) + dev W (upd W g i) (nextD W g))
        (swapLoss W g (nextD W g)) := by
  let D := nextD W g
  let B (i j : Fin n) (s : Fin n → α) := g (rot i j s)
  have eq (f) : val W (fun s => gain (f s) (D s) z) =
      dev W f (fun _ => z) - dev W f D := by
    unfold dev val
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    dsimp only; unfold gain kl; ring
  have e : dev W D (fun _ => z) = av n
      (fun i => dev W (upd W g i) (fun _ => z) - dev W (upd W g i) D)
      (fun i j => dev W (B i j) (fun _ => z) - dev W (B i j) D) := by
    simp_rw [← eq]
    have a : dev W D D = 0 := by simp [dev,val,kl]
    rw [show dev W D (fun _ => z) = val W (fun s => gain (D s) (D s) z) by rw [eq,a,sub_zero]]
    unfold val
    conv_lhs =>
      arg 2; ext s
      dsimp only
      rw [show gain (D s) (D s) z = _ from gain_av hn (fun i => upd W g i s) (fun i j => B i j s) (D s) z,av_mul]
    exact av_sum _ _
  have eb (i j) : dev W (B i j) (fun _ => z) = dev W g (fun _ => z) := by
    unfold dev val B
    rw [← rsum i j (fun s => W s * kl (g (rot i j s)) z)]
    simp [show ∀ x,W (rot i j x) = W x from h.sym i j,rot2]
  have ed (i j) : dev W (B i j) D = swapLoss W g D i j := by
    unfold swapLoss dev val B
    rw [← rsum i j (fun s => W s * kl (g (rot i j s)) (D s))]
    simp [show ∀ x,W (rot i j x) = W x from h.sym i j,rot2]
  rw [e]
  conv_lhs => lhs; rw [← av_const hn (dev W g (fun _ => z))]
  rw [av_sub]
  congr 1
  · funext i
    change _ = dev W g (upd W g i) + dev W (upd W g i) D
    linarith [heat_dev h.pos g i z]
  funext i j
  rw [eb,ed,sub_sub_cancel]
end GC
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset Real
noncomputable section
namespace GC

lemma scalar {x : ℝ} (hx : 0 < x) : 3 * (x-1)^2 ≤ 2*(x+2)*kl x 1 := by
  let F (t : ℝ) := 2 * kl t 1 - 3 * (t-1)^2 / (t+2)
  let D (t : ℝ) := 2 * log t - 3 + 27 / (t+2)^2
  let H (t : ℝ) := 2 / t - 54 / (t+2)^3
  have df (t) (ht : 0 < t) : HasDerivAt F (D t) t := by
    have idt := hasDerivAt_id' t
    have l := ((((idt.mul (Real.hasDerivAt_log ht.ne')).sub idt).add_const 1).const_mul 2).sub
      ((((idt.sub_const 1).pow 2).const_mul 3).div (idt.add_const 2) (by linarith))
    simp only [F,kl,log_one,sub_zero]
    convert! l using 1
    unfold D
    simp only [Pi.pow_apply]
    field_simp; ring
  have dD (t) (ht : 0 < t) : HasDerivAt D (H t) t := by
    have l := (((Real.hasDerivAt_log ht.ne').const_mul 2).sub_const 3).add
      ((hasDerivAt_const t (27:ℝ)).div (((hasDerivAt_id' t).add_const 2).pow 2) (by dsimp; positivity))
    convert! l using 1
    unfold H
    simp only [Pi.pow_apply]
    field_simp; ring
  have m : MonotoneOn D (Set.Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=H) (convex_Ioi _)
      (fun t ht => (dD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dD t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht : 0 < t := interior_subset ht
    unfold H
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ t+8 by linarith)]
  have d : D 1 = 0 := by norm_num [D]
  have l : F 1 ≤ F x := by
    rcases lt_trichotomy 1 x with a|a|a
    · obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope F D a
        (fun t ht => (df t (lt_of_lt_of_le one_pos ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => df t (one_pos.trans ht.1))
      have p := m (show 1 ∈ Set.Ioi (0:ℝ) by simp) (show t ∈ Set.Ioi (0:ℝ) from lt_trans (by norm_num : (0:ℝ)<1) ht.1) ht.1.le
      rw [d,h] at p
      have := (le_div_iff₀ (sub_pos.mpr a)).mp p
      linarith
    · rw [a]
    obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope F D a
      (fun t ht => (df t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => df t (hx.trans ht.1))
    have p := m (hx.trans ht.1) (show 1 ∈ Set.Ioi (0:ℝ) by simp) ht.2.le
    rw [d,h] at p
    have := (div_le_iff₀ (sub_pos.mpr a)).mp p
    linarith
  have e : F 1 = 0 := by norm_num [F,kl]
  rw [e] at l
  unfold F at l
  have := (div_le_iff₀ (show 0 < x+2 by linarith)).mp (sub_nonneg.mp l)
  linarith

lemma initial {p : ℝ} (hp : 0 < p) (h : p ≤ 1) :
    2*(1-p)^2 ≤ (7/8)*log p⁻¹ := by
  have a := scalar (inv_pos.mpr hp)
  unfold kl at a
  rw [log_one] at a
  field_simp at a
  rw [one_div] at a
  have b : 0 ≤ (1-p)*(64*p^2-25*p+3) := by
    -- polynomial lower bound
    apply mul_nonneg (by linarith)
    nlinarith [sq_nonneg (128*p-25)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+2*p by linarith)
  linarith

lemma tangent2 {x : ℝ} (hx : 0 < x) (c : ℝ) :
    (x-1)*c ≤ kl x 1 + (x+2)*c^2/6 := by
  apply le_of_mul_le_mul_left _ (show 0 < 6*(x+2) by linarith)
  nlinarith [scalar hx,sq_nonneg (3*(x-1)-(x+2)*c)]

lemma pinsker {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {w g : Ω → ℝ} (h : Law w)
    (hw : mass w = 1) (hg : Pos g) (e : val w g = 1)
    (S : Finset Ω) :
    2*((∑ s ∈ S,w s * g s) - ∑ s ∈ S,w s)^2 ≤ ent w g := by
  let t := (∑ s ∈ S,w s * g s) - ∑ s ∈ S,w s
  let a (s) := if s ∈ S then 2*t else -2*t
  have q (s) : w s * (g s-1) * a s ≤
      w s * kl (g s) 1 + (w s * g s + 2*w s) * (2*t)^2/6 := by
    have l := mul_le_mul_of_nonneg_left (tangent2 (hg s) (a s)) (h.nn s)
    have b : (a s)^2 = (2*t)^2 := by unfold a; split <;> ring
    rw [b] at l
    linarith
  have v := sum_le_sum (s:=univ) (fun s _ => q s)
  have l : (∑ s,w s * (g s-1) * a s) = 4*t^2 := by
    have ea (s) : a s = (if s ∈ S then 4*t else 0) - 2*t := by unfold a; split <;> ring
    simp only [ea,mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib,← sum_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter]
    unfold mass at hw; unfold val at e
    unfold t
    rw [e,hw]; ring
  have z : mean w g = 1 := by rw [mean,e,hw,div_one]
  rw [l,sum_add_distrib,← sum_div,← sum_mul,sum_add_distrib,← mul_sum] at v
  unfold mass at hw; unfold val at e
  rw [e,hw] at v
  unfold ent dev val
  rw [z]
  change 2*t^2 ≤ _
  linarith
end GC
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open Finset Real GibbsCongestion MarkovMixing
noncomputable section
namespace GC
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def act (K : Matrix Ω Ω ℝ) (f : Ω → ℝ) (s : Ω) := ∑ t,K s t * f t
lemma act_pow (K : Matrix Ω Ω ℝ) (f : Ω → ℝ) (t : ℕ) :
    act (K^(t+1)) f = act (K^t) (act K f) := by
  funext s
  simp only [act,pow_succ,Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
lemma act_zero (K : Matrix Ω Ω ℝ) (f : Ω → ℝ) : act (K^0) f = f := by
  ext s; simp [act,Matrix.one_apply]
lemma set_act (K : Matrix Ω Ω ℝ) (s) (A : Finset Ω) :
    act K (fun x => if x ∈ A then 1 else 0) s = ∑ x ∈ A,K s x := by
  simp [act]

variable {E : Type*} [DecidableEq E] [Fintype E] {P : Finset (Finset E)} [Nonempty P]
  {n : ℕ} {c : E → ℕ → ℝ} {T : ℝ}

lemma update_gibbs (f : (Fin n → P) → ℝ) (i : Fin n) (s : Fin n → P) :
    upd (gibbs P n c T) f i s =
    ∑ r : P, Real.exp (-T*potential c (Function.update s i r)) /
      (∑ a : P, Real.exp (-T*potential c (Function.update s i a))) * f (Function.update s i r) := by
  let W := fun s : Fin n → P => Real.exp (-T*potential c s)
  let B := ∑ r : P, W (Function.update s i r)
  change (∑ r : P,W (Function.update s i r) / Z P n c T * f (Function.update s i r)) /
    (∑ r : P, W (Function.update s i r) / Z P n c T) =
    ∑ r : P, W (Function.update s i r) / B * f (Function.update s i r)
  simp_rw [div_mul_eq_mul_div,← sum_div]
  exact div_div_div_cancel_right₀ Zpos.ne' _ _

lemma logit_act (f : (Fin n → P) → ℝ) (s : Fin n → P) :
    act (logitStep P n c T) f s = 1 / (n:ℝ) * ∑ i, upd (gibbs P n c T) f i s := by
  simp only [act,logitStep,mul_assoc,sum_mul,← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,update_gibbs]
  simp [ite_mul]

lemma swap_act (hn : 2 ≤ n) (f : (Fin n → P) → ℝ) (s : Fin n → P) :
    act (swapStep P n) f s = 1/((n:ℝ)*(n-1)) * pairs univ (fun i j => f (rot i j s)) := by
  simp only [act,swapStep,if_pos hn,mul_assoc,sum_mul,← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [ite_mul,rot]

lemma relax (f : (Fin n → P) → ℝ) (s : Fin n → P) :
    act (relaxedLogit P n c T) f s =
      1/2 * act (swapStep P n) f s + 1/2 * act (logitStep P n c T) f s := by
  simp only [relaxedLogit,act,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    add_mul,sum_add_distrib,mul_assoc,mul_sum]

lemma relax_next (hn : 2 ≤ n) (f : (Fin n → P) → ℝ) :
    act (relaxedLogit P n c T) f = nextD (gibbs P n c T) f := by
  ext s
  rw [relax,logit_act,swap_act hn,add_comm]; rfl

lemma single_relax (f : (Fin 1 → P) → ℝ) (s : Fin 1 → P) :
    act (relaxedLogit P 1 c T) f s = 1/2 * f s + 1/2 * val (gibbs P 1 c T) f := by
  have u : cyl (gibbs P 1 c T) {0} s = gibbs P 1 c T := by
    funext x
    have hf : fits {0} s x := by intro i hi; exact False.elim (hi (by simp [Subsingleton.elim i 0]))
    simp [cyl,hf]
  rw [relax,logit_act,Fintype.sum_unique]
  change 1/2 * act (swapStep P 1) f s + 1/2 * (1 / (1:ℕ) * upd _ f 0 s) = _
  rw [← singleMean,u,mean,gsum]
  simp [act,swapStep,ite_mul]

end GC
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
open Finset Real
noncomputable section
namespace GC
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {n : ℕ}
  {W g f D : (Fin n → α) → ℝ}

lemma decay (hn : 2 ≤ n) (h : Game W) (hw : Law W) (hg : Pos g) :
    ent W (nextD W g) ≤ Real.exp (-1/(n:ℝ)^2) * ent W g := by
  let d := nextD W g
  have hd := next_pos hn h.pos hg
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have p' : 0 < (n:ℝ)-1 := by linarith
  have eq : mean W (nextD W g) = mean W g := by unfold mean; rw [next_mean hn h]
  let x := Ls univ W g (upd W g) + Rs univ W d (upd W g)
  let y := pairs univ (swapLoss W g d)
  have hy : 0 ≤ y := sum_nonneg (fun i _ => sum_nonneg
    (fun j _ => dev_nn hw hg (fun _ => hd _)))
  let b : Fin n → α := fun _ => Classical.arbitrary α
  have e := tensor h hg hd (updates h.pos hg) b (I:=univ) (by simpa using hn)
  have cw : cyl W univ b = W := by ext; simp [cyl,fits]
  rw [cw,card_univ,Fintype.card_fin] at e
  change 2*ent W g ≤ n*x+y at e
  have u : ent W g - ent W d = 1/2 * (1/(n:ℝ)*x) + 1/2*(1/((n:ℝ)*(n-1))*y) := by
    unfold d ent
    rw [eq,drop hn h]
    simp only [av,sum_add_distrib,x,y,Ls,Rs,d]
  have v : 1/(n:ℝ)^2 * ent W g ≤ ent W g - ent W d := by
    rw [u]
    field_simp
    linarith [mul_le_mul_of_nonneg_right e p'.le]
  refine le_trans (b:=(1+(-1/(n:ℝ)^2))*ent W g) (by unfold d at v; rw [neg_div]; linarith) ?_
  apply mul_le_mul_of_nonneg_right _ (ent_nn hw hg)
  rw [add_comm]; exact Real.add_one_le_exp _

variable {Ω : Type*} [DecidableEq Ω] [Fintype Ω] {w : Ω → ℝ}

lemma w_le (nn : ∀ x,0 ≤ w x) (h : mass w = 1) (s) : w s ≤ 1 :=
  (single_le_sum (f:=w) (fun a _ => nn a) (mem_univ s)).trans h.le

lemma start (p : Pos w) (hw : mass w = 1) (s : Ω) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ g : Ω → ℝ, Pos g ∧ val w g = 1 ∧ ent w g ≤ log (w s)⁻¹ ∧
      ∀ f, val w (fun y => g y * f y) = (1-r) * f s + r * val w f := by
  let g (y : Ω) := (if y = s then (1-r)/(w s) else 0) + r
  have hg : Pos g := by
    intro y
    have := p s
    unfold g
    split <;> positivity
  have form (f) : val w (fun y => g y * f y) = (1-r)*f s + r*val w f := by
    simp only [val,g,add_mul,mul_add,sum_add_distrib,ite_mul,mul_ite,zero_mul,mul_zero,
      sum_ite_eq',mem_univ,if_true]
    have := p s
    congr 1
    · field_simp
    rw [mul_sum]
    apply sum_congr rfl
    intro _ _; ring
  have massg : val w g = 1 := by
    have l := form (fun _ => 1)
    rw [val_const,hw] at l
    simp only [mul_one] at l
    linarith
  refine ⟨g,hg,massg,?_,form⟩
  have eq : mean w g = 1 := by rw [mean,hw,massg,div_one]
  have lb : 1 ≤ (w s)⁻¹ := (one_le_inv₀ (p s)).mpr (w_le (fun i => (p i).le) hw s)
  have le (y) : g y ≤ (w s)⁻¹ := by
    unfold g
    split
    · rw [div_eq_mul_inv]; nlinarith
    linarith
  rw [ent,eq]
  calc
    _ ≤ ∑ y, (w y*g y*log (w s)⁻¹ - w y*g y + w y) := by
      apply sum_le_sum
      intro y _
      change w y * kl (g y) 1 ≤ _
      unfold kl; rw [log_one]
      have l := mul_le_mul_of_nonneg_left (log_le_log (hg y) (le y)) (mul_pos (p y) (hg y)).le
      linarith
    _ = _ := by
      unfold val at massg
      unfold mass at hw
      rw [sum_add_distrib,sum_sub_distrib,← sum_mul,massg,hw]; ring

lemma evolve (hn : 2 ≤ n) (h : Game W) (hw : mass W = 1)
    (K : Matrix (Fin n → α) (Fin n → α) ℝ) (hk : ∀ f, act K f = nextD W f)
    (s : Fin n → α) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (t : ℕ) :
    ∃ g, Pos g ∧ val W g = 1 ∧ ent W g ≤ exp (-(t:ℝ)/n^2) * log (W s)⁻¹ ∧
      ∀ f, val W (fun y => g y * f y) = (1-r) * act (K^t) f s + r * val W f := by
  induction t with
  | zero => simpa only [Nat.cast_zero,neg_zero,zero_div,exp_zero,one_mul,act_zero] using start h.pos hw s r hr hr1
  | succ t ih =>
    obtain ⟨g,hg,mg,le,e⟩ := ih
    have hw' : Law W := ⟨fun _ => (h.pos _).le,by rw [hw]; exact one_pos⟩
    refine ⟨nextD W g,next_pos hn h.pos hg,(next_mean hn h g).trans mg,
      (decay hn h hw' hg).trans ?_,?_⟩
    · rw [Nat.cast_succ,show -((t:ℝ)+1)/(n:ℝ)^2 = -1/n^2 + -(t:ℝ)/n^2 by ring,exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left le (exp_pos _).le
    intro f
    rw [act_pow,hk]
    have a := e (nextD W f)
    rw [next_mean hn h f] at a
    have b := balance h f g
    rw [← a]
    simpa only [mul_comm] using b
end GC

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Finset Real MarkovMixing
noncomputable section
namespace GC

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {w : Ω → ℝ}

lemma inv_log (h : Pos w) (hw : mass w = 1) (s : Ω) : 0 ≤ log (w s)⁻¹ :=
  log_nonneg ((one_le_inv₀ (h s)).mpr (w_le (fun i => (h i).le) hw s))

lemma zero_act (h : Pos w) (hw : mass w = 1) (s : Ω) (S : Finset Ω) :
    2*((if s ∈ S then (1:ℝ) else 0) - ∑ x ∈ S,w x)^2 ≤ 7/8 * log (w s)⁻¹ := by
  have a := w_le (fun i => (h i).le) hw s
  have b : |(if s ∈ S then (1:ℝ) else 0) - ∑ x ∈ S,w x| ≤ 1-w s := by
    unfold mass at hw
    have p : (∑ x ∈ S,w x) ≤ 1 := (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun i _ _ => (h i).le)).trans hw.le
    have q : 0 ≤ (∑ x ∈ S,w x) := sum_nonneg (fun i _ => (h i).le)
    split
    · rename_i e
      have l := single_le_sum (f:=w) (fun i _ => (h i).le) e
      rw [abs_le]; constructor <;> linarith
    rename_i e
    have l : (∑ x ∈ S,w x) ≤ ∑ x ∈ univ.erase s,w x :=
      sum_le_sum_of_subset_of_nonneg (fun i hi =>
        mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩) (fun i _ _ => (h i).le)
    have t := sum_erase_add univ w (mem_univ s)
    rw [abs_le]; constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (b.trans (le_abs_self _))) (by norm_num)).trans
    (initial (h s) a)

lemma lazy (K : Matrix Ω Ω ℝ) (hk : ∀ f s, act K f s = (1/2)*f s + (1/2)*val w f)
    (hw : mass w = 1) (s : Ω) (f : Ω → ℝ) (t : ℕ) :
    act (K^t) f s - val w f = (1/2:ℝ)^t * (f s - val w f) := by
  induction t generalizing f with
  | zero => rw [act_zero,pow_zero,one_mul]
  | succ t ih =>
    have l : val w (act K f) = val w f := by
      have e : val w (act K f) = (1/2)*val w f + (1/2)*val w f * mass w := by
        calc
          _ = ∑ y,(1/2)*(w y * f y) + ∑ y,(1/2*val w f)*w y := by
            rw [← sum_add_distrib]
            apply sum_congr rfl
            intro y _
            rw [hk]; ring
          _ = _ := by rw [← mul_sum,← mul_sum]; rfl
      rw [e,hw]; ring
    have a := ih (act K f)
    rw [l,hk] at a
    rw [act_pow,a,pow_succ]; ring

lemma single_bound (K : Matrix Ω Ω ℝ) (hk : ∀ f s, act K f s = (1/2)*f s + (1/2)*val w f)
    (h : Pos w) (hw : mass w = 1) (s : Ω) (S : Finset Ω) (t : ℕ) :
    2*((∑ x ∈ S,rowDist K t s x) - ∑ x ∈ S,w x)^2 ≤ exp (-(t:ℝ)) * log (w s)⁻¹ := by
  let f (x : Ω) := if x ∈ S then (1:ℝ) else 0
  have e := lazy K hk hw s f t
  have v : val w f = ∑ x ∈ S,w x := by simp [val,f]
  rw [v,show act (K^t) f s = _ from set_act (K^t) s S] at e
  unfold rowDist
  rw [e,mul_pow,mul_left_comm]
  have l : ((1/2:ℝ)^t)^2 ≤ exp (-(t:ℝ)) := by
    rw [← mul_neg_one,exp_nat_mul,pow_right_comm]
    apply pow_le_pow_left₀ (by positivity)
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith [Real.exp_one_lt_d9]
  apply mul_le_mul l _ (by positivity) (exp_pos _).le
  exact (zero_act h hw s S).trans (by linarith [inv_log h hw s])

lemma remove_r {x c : ℝ} (hc : 0 ≤ c) (h : ∀ r : ℝ, 0 < r → r < 1 → 2*((1-r)*x)^2 ≤ c) :
    2*x^2 ≤ c := by
  by_contra! l
  let r := (2*x^2-c)/(8*x^2)
  have p : 0 < 8*x^2 := by linarith
  have a : 0 < r := div_pos (by linarith) p
  have b : r < 1 := (div_lt_iff₀ p).mpr (by linarith)
  have e : r*(8*x^2) = 2*x^2-c := div_mul_cancel₀ _ p.ne'
  nlinarith [h r a b,sq_nonneg (r*x)]

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {n : ℕ}
  {W : (Fin n → α) → ℝ}

lemma tv_bound (hn : 2 ≤ n) (h : Game W) (hw : mass W = 1)
    (K : Matrix (Fin n → α) (Fin n → α) ℝ) (hk : ∀ f, act K f = nextD W f)
    (s : Fin n → α) (t : ℕ) (S : Finset (Fin n → α)) :
    2*((∑ x ∈ S,rowDist K t s x) - ∑ x ∈ S,W x)^2 ≤
      exp (-((t:ℝ)+1)/n^3) * log (W s)⁻¹ := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have lg := inv_log h.pos hw s
  by_cases et : t = 0
  · subst t
    have z : (∑ x ∈ S,rowDist K 0 s x) = (if s ∈ S then (1:ℝ) else 0) := by
      unfold rowDist
      rw [← set_act,act_zero]
    rw [z]
    refine (zero_act h.pos hw s S).trans (mul_le_mul_of_nonneg_right ?_ lg)
    apply le_trans _ (Real.add_one_le_exp _)
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) n2 3
    norm_num
    field_simp; linarith
  have l : exp (-(t:ℝ)/n^2) ≤ exp (-((t:ℝ)+1)/n^3) := by
    have ht : (1:ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr et
    apply exp_le_exp.mpr
    field_simp; nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right l lg)
  apply remove_r (mul_nonneg (exp_pos _).le lg)
  intro r hr hr1
  obtain ⟨g,hg,e,ub,pr⟩ := evolve hn h hw K hk s r hr hr1 t
  let f (x : Fin n → α) := if x ∈ S then (1:ℝ) else 0
  have v := pr f
  have e1 : val W f = ∑ x ∈ S,W x := by simp [val,f]
  have e2 : val W (fun y => g y * f y) = ∑ x ∈ S,W x*g x := by simp [val,f]
  rw [e1,e2,show act (K^t) f s = _ from set_act (K^t) s S] at v
  have law : Law W := ⟨fun _ => (h.pos _).le,by rw [hw]; exact one_pos⟩
  have q := (pinsker law hw hg e S).trans ub
  rw [v] at q
  unfold rowDist
  exact le_trans (le_of_eq (by ring)) q
end GC
open GC Real GibbsCongestion MarkovMixing Finset

theorem solution {E : Type*} [Fintype E] [DecidableEq E]
    (P : Finset (Finset E)) (hP : IsEPFamily P) (n : ℕ) (hn : 0 < n)
    (c : E → ℕ → ℝ) (hc_nonneg : ∀ e k, 0 ≤ c e k) (hc_mono : ∀ e, Monotone (c e))
    (T : ℝ) (hT : 0 ≤ T) (ε : ℝ) (hε : 0 < ε) (s : Fin n → P) (t : ℕ)
    (ht : (n : ℝ) ^ 3 * (Real.log ((n : ℝ) * Real.log (P.card : ℝ) + T * potentialMax P n c) +
        Real.log (1 / (2 * ε ^ 2))) < t + 1)
    (ht₁ : n = 1 → (n : ℝ) ^ 3 * (Real.log ((n : ℝ) * Real.log (P.card : ℝ) + T * potentialMax P n c) +
        Real.log (1 / (2 * ε ^ 2))) ≤ t) :
    MarkovMixing.tvDist (MarkovMixing.rowDist (relaxedLogit P n c T) t s) (gibbs P n c T) ≤ ε := by
  let : Nonempty P := ⟨s ⟨0,hn⟩⟩
  let B := (n : ℝ) * Real.log (P.card : ℝ) + T * potentialMax P n c
  let W := gibbs P n c T
  let K := relaxedLogit P n c T
  have hB : log (W s)⁻¹ ≤ B := by
    have p : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨_,(s ⟨0,hn⟩).property⟩
    have l := log_le_log (inv_pos.mpr (show 0 < W s from gpos s))
      (gibbs_inv_le P hP n hn c hc_nonneg hc_mono T hT s)
    rwa [log_mul (pow_pos p _).ne' (exp_pos _).ne',log_pow,log_exp] at l
  apply ciSup_le
  intro S
  let x := (∑ y ∈ S,rowDist K t s y) - ∑ y ∈ S,W y
  have endgame (a : ℝ) (ha : log B + log (1/(2*ε^2)) ≤ a)
      (l : 2*x^2 ≤ exp (-a) * log (W s)⁻¹) : |x| ≤ ε := by
    have v : exp (-a)*log (W s)⁻¹ ≤ 2*ε^2 := by
      apply le_trans (mul_le_mul_of_nonneg_left hB (exp_pos _).le)
      by_cases b : 0 < B
      · rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
        have a' := exp_le_exp.mpr ha
        rw [exp_add,exp_log b,exp_log (by positivity),← mul_div_assoc,mul_one] at a'
        exact (div_le_iff₀ (by positivity)).mp a'
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (not_lt.mp b)) (by positivity)
    nlinarith [sq_abs x,abs_nonneg x]
  by_cases hn1 : n = 1
  · subst n
    have hv : log B + log (1/(2*ε^2)) ≤ t := by
      simpa [B] using ht₁ rfl
    exact endgame t hv (single_bound K (fun _ _ => single_relax ..) gpos gsum s S t)
  have h2 : 2 ≤ n := by omega
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv : log B + log (1/(2*ε^2)) ≤ ((t:ℝ)+1)/n^3 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact ht.le
  apply endgame _ hv
  rw [← neg_div]
  exact tv_bound h2 (game hP hc_mono hT) gsum K (relax_next h2) s t S
