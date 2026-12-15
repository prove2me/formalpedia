-- Prove2me | solution 1 for EdgeTransBiCayley.BiDihedrant.example_6_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:28:02.63547+00:00
-- url     : https://prove2.me/submissions/1a67ee85-b838-406f-8870-fb4e7f534cb7

import Mathlib
import Definitions.hex_c2.hex_fb.Def_EdgeTransBiCayley_BiDihedrant_Gamma
open Pointwise
set_option linter.unusedSectionVars false

namespace EdgeTransBiCayley.BiDihedrant
namespace E62

variable {n lam k : ℕ} [NeZero n]

lemma cast_c (i : ℕ) : ((cParam lam i : ℕ) : ZMod n) = ∑ j ∈ Finset.range (i+1), (lam : ZMod n)^(2*j) := by
  simp [cParam]

lemma cast_d (i : ℕ) : ((dParam lam i : ℕ) : ZMod n) = (lam : ZMod n) * ((cParam lam i : ℕ) : ZMod n) := by
  simp [dParam]

lemma c_succ (i : ℕ) : ((cParam lam (i+1) : ℕ) : ZMod n) = 1 + (lam:ZMod n)^2 * ((cParam lam i : ℕ) : ZMod n) := by
  rw [cast_c, cast_c, Finset.sum_range_succ' _ (i+1), Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring

lemma c_zero : ((cParam lam 0 : ℕ) : ZMod n) = 1 := by simp [cParam]

lemma geom (i : ℕ) : ((lam : ZMod n)^2 - 1) * ((cParam lam i : ℕ) : ZMod n) = (lam : ZMod n)^(2*(i+1)) - 1 := by
  induction i with
  | zero => simp [cParam]
  | succ i ih =>
    rw [c_succ]
    have : ((lam : ZMod n)^2 - 1) * (1 + (lam:ZMod n)^2 * ((cParam lam i : ℕ) : ZMod n))
       = ((lam : ZMod n)^2 - 1) + (lam:ZMod n)^2 * (((lam : ZMod n)^2 - 1) * ((cParam lam i : ℕ) : ZMod n)) := by ring
    rw [this, ih]; ring

lemma unit_of (h : Ex62Hyp n lam k) : IsUnit (lam : ZMod n) := by
  obtain ⟨_, hk, ho, _⟩ := h
  apply IsUnit.of_pow_eq_one (n := 2*k) _ (by omega)
  rw [← ho]; exact pow_orderOf_eq_one _

lemma pow_ne (h : Ex62Hyp n lam k) {m : ℕ} (hm : 0 < m) (hmk : m < 2 * k) :
    (lam : ZMod n)^m ≠ 1 := by
  obtain ⟨_, hk, ho, _⟩ := h
  intro h1
  have := orderOf_le_of_pow_eq_one hm h1
  omega

lemma c_inj (h : Ex62Hyp n lam k) {i j : ℕ} (hi : i < k) (hj : j < k)
    (e : ((cParam lam i : ℕ) : ZMod n) = ((cParam lam j : ℕ) : ZMod n)) : i = j := by
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi e.symm (Ne.symm hne) (by omega)
  have hu := unit_of h
  have g1 := geom (n := n) (lam := lam) i
  have g2 := geom (n := n) (lam := lam) j
  rw [e] at g1
  have h3 : (lam : ZMod n)^(2*(j+1)) = (lam : ZMod n)^(2*(i+1)) := by
    have := g1.symm.trans g2
    linear_combination -this
  have h4 : (lam : ZMod n)^(2*(j-i)) = 1 := by
    have hu' : IsUnit ((lam : ZMod n)^(2*(i+1))) := hu.pow _
    have : (lam : ZMod n)^(2*(j+1)) = (lam : ZMod n)^(2*(j-i)) * (lam : ZMod n)^(2*(i+1)) := by
      rw [← pow_add]; congr 1; omega
    rw [this] at h3
    exact (hu'.mul_left_inj (b := (lam : ZMod n)^(2*(j-i))) (c := 1)).1 (by rw [one_mul]; exact h3)
  exact pow_ne h (by omega) (by omega) h4


lemma c_last (h : Ex62Hyp n lam k) : ((cParam lam (k-1) : ℕ) : ZMod n) = 0 := by
  obtain ⟨_, hk, _, hs⟩ := h
  rw [cast_c, show k - 1 + 1 = k by omega]; exact hs

lemma key5 (h : Ex62Hyp n lam k) {i : ℕ} (hi : i < k) :
    1 + (lam : ZMod n) * ((dParam lam i : ℕ) : ZMod n) = ((cParam lam ((i+1) % k) : ℕ) : ZMod n) := by
  rw [cast_d]
  by_cases h1 : i + 1 < k
  · rw [Nat.mod_eq_of_lt h1, c_succ]; ring
  · have : i = k - 1 := by omega
    have h2 : (i+1) % k = 0 := by
      rw [show i + 1 = k by omega]; exact Nat.mod_self k
    rw [h2, c_zero, this, c_last h]; ring

def alphaAut (u w : ZMod n) (h1 : w*u=1) (h2 : u*w=1) : MulAut (DihedralGroup n) where
  toFun := fun v => match v with | .r j => .r (u*j) | .sr j => .sr (u*j+1)
  invFun := fun v => match v with | .r j => .r (w*j) | .sr j => .sr (w*(j-1))
  left_inv := by
    intro v; cases v <;> simp [← mul_assoc, h1]
  right_inv := by
    intro v; cases v <;> simp [← mul_assoc, h2]
  map_mul' := by
    intro a b; cases a <;> cases b <;> simp [mul_add, mul_sub] <;> ring

lemma alphaAut_r (u w : ZMod n) (h1 : w*u=1) (h2 : u*w=1) (j : ZMod n) :
    alphaAut u w h1 h2 (DihedralGroup.r j) = DihedralGroup.r (u*j) := rfl
lemma alphaAut_sr (u w : ZMod n) (h1 : w*u=1) (h2 : u*w=1) (j : ZMod n) :
    alphaAut u w h1 h2 (DihedralGroup.sr j) = DihedralGroup.sr (u*j+1) := rfl

lemma alpha_image (h : Ex62Hyp n lam k) (w : ZMod n) (h1 : w*(lam:ZMod n)=1) (h2 : (lam:ZMod n)*w=1) :
    (gammaS n lam k).image (alphaAut (lam : ZMod n) w h1 h2) =
      DihedralGroup.sr (0 : ZMod n) • gammaS n lam k := by
  have hk : 2 ≤ k := h.2.1
  ext x
  simp only [gammaS, Finset.mem_image, Finset.mem_union, Finset.mem_range, Finset.mem_smul_finset]
  constructor
  · rintro ⟨s, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩), rfl⟩
    · refine ⟨DihedralGroup.sr (dParam lam i : ZMod n), Or.inr ⟨i, hi, rfl⟩, ?_⟩
      rw [alphaAut_r, cast_d]; simp
    · refine ⟨DihedralGroup.r (cParam lam ((i+1) % k) : ZMod n), Or.inl ⟨_, Nat.mod_lt _ (by omega), rfl⟩, ?_⟩
      rw [alphaAut_sr, ← key5 h hi]; simp [add_comm]
  · rintro ⟨s, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩), rfl⟩
    · -- sr0 * r c_i = sr c_i = α (sr d_j) with (j+1)%k = i
      have : ∃ j, j < k ∧ (j+1) % k = i := by
        by_cases h0 : i = 0
        · exact ⟨k-1, by omega, by rw [show k - 1 + 1 = k by omega, Nat.mod_self]; exact h0.symm⟩
        · exact ⟨i-1, by omega, by rw [show i - 1 + 1 = i by omega]; exact Nat.mod_eq_of_lt hi⟩
      obtain ⟨j, hj, hji⟩ := this
      refine ⟨DihedralGroup.sr (dParam lam j : ZMod n), Or.inr ⟨j, hj, rfl⟩, ?_⟩
      rw [alphaAut_sr, add_comm, key5 h hj, hji]; simp
    · refine ⟨DihedralGroup.r (cParam lam i : ZMod n), Or.inl ⟨i, hi, rfl⟩, ?_⟩
      rw [alphaAut_r, cast_d]; simp


lemma card_S (h : Ex62Hyp n lam k) : (gammaS n lam k).card = 2 * k := by
  have hu := unit_of h
  unfold gammaS
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
  · simp; ring
  · intro i hi j hj e
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [DihedralGroup.sr.injEq, cast_d] at e
    exact c_inj h hi hj ((hu.mul_right_inj).1 e)
  · intro i hi j hj e
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [DihedralGroup.r.injEq] at e
    exact c_inj h hi hj e
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨j, _, hj⟩ := hx'
    cases hj

lemma degree_eq (h : Ex62Hyp n lam k) (v : DihedralGroup n ⊕ DihedralGroup n) :
    (gammaData n lam k).graph.degree v = 2 * k := by
  rw [← card_S h]
  have hS : (gammaData n lam k).S = gammaS n lam k := rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl a =>
    have : (gammaData n lam k).graph.neighborFinset (.inl a) =
        (gammaS n lam k).image (fun s => (Sum.inr (s * a) : DihedralGroup n ⊕ DihedralGroup n)) := by
      ext x
      cases x with
      | inl b =>
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        show b * a⁻¹ ∈ (∅ : Finset (DihedralGroup n)) ↔ _
        simp
      | inr b =>
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        show b * a⁻¹ ∈ gammaS n lam k ↔ _
        constructor
        · intro hb; exact ⟨b * a⁻¹, hb, by simp⟩
        · rintro ⟨s, hs, hsb⟩
          simp only [Sum.inr.injEq] at hsb
          subst hsb; simpa using hs
    rw [this, Finset.card_image_of_injective]
    intro x y hxy; simpa using hxy
  | inr a =>
    have : (gammaData n lam k).graph.neighborFinset (.inr a) =
        (gammaS n lam k).image (fun s => (Sum.inl (s⁻¹ * a) : DihedralGroup n ⊕ DihedralGroup n)) := by
      ext x
      cases x with
      | inr b =>
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        show b * a⁻¹ ∈ (∅ : Finset (DihedralGroup n)) ↔ _
        simp
      | inl b =>
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        show a * b⁻¹ ∈ gammaS n lam k ↔ _
        constructor
        · intro hb; exact ⟨a * b⁻¹, hb, by simp⟩
        · rintro ⟨s, hs, hsb⟩
          simp only [Sum.inl.injEq] at hsb
          subst hsb; simpa using hs
    rw [this, Finset.card_image_of_injective]
    intro x y hxy; simpa using hxy

section conn
variable (h : Ex62Hyp n lam k)

def Pg (g : DihedralGroup n) : Prop :=
  ∀ a, (gammaData n lam k).graph.Reachable (.inl a) (.inl (g * a))

lemma Pg_one : Pg (n := n) (lam := lam) (k := k) 1 := fun a => by simp [SimpleGraph.Reachable.refl]

lemma Pg_mul {g1 g2 : DihedralGroup n} (h1 : Pg (lam := lam) (k := k) g1) (h2 : Pg (lam := lam) (k := k) g2) :
    Pg (lam := lam) (k := k) (g1 * g2) := fun a => by
  have := (h2 a).trans (h1 (g2 * a))
  rwa [mul_assoc]

lemma Pg_step {s s' : DihedralGroup n} (hs : s ∈ gammaS n lam k) (hs' : s' ∈ gammaS n lam k) :
    Pg (lam := lam) (k := k) (s'⁻¹ * s) := fun a => by
  have e1 : (gammaData n lam k).graph.Adj (.inl a) (.inr (s * a)) := by
    show s * a * a⁻¹ ∈ gammaS n lam k
    simpa using hs
  have e2 : (gammaData n lam k).graph.Adj (.inr (s * a)) (.inl (s'⁻¹ * s * a)) := by
    show s * a * (s'⁻¹ * s * a)⁻¹ ∈ gammaS n lam k
    simpa [mul_assoc] using hs'
  exact e1.reachable.trans e2.reachable

lemma connected (h : Ex62Hyp n lam k) : (gammaData n lam k).graph.Connected := by
  have hk : 2 ≤ k := h.2.1
  have hu := unit_of h
  have mem_r : ∀ i, i < k → DihedralGroup.r (cParam lam i : ZMod n) ∈ gammaS n lam k := fun i hi => by
    simp only [gammaS, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl ⟨i, hi, rfl⟩
  have mem_sr : ∀ i, i < k → DihedralGroup.sr (dParam lam i : ZMod n) ∈ gammaS n lam k := fun i hi => by
    simp only [gammaS, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨i, hi, rfl⟩
  -- r(u^2) ∈ P
  have hr1 : Pg (lam := lam) (k := k) (DihedralGroup.r ((lam : ZMod n)^2)) := by
    have := Pg_step (lam := lam) (k := k) (mem_r 1 (by omega)) (mem_r 0 (by omega))
    simpa [c_succ, c_zero] using this
  have hrm : ∀ m : ℕ, Pg (lam := lam) (k := k) (DihedralGroup.r ((m : ZMod n) * (lam : ZMod n)^2)) := by
    intro m
    induction m with
    | zero => simpa using Pg_one (lam := lam) (k := k)
    | succ m ih =>
      have := Pg_mul hr1 ih
      convert this using 2
      simp only [DihedralGroup.r_mul_r]; push_cast; ring_nf
  obtain ⟨w', hw'⟩ := (hu.pow 2).exists_right_inv
  have hrx : ∀ x : ZMod n, Pg (lam := lam) (k := k) (DihedralGroup.r x) := by
    intro x
    have := hrm (x * w').val
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm w', hw', mul_one] at this
    exact this
  have hsr0 : Pg (lam := lam) (k := k) (DihedralGroup.sr ((lam : ZMod n) + 1)) := by
    have := Pg_step (lam := lam) (k := k) (mem_r 0 (by omega)) (mem_sr 0 (by omega))
    simpa [cast_d, c_zero] using this
  have hsrx : ∀ x : ZMod n, Pg (lam := lam) (k := k) (DihedralGroup.sr x) := by
    intro x
    have := Pg_mul hsr0 (hrx (x - ((lam : ZMod n) + 1)))
    simpa using this
  have hall : ∀ g : DihedralGroup n, Pg (lam := lam) (k := k) g := by
    intro g; cases g with
    | r x => exact hrx x
    | sr x => exact hsrx x
  have reach : ∀ v, (gammaData n lam k).graph.Reachable (.inl 1) v := by
    intro v
    cases v with
    | inl g => simpa using hall g 1
    | inr g =>
      have e : (gammaData n lam k).graph.Adj (.inl ((DihedralGroup.r (cParam lam 0 : ZMod n))⁻¹ * g)) (.inr g) := by
        show g * ((DihedralGroup.r (cParam lam 0 : ZMod n))⁻¹ * g)⁻¹ ∈ gammaS n lam k
        simpa using mem_r 0 (by omega)
      have := hall ((DihedralGroup.r (cParam lam 0 : ZMod n))⁻¹ * g) 1
      simp only [mul_one] at this
      exact this.trans e.reachable
  haveI : Nonempty (DihedralGroup n ⊕ DihedralGroup n) := ⟨.inl 1⟩
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

end conn


section et
variable {V : Type*} {G : SimpleGraph V} (K : Subgroup (G ≃g G))

def ER (e e' : Sym2 V) : Prop := ∃ φ ∈ K, Sym2.map φ e = e'

lemma ER_refl (e : Sym2 V) : ER K e e := ⟨1, K.one_mem, by simp⟩

lemma ER_trans {e e' e'' : Sym2 V} (h1 : ER K e e') (h2 : ER K e' e'') : ER K e e'' := by
  obtain ⟨φ1, m1, r1⟩ := h1
  obtain ⟨φ2, m2, r2⟩ := h2
  refine ⟨φ2 * φ1, K.mul_mem m2 m1, ?_⟩
  rw [← r2, ← r1, Sym2.map_map]; rfl

lemma ER_symm {e e' : Sym2 V} (h1 : ER K e e') : ER K e' e := by
  obtain ⟨φ1, m1, r1⟩ := h1
  refine ⟨φ1⁻¹, K.inv_mem m1, ?_⟩
  rw [← r1, Sym2.map_map]
  have : (⇑(φ1⁻¹) ∘ ⇑φ1) = id := by
    funext x; exact φ1.symm_apply_apply x
  rw [this]; simp
end et

lemma sr0_sr0 (y : DihedralGroup n) : DihedralGroup.sr (0 : ZMod n) * (DihedralGroup.sr (0 : ZMod n) * y) = y := by
  rw [← mul_assoc]; simp

section sig
variable (h : Ex62Hyp n lam k) (w : ZMod n) (h1 : w*(lam:ZMod n)=1) (h2 : (lam:ZMod n)*w=1)
include h

lemma sigma_mem_iff (x : DihedralGroup n) :
    DihedralGroup.sr (0 : ZMod n) * alphaAut (lam : ZMod n) w h1 h2 x ∈ gammaS n lam k ↔ x ∈ gammaS n lam k := by
  have himg := alpha_image h w h1 h2
  constructor
  · intro hx
    have : alphaAut (lam : ZMod n) w h1 h2 x ∈ DihedralGroup.sr (0 : ZMod n) • gammaS n lam k := by
      rw [Finset.mem_smul_finset]
      exact ⟨_, hx, sr0_sr0 _⟩
    rw [← himg, Finset.mem_image] at this
    obtain ⟨y, hy, hyx⟩ := this
    have := (alphaAut (lam : ZMod n) w h1 h2).injective hyx
    rwa [this] at hy
  · intro hx
    have : alphaAut (lam : ZMod n) w h1 h2 x ∈ DihedralGroup.sr (0 : ZMod n) • gammaS n lam k := by
      rw [← himg]; exact Finset.mem_image_of_mem _ hx
    rw [Finset.mem_smul_finset] at this
    obtain ⟨s, hs, hsx⟩ := this
    rw [← hsx]; show DihedralGroup.sr (0 : ZMod n) * (DihedralGroup.sr (0 : ZMod n) * s) ∈ _
    rw [sr0_sr0]; exact hs

def sigmaAut : (gammaData n lam k).graph ≃g (gammaData n lam k).graph where
  toEquiv := sigmaPerm (alphaAut (lam : ZMod n) w h1 h2) (DihedralGroup.sr (0 : ZMod n))
  map_rel_iff' := by
    intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        show _ * _ ∈ (∅ : Finset (DihedralGroup n)) ↔ _ * _ ∈ (∅ : Finset (DihedralGroup n))
        simp
      | inr b =>
        show DihedralGroup.sr (0 : ZMod n) * alphaAut (lam : ZMod n) w h1 h2 b * (alphaAut (lam : ZMod n) w h1 h2 a)⁻¹ ∈ gammaS n lam k ↔ b * a⁻¹ ∈ gammaS n lam k
        rw [← sigma_mem_iff h w h1 h2 (b * a⁻¹)]; simp [mul_assoc]
    | inr a =>
      cases b with
      | inl b =>
        show DihedralGroup.sr (0 : ZMod n) * alphaAut (lam : ZMod n) w h1 h2 a * (alphaAut (lam : ZMod n) w h1 h2 b)⁻¹ ∈ gammaS n lam k ↔ a * b⁻¹ ∈ gammaS n lam k
        rw [← sigma_mem_iff h w h1 h2 (a * b⁻¹)]; simp [mul_assoc]
      | inr b =>
        show _ * _ ∈ (∅ : Finset (DihedralGroup n)) ↔ _ * _ ∈ (∅ : Finset (DihedralGroup n))
        simp

lemma sigmaAut_apply (v) : sigmaAut h w h1 h2 v =
    sigmaPerm (alphaAut (lam : ZMod n) w h1 h2) (DihedralGroup.sr (0 : ZMod n)) v := rfl

lemma sigma_conj (x : DihedralGroup n) :
    sigmaAut h w h1 h2 * rightMul (gammaData n lam k) x =
      rightMul (gammaData n lam k) (alphaAut (lam : ZMod n) w h1 h2 x) * sigmaAut h w h1 h2 := by
  ext v
  cases v with
  | inl a => simp [sigmaAut_apply, sigmaPerm, rightMul, rightMulPerm]
  | inr a => simp [sigmaAut_apply, sigmaPerm, rightMul, rightMulPerm, mul_assoc]

end sig


lemma RH_conj_le (D : BiCayData (DihedralGroup n)) (ψ : D.graph ≃g D.graph)
    (hψ : ∀ x, ψ * rightMul D x * ψ⁻¹ ∈ RH D) : ∀ g ∈ RH D, ψ * g * ψ⁻¹ ∈ RH D := by
  intro g hg
  have : RH D ≤ (RH D).comap (MulAut.conj ψ).toMonoidHom := by
    unfold RH; rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact hψ x
  have := this hg
  simpa using this

lemma rightMul_mem (D : BiCayData (DihedralGroup n)) (x : DihedralGroup n) : rightMul D x ∈ RH D :=
  Subgroup.subset_closure ⟨x, rfl⟩

section sig2
variable (h : Ex62Hyp n lam k) (w : ZMod n) (h1 : w*(lam:ZMod n)=1) (h2 : (lam:ZMod n)*w=1)
include h

lemma sigma_norm : sigmaAut h w h1 h2 ∈ normRH (gammaData n lam k) := by
  rw [normRH, Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · intro hg
    refine RH_conj_le _ _ (fun x => ?_) g hg
    rw [sigma_conj]
    simpa using rightMul_mem (gammaData n lam k) _
  · intro hg
    have hψ : ∀ x, (sigmaAut h w h1 h2)⁻¹ * rightMul (gammaData n lam k) x * (sigmaAut h w h1 h2)⁻¹⁻¹
        ∈ RH (gammaData n lam k) := by
      intro x
      have e := sigma_conj h w h1 h2 ((alphaAut (lam : ZMod n) w h1 h2).symm x)
      rw [MulEquiv.apply_symm_apply] at e
      have : (sigmaAut h w h1 h2)⁻¹ * rightMul (gammaData n lam k) x * (sigmaAut h w h1 h2)⁻¹⁻¹
          = rightMul (gammaData n lam k) ((alphaAut (lam : ZMod n) w h1 h2).symm x) := by
        rw [inv_inv, mul_assoc, ← e, inv_mul_cancel_left]
      rw [this]; exact rightMul_mem _ _
    have := RH_conj_le _ _ hψ _ hg
    simpa [mul_assoc] using this

lemma sigma_vals :
    sigmaAut h w h1 h2 (.inl 1) = .inl 1 ∧ ∀ i < k,
      sigmaAut h w h1 h2 (.inr (DihedralGroup.r (cParam lam i : ZMod n))) =
        .inr (DihedralGroup.sr (dParam lam i : ZMod n)) ∧
      sigmaAut h w h1 h2 (.inr (DihedralGroup.sr (dParam lam i : ZMod n))) =
        .inr (DihedralGroup.r (cParam lam ((i+1) % k) : ZMod n)) := by
  refine ⟨by simp [sigmaAut_apply, sigmaPerm], fun i hi => ⟨?_, ?_⟩⟩
  · simp only [sigmaAut_apply, sigmaPerm, Equiv.coe_fn_mk, alphaAut_r, cast_d]
    simp
  · simp only [sigmaAut_apply, sigmaPerm, Equiv.coe_fn_mk, alphaAut_sr]
    rw [add_comm, key5 h hi]; simp

lemma et : IsEdgeTransitiveOn (gammaData n lam k).graph (normRH (gammaData n lam k)) := by
  obtain ⟨hu0⟩ : Nonempty (IsUnit (lam : ZMod n)) := ⟨unit_of h⟩
  obtain ⟨w, h2⟩ := hu0.exists_right_inv
  have h1 : w * (lam : ZMod n) = 1 := by rw [mul_comm]; exact h2
  have hk : 2 ≤ k := h.2.1
  set K := normRH (gammaData n lam k) with hK
  have hR : ∀ x, rightMul (gammaData n lam k) x ∈ K := fun x =>
    (Subgroup.le_normalizer) (rightMul_mem _ x)
  have hσ : sigmaAut h w h1 h2 ∈ K := sigma_norm h w h1 h2
  obtain ⟨hv0, hv⟩ := sigma_vals h w h1 h2
  let Ec : ℕ → Sym2 (DihedralGroup n ⊕ DihedralGroup n) := fun i =>
    s(.inl 1, .inr (DihedralGroup.r (cParam lam i : ZMod n)))
  let Ed : ℕ → Sym2 (DihedralGroup n ⊕ DihedralGroup n) := fun i =>
    s(.inl 1, .inr (DihedralGroup.sr (dParam lam i : ZMod n)))
  have hcd : ∀ i < k, ER K (Ec i) (Ed i) := fun i hi =>
    ⟨_, hσ, by simp only [Ec, Ed, Sym2.map_pair_eq]; rw [hv0, (hv i hi).1]⟩
  have hdc : ∀ i < k, ER K (Ed i) (Ec ((i+1) % k)) := fun i hi =>
    ⟨_, hσ, by simp only [Ec, Ed, Sym2.map_pair_eq]; rw [hv0, (hv i hi).2]⟩
  have hchain : ∀ i < k, ER K (Ec 0) (Ec i) := by
    intro i
    induction i with
    | zero => intro _; exact ER_refl K _
    | succ i ih =>
      intro hi
      have := ER_trans K (ih (by omega)) (ER_trans K (hcd i (by omega)) (hdc i (by omega)))
      rwa [Nat.mod_eq_of_lt hi] at this
  have hE : ∀ e ∈ (gammaData n lam k).graph.edgeSet, ER K (Ec 0) e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have key : ∀ (g : DihedralGroup n) (g' : DihedralGroup n),
          g' * g⁻¹ ∈ gammaS n lam k → ER K (Ec 0) s(.inl g, .inr g') := by
        intro g g' hg
        have hs : ER K (Ec 0) s(.inl 1, .inr (g' * g⁻¹)) := by
          simp only [gammaS, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hg
          rcases hg with ⟨i, hi, hie⟩ | ⟨i, hi, hie⟩
          · rw [← hie]; exact hchain i hi
          · rw [← hie]; exact ER_trans K (hchain i hi) (hcd i hi)
        refine ER_trans K hs ⟨rightMul (gammaData n lam k) g, hR g, ?_⟩
        simp [Sym2.map_pair_eq, rightMul, rightMulPerm]
      cases a with
      | inl a =>
        cases b with
        | inl b => exact absurd he (by
            intro hh
            have : b * a⁻¹ ∈ (∅ : Finset (DihedralGroup n)) := hh
            simp at this)
        | inr b => exact key a b he
      | inr a =>
        cases b with
        | inl b => rw [Sym2.eq_swap]; exact key b a he
        | inr b => exact absurd he (by
            intro hh
            have : b * a⁻¹ ∈ (∅ : Finset (DihedralGroup n)) := hh
            simp at this)
  intro e he e' he'
  exact ER_trans K (ER_symm K (hE e he)) (hE e' he')

end sig2

theorem main (n lam k : ℕ) [NeZero n] (h : Ex62Hyp n lam k) :
    (gammaData n lam k).graph.Connected ∧
    (gammaS n lam k).card = 2 * k ∧
    (∀ v, (gammaData n lam k).graph.degree v = 2 * k) ∧
    ((cParam lam (k - 1) : ZMod n) = 0 ∧ (dParam lam (k - 1) : ZMod n) = 0) ∧
    (∀ i ∈ Finset.range k,
      (1 + (lam : ZMod n) * (dParam lam i : ZMod n)) = (cParam lam ((i + 1) % k) : ZMod n)) ∧
    (∃ α : MulAut (DihedralGroup n),
      α (DihedralGroup.r (1 : ZMod n)) = DihedralGroup.r (lam : ZMod n) ∧
      α (DihedralGroup.sr (0 : ZMod n)) = DihedralGroup.sr (1 : ZMod n) ∧
      (gammaS n lam k).image α = DihedralGroup.sr (0 : ZMod n) • gammaS n lam k ∧
      (∃ φ ∈ normRH (gammaData n lam k), ∀ v, φ v = sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) v) ∧
      sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) (.inl (1 : DihedralGroup n)) = .inl (1 : DihedralGroup n) ∧
      ∀ i ∈ Finset.range k,
        sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) (.inr (DihedralGroup.r (cParam lam i : ZMod n))) =
            .inr (DihedralGroup.sr (dParam lam i : ZMod n)) ∧
        sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) (.inr (DihedralGroup.sr (dParam lam i : ZMod n))) =
            .inr (DihedralGroup.r (cParam lam ((i + 1) % k) : ZMod n))) ∧
    IsEdgeTransitiveOn (gammaData n lam k).graph (normRH (gammaData n lam k)) := by
  obtain ⟨hu0⟩ : Nonempty (IsUnit (lam : ZMod n)) := ⟨unit_of h⟩
  obtain ⟨w, h2⟩ := hu0.exists_right_inv
  have h1 : w * (lam : ZMod n) = 1 := by rw [mul_comm]; exact h2
  refine ⟨connected h, card_S h, degree_eq h, ⟨c_last h, ?_⟩, fun i hi => key5 h (Finset.mem_range.1 hi),
    ⟨alphaAut (lam : ZMod n) w h1 h2, by simp [alphaAut_r], by simp [alphaAut_sr],
      alpha_image h w h1 h2, ⟨sigmaAut h w h1 h2, sigma_norm h w h1 h2, fun v => rfl⟩, ?_, ?_⟩, et h⟩
  · rw [cast_d, c_last h, mul_zero]
  · simp [sigmaPerm]
  · intro i hi
    have := sigma_vals h w h1 h2
    exact this.2 i (Finset.mem_range.1 hi)

end E62
end EdgeTransBiCayley.BiDihedrant

open EdgeTransBiCayley.BiDihedrant

theorem solution (n lam k : ℕ) [NeZero n] (h : Ex62Hyp n lam k) :
    (gammaData n lam k).graph.Connected ∧
    (gammaS n lam k).card = 2 * k ∧
    (∀ v, (gammaData n lam k).graph.degree v = 2 * k) ∧
    ((cParam lam (k - 1) : ZMod n) = 0 ∧ (dParam lam (k - 1) : ZMod n) = 0) ∧
    (∀ i ∈ Finset.range k,
      (1 + (lam : ZMod n) * (dParam lam i : ZMod n)) = (cParam lam ((i + 1) % k) : ZMod n)) ∧
    (∃ α : MulAut (DihedralGroup n),
      α (DihedralGroup.r (1 : ZMod n)) = DihedralGroup.r (lam : ZMod n) ∧
      α (DihedralGroup.sr (0 : ZMod n)) = DihedralGroup.sr (1 : ZMod n) ∧
      (gammaS n lam k).image α = DihedralGroup.sr (0 : ZMod n) • gammaS n lam k ∧
      (∃ φ ∈ normRH (gammaData n lam k), ∀ v, φ v = sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) v) ∧
      sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) (.inl (1 : DihedralGroup n)) = .inl (1 : DihedralGroup n) ∧
      ∀ i ∈ Finset.range k,
        sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) (.inr (DihedralGroup.r (cParam lam i : ZMod n))) =
            .inr (DihedralGroup.sr (dParam lam i : ZMod n)) ∧
        sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) (.inr (DihedralGroup.sr (dParam lam i : ZMod n))) =
            .inr (DihedralGroup.r (cParam lam ((i + 1) % k) : ZMod n))) ∧
    IsEdgeTransitiveOn (gammaData n lam k).graph (normRH (gammaData n lam k)) :=
  E62.main n lam k h
