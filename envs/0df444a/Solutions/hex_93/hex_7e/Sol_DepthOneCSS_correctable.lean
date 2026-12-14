-- Prove2me | solution 1 for DepthOneCSS.correctable
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:56:53.111076+00:00
-- url     : https://prove2.me/submissions/32ce5e58-d323-4048-98a3-1a3a3a0e6c19

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace P2M_937e8bf4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma bvec_neg (v : BVec ι) : -v = v := by
  funext i; simp [ZMod.neg_eq_self_mod_two]

lemma bvec_sub (u v : BVec ι) : u - v = u + v := by
  rw [sub_eq_add_neg, bvec_neg]

lemma bvec_add_self (v : BVec ι) : v + v = 0 := by
  funext i; simp [CharTwo.add_self_eq_zero]

lemma bvec_add_add_cancel (x v : BVec ι) : x + v + v = x := by
  rw [add_assoc, bvec_add_self, add_zero]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma perp_perp (Y : Submodule (ZMod 2) (BVec ι)) : perp (perp Y) = Y := by
  unfold perp
  apply LinearMap.BilinForm.orthogonal_orthogonal
  · constructor
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct, Pi.single_apply] using this
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct, Pi.single_apply] using this
  · intro m n h
    simp only [dotProductBilin_apply_apply] at h ⊢
    rw [dotProduct_comm]; exact h

lemma exists_of_not_mem (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) (hv : v ∉ Y) :
    ∃ w ∈ perp Y, w ⬝ᵥ v = 1 := by
  rw [← perp_perp Y, mem_perp] at hv
  push_neg at hv
  obtain ⟨w, hw, hne⟩ := hv
  refine ⟨w, hw, ?_⟩
  rcases zmod2_cases (w ⬝ᵥ v) with h | h
  · exact absurd h hne
  · exact h

lemma pauliX_mulVec (a : BVec ι) (ψ : Vec ι) : pauliX a *ᵥ ψ = fun x => ψ (x + a) := by
  funext x
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have : ∀ y : BVec ι, (x = y + a) ↔ (y = x + a) := by
    intro y; constructor <;> intro h <;> subst h <;> simp [bvec_add_add_cancel]
  simp only [this]
  simp

lemma pauliZ_mulVec (b : BVec ι) (ψ : Vec ι) :
    pauliZ b *ᵥ ψ = fun x => (-1 : ℂ) ^ (b ⬝ᵥ x).val * ψ x := by
  funext x
  simp [pauliZ, mulVec_diagonal]

lemma mem_codeSpace (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, pauliX g *ᵥ ψ = ψ) ∧ (∀ h ∈ C.SZ, pauliZ h *ᵥ ψ = ψ) := by
  simp only [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero]

lemma code_inv {C : CSSCode ι} {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {g : BVec ι} (hg : g ∈ C.SX)
    (x : BVec ι) : ψ (x + g) = ψ x := by
  have := congrFun (((mem_codeSpace C ψ).mp hψ).1 g hg) x
  rw [pauliX_mulVec] at this
  exact this

lemma neg_one_pow_val (z : ZMod 2) : (-1 : ℂ) ^ z.val = if z = 0 then 1 else -1 := by
  rcases zmod2_cases z with h | h <;> subst h <;> simp [ZMod.val_one]

lemma code_supp {C : CSSCode ι} {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {x : BVec ι}
    (hx : ψ x ≠ 0) : x ∈ perp C.SZ := by
  intro h hh
  have := congrFun (((mem_codeSpace C ψ).mp hψ).2 h hh) x
  rw [pauliZ_mulVec] at this
  simp only at this
  show h ⬝ᵥ x = 0
  by_contra hne
  rw [neg_one_pow_val, if_neg hne] at this
  apply hx
  have h2 : (2 : ℂ) * ψ x = 0 := by linear_combination -this
  simpa using h2


open Classical in
noncomputable def cosetVec (C : CSSCode ι) (c : BVec ι) : Vec ι :=
  fun x => if x + c ∈ C.SX then 1 else 0

lemma cosetVec_mem (C : CSSCode ι) (hC : C.IsValid) (c : BVec ι) (hc : c ∈ perp C.SZ) :
    cosetVec C c ∈ codeSpace C := by
  classical
  rw [mem_codeSpace]
  constructor
  · intro g hg
    rw [pauliX_mulVec]
    funext x
    simp only [cosetVec]
    have : x + g + c ∈ C.SX ↔ x + c ∈ C.SX := by
      have e : x + g + c = (x + c) + g := by abel
      rw [e]; exact add_mem_cancel_right hg
    by_cases hx : x + c ∈ C.SX
    · rw [if_pos (this.mpr hx), if_pos hx]
    · rw [if_neg (fun h => hx (this.mp h)), if_neg hx]
  · intro h hh
    rw [pauliZ_mulVec]
    funext x
    simp only [cosetVec]
    by_cases hx : x + c ∈ C.SX
    · rw [if_pos hx]
      have hx' : x ∈ perp C.SZ := by
        have e : x = (x + c) + c := by rw [bvec_add_add_cancel]
        rw [e]; exact (perp C.SZ).add_mem (hC hx) hc
      have : h ⬝ᵥ x = 0 := hx' h hh
      rw [this]; simp
    · rw [if_neg hx]; simp

open Classical in
lemma cosetVec_dot (C : CSSCode ι) (c c' : BVec ι) :
    star (cosetVec C c) ⬝ᵥ cosetVec C c' =
      ∑ x, (if x + c ∈ C.SX ∧ x + c' ∈ C.SX then (1 : ℂ) else 0) := by
  classical
  simp only [dotProduct, cosetVec, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h1 : x + c ∈ C.SX <;> by_cases h2 : x + c' ∈ C.SX <;> simp [h1, h2]

lemma cosetVec_self_ne (C : CSSCode ι) (c : BVec ι) :
    star (cosetVec C c) ⬝ᵥ cosetVec C c ≠ 0 := by
  classical
  rw [cosetVec_dot, Finset.sum_boole]
  simp only [and_self, ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero]
  intro h
  have : c ∈ (univ.filter fun x => x + c ∈ C.SX) := by
    simp [bvec_add_self, C.SX.zero_mem]
  rw [h] at this
  simp at this

lemma neg_one_pow_add_val (u v : ZMod 2) :
    (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val = (-1 : ℂ) ^ (u + v).val := by
  rcases zmod2_cases u with h | h <;> rcases zmod2_cases v with h' | h' <;> subst h <;> subst h' <;>
    simp [ZMod.val_one]
  rw [show (1 + 1 : ZMod 2) = 0 by decide]; simp

lemma pauliXZ_mulVec (a b : BVec ι) (φ : Vec ι) :
    (pauliX a * pauliZ b) *ᵥ φ = fun x => (-1 : ℂ) ^ (b ⬝ᵥ (x + a)).val * φ (x + a) := by
  rw [← Matrix.mulVec_mulVec, pauliZ_mulVec, pauliX_mulVec]

lemma not_KL_of_logical (C : CSSCode ι) (hC : C.IsValid) (a b : BVec ι)
    (hab : C.IsNontrivialLogical a b) (c : ℂ)
    (hc : ∀ ψ ∈ codeSpace C, ∀ φ ∈ codeSpace C,
      star ψ ⬝ᵥ ((pauliX a * pauliZ b) *ᵥ φ) = c * (star ψ ⬝ᵥ φ)) : False := by
  classical
  obtain ⟨ha, hb, hnt⟩ := hab
  have h0 : (0 : BVec ι) ∈ perp C.SZ := (perp C.SZ).zero_mem
  by_cases haX : a ∈ C.SX
  · have hbZ : b ∉ C.SZ := fun h => hnt ⟨haX, h⟩
    obtain ⟨a', ha', ha'b⟩ := exists_of_not_mem _ b hbZ
    have hP0 : (pauliX a * pauliZ b) *ᵥ cosetVec C 0 = cosetVec C 0 := by
      rw [pauliXZ_mulVec]
      funext x
      simp only [cosetVec, add_zero]
      by_cases hx : x ∈ C.SX
      · have hxa : x + a ∈ C.SX := C.SX.add_mem hx haX
        rw [if_pos hxa, if_pos hx]
        have : b ⬝ᵥ (x + a) = 0 := by rw [dotProduct_comm]; exact hb _ hxa
        rw [this]; simp
      · have hxa : x + a ∉ C.SX := fun h => hx ((add_mem_cancel_right haX).mp h)
        rw [if_neg hxa, if_neg hx, mul_zero]
    have hP' : (pauliX a * pauliZ b) *ᵥ cosetVec C a' = -cosetVec C a' := by
      rw [pauliXZ_mulVec]
      funext x
      simp only [cosetVec, Pi.neg_apply]
      have e : x + a + a' = (x + a') + a := by abel
      by_cases hx : x + a' ∈ C.SX
      · have hxa : x + a + a' ∈ C.SX := by rw [e]; exact C.SX.add_mem hx haX
        rw [if_pos hxa, if_pos hx]
        have : b ⬝ᵥ (x + a) = 1 := by
          have e2 : x + a = (x + a + a') + a' := by rw [bvec_add_add_cancel]
          rw [e2, dotProduct_add]
          have h1 : b ⬝ᵥ (x + a + a') = 0 := by rw [dotProduct_comm]; exact hb _ hxa
          rw [h1, zero_add, dotProduct_comm, ha'b]
        rw [this]; simp [ZMod.val_one]
      · have hxa : x + a + a' ∉ C.SX := by
          rw [e]; exact fun h => hx ((add_mem_cancel_right haX).mp h)
        rw [if_neg hxa, if_neg hx]; simp
    have e1 := hc _ (cosetVec_mem C hC 0 h0) _ (cosetVec_mem C hC 0 h0)
    have e2 := hc _ (cosetVec_mem C hC a' ha') _ (cosetVec_mem C hC a' ha')
    rw [hP0] at e1
    rw [hP', dotProduct_neg] at e2
    have n1 := cosetVec_self_ne C 0
    have n2 := cosetVec_self_ne C a'
    have hc1 : c = 1 := by
      have : (1 - c) * (star (cosetVec C 0) ⬝ᵥ cosetVec C 0) = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with h | h
      · linear_combination -h
      · exact absurd h n1
    have hc2 : c = -1 := by
      have : (c + 1) * (star (cosetVec C a') ⬝ᵥ cosetVec C a') = 0 := by linear_combination -e2
      rcases mul_eq_zero.mp this with h | h
      · linear_combination h
      · exact absurd h n2
    rw [hc1] at hc2
    norm_num at hc2
  · have hP : (pauliX a * pauliZ b) *ᵥ cosetVec C 0 = cosetVec C a := by
      rw [pauliXZ_mulVec]
      funext x
      simp only [cosetVec, add_zero]
      by_cases hx : x + a ∈ C.SX
      · rw [if_pos hx]
        have : b ⬝ᵥ (x + a) = 0 := by rw [dotProduct_comm]; exact hb _ hx
        rw [this]; simp
      · rw [if_neg hx, mul_zero]
    have e1 := hc _ (cosetVec_mem C hC a ha) _ (cosetVec_mem C hC 0 h0)
    rw [hP] at e1
    have hz : star (cosetVec C a) ⬝ᵥ cosetVec C 0 = 0 := by
      rw [cosetVec_dot]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply haX
      have : a = (x + a) + (x + 0) := by
        rw [add_zero, show x + a + x = a + (x + x) by abel, bvec_add_self, add_zero]
      rw [this]; exact C.SX.add_mem h1 h2
    rw [hz, mul_zero] at e1
    exact cosetVec_self_ne C a e1

lemma pauliXZ_apply (a b : BVec ι) (x y : BVec ι) :
    (pauliX a * pauliZ b) x y = if x = y + a then (-1 : ℂ) ^ (b ⬝ᵥ y).val else 0 := by
  simp [pauliX, pauliZ, Matrix.mul_diagonal]

lemma pauliXZ_mul (a1 b1 a2 b2 : BVec ι) (h : b1 ⬝ᵥ a2 = 0) :
    (pauliX a1 * pauliZ b1) * (pauliX a2 * pauliZ b2) = pauliX (a1 + a2) * pauliZ (b1 + b2) := by
  ext x y
  rw [Matrix.mul_apply, pauliXZ_apply]
  simp_rw [pauliXZ_apply]
  rw [Finset.sum_eq_single (y + a2)]
  · rw [if_pos rfl]
    by_cases hx : x = y + a2 + a1
    · rw [if_pos hx, if_pos (by rw [hx]; abel), neg_one_pow_add_val]
      congr 2
      rw [dotProduct_add, h, add_zero, add_dotProduct]
    · rw [if_neg hx, if_neg (by rw [show y + (a1 + a2) = y + a2 + a1 by abel]; exact hx), zero_mul]
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · intro h; exact absurd (mem_univ _) h


/-- Translation-invariant form of "supported on `A`". -/
def SuppOn (A : Finset ι) (O : Op ι) : Prop :=
  (∀ x y : BVec ι, (∃ i, i ∉ A ∧ x i ≠ y i) → O x y = 0) ∧
  (∀ x y δ : BVec ι, (∀ i ∈ A, δ i = 0) → O (x + δ) (y + δ) = O x y)

lemma suppOn_of_supportedOn {A : Finset ι} {O : Op ι} (h : SupportedOn A O) : SuppOn A O := by
  obtain ⟨OA, hOA⟩ := h
  constructor
  · rintro x y ⟨i, hi, hne⟩
    rw [hOA, if_neg]
    push_neg
    exact ⟨i, hi, hne⟩
  · intro x y δ hδ
    rw [hOA, hOA]
    have e1 : (fun i : {i // i ∈ A} => (x + δ) i.1) = (fun i => x i.1) := by
      funext i; simp [hδ i.1 i.2]
    have e2 : (fun i : {i // i ∈ A} => (y + δ) i.1) = (fun i => y i.1) := by
      funext i; simp [hδ i.1 i.2]
    have e3 : (∀ i, i ∉ A → (x + δ) i = (y + δ) i) ↔ (∀ i, i ∉ A → x i = y i) := by
      simp only [Pi.add_apply, add_left_inj]
    rw [e1, e2]
    by_cases hc : ∀ i, i ∉ A → x i = y i
    · rw [if_pos hc, if_pos (e3.mpr hc)]
    · rw [if_neg hc, if_neg (fun h => hc (e3.mp h))]

def extA (A : Finset ι) (u : {i // i ∈ A} → ZMod 2) : BVec ι :=
  fun i => if h : i ∈ A then u ⟨i, h⟩ else 0

lemma supportedOn_of_suppOn {A : Finset ι} {O : Op ι} (h : SuppOn A O) : SupportedOn A O := by
  refine ⟨fun u v => O (extA A u) (extA A v), ?_⟩
  intro x y
  by_cases hc : ∀ i, i ∉ A → x i = y i
  · rw [if_pos hc]
    set δ : BVec ι := x - extA A (fun i => x i.1) with hδdef
    have hδ : ∀ i ∈ A, δ i = 0 := by
      intro i hi; simp [δ, extA, hi]
    have hx : x = extA A (fun i => x i.1) + δ := by simp [δ]
    have hy : y = extA A (fun i => y i.1) + δ := by
      funext i
      by_cases hi : i ∈ A
      · simp [δ, extA, hi]
      · simp [δ, extA, hi, hc i hi]
    have := h.2 (extA A (fun i => x i.1)) (extA A (fun i => y i.1)) δ hδ
    rw [← hx, ← hy] at this
    exact this
  · rw [if_neg hc]
    push_neg at hc
    exact h.1 x y hc

lemma SuppOn.mono {A A' : Finset ι} {O : Op ι} (h : SuppOn A O) (hAA : A ⊆ A') :
    SuppOn A' O :=
  ⟨fun x y ⟨i, hi, hne⟩ => h.1 x y ⟨i, fun hA => hi (hAA hA), hne⟩,
   fun x y δ hδ => h.2 x y δ (fun i hi => hδ i (hAA hi))⟩

lemma SuppOn.conjTranspose' {A : Finset ι} {O : Op ι} (h : SuppOn A O) : SuppOn A Oᴴ := by
  constructor
  · rintro x y ⟨i, hi, hne⟩
    rw [Matrix.conjTranspose_apply, h.1 y x ⟨i, hi, Ne.symm hne⟩, star_zero]
  · intro x y δ hδ
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, h.2 y x δ hδ]

lemma SuppOn.mul' {A : Finset ι} {O1 O2 : Op ι} (h1 : SuppOn A O1) (h2 : SuppOn A O2) :
    SuppOn A (O1 * O2) := by
  constructor
  · rintro x y ⟨i, hi, hne⟩
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxz : x i = z i
    · rw [h2.1 z y ⟨i, hi, by rw [← hxz]; exact hne⟩, mul_zero]
    · rw [h1.1 x z ⟨i, hi, hxz⟩, zero_mul]
  · intro x y δ hδ
    rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    apply Fintype.sum_equiv (Equiv.addRight δ)
    intro z
    simp only [Equiv.coe_addRight]
    rw [h1.2 x z δ hδ, h2.2 z y δ hδ]

lemma suppOn_pauliX {A : Finset ι} {a : BVec ι} (ha : ∀ i, i ∉ A → a i = 0) :
    SuppOn A (pauliX a) := by
  constructor
  · rintro x y ⟨i, hi, hne⟩
    simp only [pauliX, Matrix.of_apply]
    rw [if_neg]
    intro h
    apply hne
    rw [h]; simp [ha i hi]
  · intro x y δ hδ
    simp only [pauliX, Matrix.of_apply]
    have : (x + δ = y + δ + a) ↔ (x = y + a) := by
      rw [show y + δ + a = (y + a) + δ by abel]
      exact add_left_inj δ
    by_cases hc : x = y + a
    · rw [if_pos hc, if_pos (this.mpr hc)]
    · rw [if_neg hc, if_neg (fun h => hc (this.mp h))]

lemma suppOn_pauliZ {A : Finset ι} {b : BVec ι} (hb : ∀ i, i ∉ A → b i = 0) :
    SuppOn A (pauliZ b) := by
  constructor
  · rintro x y ⟨i, hi, hne⟩
    simp only [pauliZ]
    rw [Matrix.diagonal_apply_ne]
    intro h; apply hne; rw [h]
  · intro x y δ hδ
    have hbδ : b ⬝ᵥ δ = 0 := by
      simp only [dotProduct]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ A
      · rw [hδ i hi, mul_zero]
      · rw [hb i hi, zero_mul]
    simp only [pauliZ, Matrix.diagonal_apply]
    have : (x + δ = y + δ) ↔ (x = y) := add_left_inj δ
    by_cases hc : x = y
    · rw [if_pos hc, if_pos (this.mpr hc), dotProduct_add, hbδ, add_zero]
    · rw [if_neg hc, if_neg (fun h => hc (this.mp h))]

def offA (A : Finset ι) : Submodule (ZMod 2) (BVec ι) where
  carrier := {v | ∀ i ∈ A, v i = 0}
  add_mem' := by
    intro u v hu hv i hi
    simp [hu i hi, hv i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by
    intro c v hv i hi
    simp [hv i hi]

lemma hXA_of {C : CSSCode ι} {A : Finset ι}
    (hA : ∀ a b, C.IsNontrivialLogical a b → ¬ (pauliSupp a b ⊆ A))
    (e : BVec ι) (he : e ∈ perp C.SZ) (heA : ∀ i, i ∉ A → e i = 0) : e ∈ C.SX := by
  by_contra hne
  apply hA e 0 ⟨he, (perp C.SX).zero_mem, fun h => hne h.1⟩
  intro i hi
  simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq,
    not_true_eq_false, or_false] at hi
  by_contra hiA
  exact hi (heA i hiA)

lemma hZA_of {C : CSSCode ι} {A : Finset ι}
    (hA : ∀ a b, C.IsNontrivialLogical a b → ¬ (pauliSupp a b ⊆ A))
    (y : BVec ι) (hy : y ∈ perp C.SZ) : ∃ g0 ∈ C.SX, ∀ i ∈ A, y i = g0 i := by
  have hyW : y ∈ C.SX ⊔ offA A := by
    by_contra hne
    obtain ⟨w, hw, hwy⟩ := exists_of_not_mem _ y hne
    have hwX : w ∈ perp C.SX := fun g hg => hw g (Submodule.mem_sup_left hg)
    have hwA : ∀ i, i ∉ A → w i = 0 := by
      intro i hi
      have h1 : (Pi.single i 1 : BVec ι) ∈ C.SX ⊔ offA A := Submodule.mem_sup_right (by
        intro j hj
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [this])
      have := hw _ h1
      simpa [dotProduct, Pi.single_apply] using this
    have hwZ : w ∉ C.SZ := by
      intro hwZ
      have : w ⬝ᵥ y = 0 := hy w hwZ
      rw [hwy] at this
      exact one_ne_zero this
    apply hA 0 w ⟨(perp C.SZ).zero_mem, hwX, fun h => hwZ h.2⟩
    intro i hi
    simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq,
      not_true_eq_false, false_or] at hi
    by_contra hiA
    exact hi (hwA i hiA)
  obtain ⟨g0, hg0, v, hv, hsum⟩ := Submodule.mem_sup.mp hyW
  refine ⟨g0, hg0, fun i hi => ?_⟩
  rw [← hsum]
  have hvi : v i = 0 := hv i hi
  simp [hvi]

lemma key_KL (C : CSSCode ι) (A : Finset ι)
    (hA : ∀ a b, C.IsNontrivialLogical a b → ¬ (pauliSupp a b ⊆ A))
    (O : Op ι) (hO : SuppOn A O) :
    ∃ c : ℂ, ∀ ψ ∈ codeSpace C, ∀ φ ∈ codeSpace C,
      star ψ ⬝ᵥ (O *ᵥ φ) = c * (star ψ ⬝ᵥ φ) := by
  classical
  set SXf : Finset (BVec ι) := univ.filter (fun g => g ∈ C.SX) with hSXf
  set R : BVec ι → ℂ := fun y => ∑ x, if x + y ∈ C.SX then O x y else 0 with hR
  have hN : (SXf.card : ℂ) ≠ 0 := by
    have : 0 < SXf.card := Finset.card_pos.mpr ⟨0, by simp [SXf, C.SX.zero_mem]⟩
    exact_mod_cast this.ne'
  refine ⟨(∑ g ∈ SXf, R g) / SXf.card, ?_⟩
  intro ψ hψ φ hφ
  have hRt : ∀ y δ, (∀ i ∈ A, δ i = 0) → R (y + δ) = R y := by
    intro y δ hδ
    simp only [hR]
    symm
    apply Fintype.sum_equiv (Equiv.addRight δ)
    intro x
    simp only [Equiv.coe_addRight]
    have e : x + δ + (y + δ) = x + y := by
      rw [show x + δ + (y + δ) = x + y + (δ + δ) by abel, bvec_add_self, add_zero]
    rw [hO.2 x y δ hδ]
    simp only [e]
  have hF4 : ∀ y ∈ perp C.SZ, ∑ g ∈ SXf, R (y + g) = ∑ g ∈ SXf, R g := by
    intro y hy
    obtain ⟨g0, hg0, hyg0⟩ := hZA_of hA y hy
    have h1 : ∀ g, R (y + g) = R (g0 + g) := by
      intro g
      have : y + g = (g0 + g) + (y + g0) := by
        rw [show g0 + g + (y + g0) = y + g + (g0 + g0) by abel, bvec_add_self, add_zero]
      rw [this]
      apply hRt
      intro i hi
      simp [hyg0 i hi, CharTwo.add_self_eq_zero]
    simp_rw [h1]
    apply Finset.sum_nbij' (fun g => g0 + g) (fun g => g0 + g)
    · intro g hg
      simp only [SXf, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact C.SX.add_mem hg0 hg
    · intro g hg
      simp only [SXf, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact C.SX.add_mem hg0 hg
    · intro g _; simp [← add_assoc, bvec_add_self]
    · intro g _; simp [← add_assoc, bvec_add_self]
    · intro g _; rfl
  have hF5 : star ψ ⬝ᵥ (O *ᵥ φ) = ∑ y, star (ψ y) * φ y * R y := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [hR, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxy : x + y ∈ C.SX
    · rw [if_pos hxy]
      have : ψ x = ψ y := by
        have := code_inv hψ hxy y
        rw [show y + (x + y) = x by
          rw [add_comm x y, ← add_assoc, bvec_add_self, zero_add]] at this
        exact this
      rw [this]; ring
    · rw [if_neg hxy, mul_zero]
      by_contra hne
      have hψx : ψ x ≠ 0 := by intro h; apply hne; simp [h]
      have hOxy : O x y ≠ 0 := by intro h; apply hne; simp [h]
      have hφy : φ y ≠ 0 := by intro h; apply hne; simp [h]
      have hx := code_supp hψ hψx
      have hy := code_supp hφ hφy
      apply hxy
      apply hXA_of hA
      · exact (perp C.SZ).add_mem hx hy
      · intro i hi
        by_contra hne'
        apply hOxy
        apply hO.1 x y ⟨i, hi, ?_⟩
        intro heq
        apply hne'
        simp [heq, CharTwo.add_self_eq_zero]
  rw [hF5]
  have hdot : star ψ ⬝ᵥ φ = ∑ y, star (ψ y) * φ y := by simp [dotProduct]
  rw [hdot]
  have hinv : ∀ g ∈ C.SX, ∀ y, star (ψ (y + g)) * φ (y + g) = star (ψ y) * φ y := by
    intro g hg y; rw [code_inv hψ hg, code_inv hφ hg]
  have hsupp : ∀ y, star (ψ y) * φ y ≠ 0 → y ∈ perp C.SZ := by
    intro y hy
    apply code_supp hφ
    intro h0; apply hy; simp [h0]
  have key : (SXf.card : ℂ) * ∑ y, star (ψ y) * φ y * R y =
      (∑ g ∈ SXf, R g) * ∑ y, star (ψ y) * φ y := by
    have e1 : ∀ g ∈ SXf, ∑ y, star (ψ y) * φ y * R y = ∑ y, star (ψ y) * φ y * R (y + g) := by
      intro g hg
      simp only [SXf, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      symm
      apply Fintype.sum_equiv (Equiv.addRight g)
      intro y
      simp only [Equiv.coe_addRight]
      rw [hinv g hg y]
    calc (SXf.card : ℂ) * ∑ y, star (ψ y) * φ y * R y
          = ∑ g ∈ SXf, ∑ y, star (ψ y) * φ y * R y := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ g ∈ SXf, ∑ y, star (ψ y) * φ y * R (y + g) := Finset.sum_congr rfl e1
      _ = ∑ y, star (ψ y) * φ y * ∑ g ∈ SXf, R (y + g) := by
          rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ = ∑ y, star (ψ y) * φ y * ∑ g ∈ SXf, R g := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy0 : star (ψ y) * φ y = 0
          · rw [hy0, zero_mul, zero_mul]
          · rw [hF4 y (hsupp y hy0)]
      _ = (∑ g ∈ SXf, R g) * ∑ y, star (ψ y) * φ y := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
  rw [div_mul_eq_mul_div, eq_div_iff hN]
  linear_combination key


lemma forward (C : CSSCode ι) (hC : C.IsValid) {β : Type*} [DecidableEq β] (B : ι → β) (s : ℕ)
    (hKL : KLCorrectable C (errorsOnParts B s)) :
    ((2 * s + 1 : ℕ) : ℕ∞) ≤ C.partDist B := by
  by_contra hlt
  push_neg at hlt
  unfold CSSCode.partDist at hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨⟨a, b⟩, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨hab, hlt⟩ := hlt
  have hab' : C.IsNontrivialLogical a b := hab
  have hcard : CSSCode.partsMet B (pauliSupp a b) ≤ 2 * s := by
    have h2 : (CSSCode.partsMet B (pauliSupp a b) : ℕ∞) < ((2 * s + 1 : ℕ) : ℕ∞) := hlt
    have h3 := ENat.natCast_lt_natCast.mp h2
    omega
  obtain ⟨T1, hT1sub, hT1card⟩ := Finset.exists_subset_card_eq
    (show min s ((pauliSupp a b).image B).card ≤ ((pauliSupp a b).image B).card from
      min_le_right _ _)
  set T := (pauliSupp a b).image B with hT
  set T2 := T \ T1 with hT2
  have hT1c : T1.card ≤ s := by rw [hT1card]; exact min_le_left _ _
  have hTc : T.card ≤ 2 * s := hcard
  have hT2c : T2.card ≤ s := by
    rw [hT2, Finset.card_sdiff_of_subset hT1sub]
    omega
  let a1 : BVec ι := fun i => if B i ∈ T1 then a i else 0
  let a2 : BVec ι := fun i => if B i ∈ T1 then 0 else a i
  let b1 : BVec ι := fun i => if B i ∈ T1 then b i else 0
  let b2 : BVec ι := fun i => if B i ∈ T1 then 0 else b i
  have ha : a1 + a2 = a := by
    funext i; simp only [a1, a2, Pi.add_apply]; split_ifs <;> simp
  have hb : b1 + b2 = b := by
    funext i; simp only [b1, b2, Pi.add_apply]; split_ifs <;> simp
  have hb1a2 : b1 ⬝ᵥ a2 = 0 := by
    simp only [dotProduct, b1, a2]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs <;> simp
  have hmem : ∀ i, (a i ≠ 0 ∨ b i ≠ 0) → B i ∈ T := by
    intro i hi
    rw [hT, Finset.mem_image]
    exact ⟨i, by simp [pauliSupp, hi], rfl⟩
  have ha1 : ∀ i, i ∉ (univ.filter fun i => B i ∈ T1) → a1 i = 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [a1, hi]
  have hb1 : ∀ i, i ∉ (univ.filter fun i => B i ∈ T1) → b1 i = 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [b1, hi]
  have ha2 : ∀ i, i ∉ (univ.filter fun i => B i ∈ T2) → a2 i = 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT2, Finset.mem_sdiff, not_and,
      not_not] at hi
    simp only [a2]
    split_ifs with h1
    · rfl
    · by_contra h
      exact h1 (hi (hmem i (Or.inl h)))
  have hb2 : ∀ i, i ∉ (univ.filter fun i => B i ∈ T2) → b2 i = 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT2, Finset.mem_sdiff, not_and,
      not_not] at hi
    simp only [b2]
    split_ifs with h1
    · rfl
    · by_contra h
      exact h1 (hi (hmem i (Or.inr h)))
  have hE : (pauliX a1 * pauliZ b1)ᴴ ∈ errorsOnParts B s :=
    ⟨T1, hT1c, supportedOn_of_suppOn
      (((suppOn_pauliX ha1).mul' (suppOn_pauliZ hb1)).conjTranspose')⟩
  have hF : pauliX a2 * pauliZ b2 ∈ errorsOnParts B s :=
    ⟨T2, hT2c, supportedOn_of_suppOn ((suppOn_pauliX ha2).mul' (suppOn_pauliZ hb2))⟩
  obtain ⟨c, hc⟩ := hKL _ hE _ hF
  rw [Matrix.conjTranspose_conjTranspose, pauliXZ_mul _ _ _ _ hb1a2, ha, hb] at hc
  exact not_KL_of_logical C hC a b hab' c hc

lemma backward (C : CSSCode ι) {β : Type*} [DecidableEq β] (B : ι → β) (s : ℕ)
    (h : ((2 * s + 1 : ℕ) : ℕ∞) ≤ C.partDist B) : KLCorrectable C (errorsOnParts B s) := by
  intro E hE F hF
  obtain ⟨T1, hT1, hE⟩ := hE
  obtain ⟨T2, hT2, hF⟩ := hF
  set A : Finset ι := univ.filter fun i => B i ∈ T1 ∪ T2 with hA
  have hEA : SuppOn A E := (suppOn_of_supportedOn hE).mono (by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_union] at hi ⊢
    exact Or.inl hi)
  have hFA : SuppOn A F := (suppOn_of_supportedOn hF).mono (by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_union] at hi ⊢
    exact Or.inr hi)
  apply key_KL C A _ _ (hEA.conjTranspose'.mul' hFA)
  intro a b hab hsub
  have h1 : CSSCode.partsMet B (pauliSupp a b) ≤ 2 * s := by
    unfold CSSCode.partsMet
    calc ((pauliSupp a b).image B).card ≤ (T1 ∪ T2).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have := hsub hi
          simpa [A] using this
      _ ≤ T1.card + T2.card := Finset.card_union_le _ _
      _ ≤ 2 * s := by omega
  have h2 : C.partDist B ≤ CSSCode.partsMet B (pauliSupp a b) := by
    unfold CSSCode.partDist
    exact iInf₂_le (a, b) hab
  have h3 := h.trans h2
  have h4 := ENat.natCast_le_natCast.mp h3
  omega

lemma partDist_ge_one (C : CSSCode ι) {β : Type*} [DecidableEq β] (B : ι → β) :
    ((1 : ℕ) : ℕ∞) ≤ C.partDist B := by
  unfold CSSCode.partDist
  apply le_iInf₂
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb, hnt⟩ := hab
  have hne : (pauliSupp a b).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hnt
    have ha0 : a = 0 := by
      funext i; by_contra h
      have h' : a i ≠ 0 := h
      have : i ∈ pauliSupp a b := by simp [pauliSupp, h']
      rw [hne] at this; simp at this
    have hb0 : b = 0 := by
      funext i; by_contra h
      have h' : b i ≠ 0 := h
      have : i ∈ pauliSupp a b := by simp [pauliSupp, h']
      rw [hne] at this; simp at this
    rw [ha0, hb0]; exact ⟨C.SX.zero_mem, C.SZ.zero_mem⟩
  have : 1 ≤ ((pauliSupp a b).image B).card := Finset.card_pos.mpr (hne.image B)
  exact_mod_cast this

end P2M_937e8bf4

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) (hC : C.IsValid)
    {β : Type*} [DecidableEq β] (B : ι → β) :
    (∀ s : ℕ, KLCorrectable C (errorsOnParts B s) ↔ ((2 * s + 1 : ℕ) : ℕ∞) ≤ C.partDist B) ∧
    (∀ d : ℕ, C.partDist B = d →
      IsGreatest {s : ℕ | KLCorrectable C (errorsOnParts B s)} ((d - 1) / 2)) := by
  have main : ∀ s : ℕ,
      KLCorrectable C (errorsOnParts B s) ↔ ((2 * s + 1 : ℕ) : ℕ∞) ≤ C.partDist B :=
    fun s => ⟨P2M_937e8bf4.forward C hC B s, P2M_937e8bf4.backward C B s⟩
  refine ⟨main, ?_⟩
  intro d hd
  have hd1 : 1 ≤ d := by
    have := P2M_937e8bf4.partDist_ge_one C B
    rw [hd] at this
    exact_mod_cast this
  constructor
  · show KLCorrectable C (errorsOnParts B ((d - 1) / 2))
    rw [main, hd]
    exact_mod_cast (by omega : 2 * ((d - 1) / 2) + 1 ≤ d)
  · intro s hs
    have hs' := (main s).mp hs
    rw [hd] at hs'
    have := ENat.natCast_le_natCast.mp hs'
    omega

