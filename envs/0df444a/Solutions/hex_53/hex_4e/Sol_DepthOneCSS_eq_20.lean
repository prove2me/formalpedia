-- Prove2me | solution 1 for DepthOneCSS.eq_20
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:06:57.19724+00:00
-- url     : https://prove2.me/submissions/b91e8a46-3f41-46d5-869d-2f4b7523bf9f

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace P2M_534e7a33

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


section Coupled

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma joinVec_dot (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma matE_mulVec_join (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (a : BVec σ)
    (u : BVec κ) :
    matE M N *ᵥ joinVec a u = joinVec (a + M *ᵥ (N *ᵥ a + u)) (N *ᵥ a + u) := by
  unfold matE joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel
  · rw [Matrix.one_mulVec]

lemma matEinvT_mulVec_join (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (z : BVec σ)
    (y : BVec κ) :
    matEinvT M N *ᵥ joinVec z y = joinVec (z + Nᵀ *ᵥ y) (Mᵀ *ᵥ (z + Nᵀ *ᵥ y) + y) := by
  unfold matEinvT joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.one_mulVec]
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel

lemma joinVec_parts (x : BVec (σ ⊕ κ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma mem_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ prodSub A B ↔ a ∈ A ∧ u ∈ B := by
  rw [mem_prodSub]; rfl

lemma mem_coupledSX (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SX ↔ ∃ g ∈ S.SX, ∃ b ∈ K.SX, v = matE M N *ᵥ joinVec g b := by
  simp only [coupledCode, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_prodSub] at hx
    exact ⟨_, hx.1, _, hx.2, by rw [joinVec_parts]⟩
  · rintro ⟨g, hg, b, hb, rfl⟩
    exact ⟨joinVec g b, (mem_prodSub_join _ _ _ _).mpr ⟨hg, hb⟩, rfl⟩

lemma mem_coupledSZ (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SZ ↔ ∃ z ∈ S.SZ, ∃ y ∈ K.SZ, v = matEinvT M N *ᵥ joinVec z y := by
  simp only [coupledCode, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_prodSub] at hx
    exact ⟨_, hx.1, _, hx.2, by rw [joinVec_parts]⟩
  · rintro ⟨g, hg, b, hb, rfl⟩
    exact ⟨joinVec g b, (mem_prodSub_join _ _ _ _).mpr ⟨hg, hb⟩, rfl⟩

lemma memQX0 (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M 0).SX ↔ ∃ g ∈ S.SX, ∃ b ∈ K.SX, v = joinVec (g + M *ᵥ b) b := by
  rw [mem_coupledSX]
  simp only [matE_mulVec_join, Matrix.zero_mulVec, zero_add]

lemma memQZ0 (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M 0).SZ ↔ ∃ z ∈ S.SZ, ∃ y ∈ K.SZ, v = joinVec z (Mᵀ *ᵥ z + y) := by
  rw [mem_coupledSZ]
  simp only [matEinvT_mulVec_join, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero]

lemma partitionF_inl (M : Matrix σ κ (ZMod 2)) (i : σ) : partitionF M (Sum.inl i) = Sum.inl i :=
  rfl

lemma partitionF_inr (M : Matrix σ κ (ZMod 2)) (hdisj : SetsDisjoint M) (i : σ) (q : κ)
    (h : M i q = 1) : partitionF M (Sum.inr q) = Sum.inl i := by
  have hex : ∃ i, M i q = 1 := ⟨i, h⟩
  simp only [partitionF]
  rw [dif_pos hex]
  congr 1
  exact hdisj q _ _ hex.choose_spec h

lemma transpose_dot (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (u : BVec κ) :
    (Mᵀ *ᵥ z) ⬝ᵥ u = z ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma coupled0_valid (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) : (coupledCode S K M 0).IsValid := by
  intro v hv
  rw [mem_perp]
  intro w hw
  obtain ⟨g, hg, b, hb, rfl⟩ := (memQX0 S K M v).mp hv
  obtain ⟨z, hz, y, hy, rfl⟩ := (memQZ0 S K M w).mp hw
  rw [joinVec_dot]
  have h1 : z ⬝ᵥ g = 0 := hS hg z hz
  have h2 : y ⬝ᵥ b = 0 := hK hb y hy
  rw [dotProduct_add, add_dotProduct, h1, h2, ← transpose_dot, zero_add, add_zero,
    CharTwo.add_self_eq_zero]

lemma mulVec_ne_zero_exists (M : Matrix σ κ (ZMod 2)) (u : BVec κ) (i : σ)
    (h : (M *ᵥ u) i ≠ 0) : ∃ q, M i q = 1 ∧ u q ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply h
  simp only [mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro q _
  rcases zmod2_cases (M i q) with h' | h'
  · rw [h', zero_mul]
  · rw [hcon q h', mul_zero]

lemma lower (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (hdisj : SetsDisjoint M) (a b : BVec (σ ⊕ κ))
    (hab : (coupledCode S K M 0).IsNontrivialLogical a b) :
    S.dist ≤ (CSSCode.partsMet (partitionF M) (pauliSupp a b) : ℕ∞) := by
  obtain ⟨ha, hb, hnt⟩ := hab
  by_cases haX : a ∈ (coupledCode S K M 0).SX
  · have hbZ : b ∉ (coupledCode S K M 0).SZ := fun h => hnt ⟨haX, h⟩
    set z : BVec σ := fun i => b (Sum.inl i) with hzdef
    set bk : BVec κ := fun q => b (Sum.inr q) with hbkdef
    have hbj : b = joinVec z bk := (joinVec_parts b).symm
    have hz1 : z ∈ perp S.SX := by
      intro g hg
      have hmem : joinVec g 0 ∈ (coupledCode S K M 0).SX :=
        (memQX0 S K M _).mpr ⟨g, hg, 0, K.SX.zero_mem, by simp⟩
      have h1 : joinVec g 0 ⬝ᵥ b = 0 := hb _ hmem
      rw [hbj, joinVec_dot] at h1
      simpa using h1
    have hz2 : z ∉ S.SZ := by
      intro hzZ
      apply hbZ
      have hy : bk + Mᵀ *ᵥ z ∈ K.SZ := by
        rw [← perp_perp K.SZ, ← hK0, mem_perp]
        intro k hk
        have hmem : joinVec (M *ᵥ k) k ∈ (coupledCode S K M 0).SX :=
          (memQX0 S K M _).mpr ⟨0, S.SX.zero_mem, k, hk, by simp⟩
        have h1 : joinVec (M *ᵥ k) k ⬝ᵥ b = 0 := hb _ hmem
        rw [hbj, joinVec_dot] at h1
        rw [dotProduct_add]
        rw [dotProduct_comm (M *ᵥ k) z, ← transpose_dot, dotProduct_comm] at h1
        rw [add_comm]; exact h1
      rw [memQZ0]
      refine ⟨z, hzZ, bk + Mᵀ *ᵥ z, hy, ?_⟩
      rw [hbj]
      congr 1
      rw [add_comm bk, ← add_assoc, bvec_add_self, zero_add]
    have hzL : z ∈ S.LZ := ⟨hz1, hz2⟩
    have h1 : S.dZ ≤ wt z := iInf₂_le z hzL
    have h2 : wt z ≤ CSSCode.partsMet (partitionF M) (pauliSupp a b) := by
      unfold wt CSSCode.partsMet
      rw [← Finset.card_image_of_injective _ (Sum.inl_injective : Function.Injective (Sum.inl : σ → σ ⊕ κ))]
      apply Finset.card_le_card
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_image]
      refine ⟨Sum.inl i, ?_, rfl⟩
      have hzi : z i ≠ 0 := by simpa [supp] using hi
      simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr hzi
    calc S.dist ≤ S.dZ := min_le_right _ _
      _ ≤ wt z := h1
      _ ≤ _ := by exact_mod_cast h2
  · set as : BVec σ := fun i => a (Sum.inl i) with hasdef
    set ak : BVec κ := fun q => a (Sum.inr q) with hakdef
    have haj : a = joinVec as ak := (joinVec_parts a).symm
    set p : BVec σ := as + M *ᵥ ak with hpdef
    have hp1 : p ∈ perp S.SZ := by
      intro z hz
      have hmem : joinVec z (Mᵀ *ᵥ z) ∈ (coupledCode S K M 0).SZ :=
        (memQZ0 S K M _).mpr ⟨z, hz, 0, K.SZ.zero_mem, by simp⟩
      have h1 : joinVec z (Mᵀ *ᵥ z) ⬝ᵥ a = 0 := ha _ hmem
      rw [haj, joinVec_dot, transpose_dot] at h1
      show z ⬝ᵥ (as + M *ᵥ ak) = 0
      rw [dotProduct_add]; exact h1
    have hak : ak ∈ K.SX := by
      rw [hK0, mem_perp]
      intro y hy
      have hmem : joinVec 0 y ∈ (coupledCode S K M 0).SZ :=
        (memQZ0 S K M _).mpr ⟨0, S.SZ.zero_mem, y, hy, by simp⟩
      have h1 : joinVec 0 y ⬝ᵥ a = 0 := ha _ hmem
      rw [haj, joinVec_dot] at h1
      simpa using h1
    have hp2 : p ∉ S.SX := by
      intro hpX
      apply haX
      rw [memQX0]
      refine ⟨p, hpX, ak, hak, ?_⟩
      rw [haj]
      congr 1
      rw [hpdef, bvec_add_add_cancel]
    have hpL : p ∈ S.LX := ⟨hp1, hp2⟩
    have h1 : S.dX ≤ wt p := iInf₂_le p hpL
    have h2 : wt p ≤ CSSCode.partsMet (partitionF M) (pauliSupp a b) := by
      unfold wt CSSCode.partsMet
      rw [← Finset.card_image_of_injective _ (Sum.inl_injective : Function.Injective (Sum.inl : σ → σ ⊕ κ))]
      apply Finset.card_le_card
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_image]
      have hpi : p i ≠ 0 := by simpa [supp] using hi
      by_cases hai : a (Sum.inl i) = 0
      · have hMak : (M *ᵥ ak) i ≠ 0 := by
          intro h0; apply hpi
          show as i + (M *ᵥ ak) i = 0
          rw [h0, add_zero]; exact hai
        obtain ⟨q, hMiq, hakq⟩ := mulVec_ne_zero_exists M ak i hMak
        refine ⟨Sum.inr q, ?_, partitionF_inr M hdisj i q hMiq⟩
        simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl hakq
      · refine ⟨Sum.inl i, ?_, rfl⟩
        simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl hai
    calc S.dist ≤ S.dX := min_le_left _ _
      _ ≤ wt p := h1
      _ ≤ _ := by exact_mod_cast h2

lemma upperX (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (v : BVec σ)
    (hv : v ∈ S.LX) : (coupledCode S K M 0).partDist (partitionF M) ≤ wt v := by
  have hnt : (coupledCode S K M 0).IsNontrivialLogical (joinVec v 0) 0 := by
    refine ⟨?_, (perp _).zero_mem, ?_⟩
    · rw [mem_perp]
      intro w hw
      obtain ⟨z, hz, y, hy, rfl⟩ := (memQZ0 S K M w).mp hw
      rw [joinVec_dot]
      have : z ⬝ᵥ v = 0 := hv.1 z hz
      simp [this]
    · rintro ⟨hX, -⟩
      obtain ⟨g, hg, b, hb, heq⟩ := (memQX0 S K M _).mp hX
      have hb0 : b = 0 := by
        funext q
        have := congrFun heq (Sum.inr q)
        simpa [joinVec] using this.symm
      have hvg : v = g := by
        funext i
        have := congrFun heq (Sum.inl i)
        simpa [joinVec, hb0] using this
      exact hv.2 (hvg ▸ hg)
  calc (coupledCode S K M 0).partDist (partitionF M)
        ≤ (CSSCode.partsMet (partitionF M) (pauliSupp (joinVec v 0) 0) : ℕ∞) :=
          iInf₂_le (joinVec v 0, (0 : BVec (σ ⊕ κ))) hnt
    _ ≤ wt v := by
      have : CSSCode.partsMet (partitionF M) (pauliSupp (joinVec v 0) (0 : BVec (σ ⊕ κ)))
          ≤ wt v := by
        unfold CSSCode.partsMet wt
        calc ((pauliSupp (joinVec v 0) (0 : BVec (σ ⊕ κ))).image (partitionF M)).card
              ≤ ((supp v).image (Sum.inl : σ → σ ⊕ κ)).card := by
              apply Finset.card_le_card
              intro j hj
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
              cases x with
              | inl i =>
                have hvi : v i ≠ 0 := by simpa [pauliSupp, joinVec] using hx
                rw [partitionF_inl, Finset.mem_image]
                exact ⟨i, by simpa [supp] using hvi, rfl⟩
              | inr q => simp [pauliSupp, joinVec] at hx
          _ ≤ (supp v).card := Finset.card_image_le
      exact_mod_cast this

lemma upperZ (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (hdisj : SetsDisjoint M) (z : BVec σ) (hz : z ∈ S.LZ) :
    (coupledCode S K M 0).partDist (partitionF M) ≤ wt z := by
  have hnt : (coupledCode S K M 0).IsNontrivialLogical 0 (joinVec z (Mᵀ *ᵥ z)) := by
    refine ⟨(perp _).zero_mem, ?_, ?_⟩
    · rw [mem_perp]
      intro w hw
      obtain ⟨g, hg, b, hb, rfl⟩ := (memQX0 S K M w).mp hw
      rw [joinVec_dot]
      have h1 : g ⬝ᵥ z = 0 := hz.1 g hg
      have h2 : (M *ᵥ b) ⬝ᵥ z = b ⬝ᵥ (Mᵀ *ᵥ z) := by
        rw [dotProduct_comm, ← transpose_dot, dotProduct_comm]
      rw [add_dotProduct, h1, h2, zero_add]
      exact CharTwo.add_self_eq_zero _
    · rintro ⟨-, hZ⟩
      obtain ⟨z', hz', y, hy, heq⟩ := (memQZ0 S K M _).mp hZ
      have hzz : z = z' := by
        funext i
        have := congrFun heq (Sum.inl i)
        simpa [joinVec] using this
      exact hz.2 (hzz ▸ hz')
  calc (coupledCode S K M 0).partDist (partitionF M)
        ≤ (CSSCode.partsMet (partitionF M) (pauliSupp 0 (joinVec z (Mᵀ *ᵥ z))) : ℕ∞) :=
          iInf₂_le ((0 : BVec (σ ⊕ κ)), joinVec z (Mᵀ *ᵥ z)) hnt
    _ ≤ wt z := by
      have : CSSCode.partsMet (partitionF M) (pauliSupp (0 : BVec (σ ⊕ κ)) (joinVec z (Mᵀ *ᵥ z)))
          ≤ wt z := by
        unfold CSSCode.partsMet wt
        calc ((pauliSupp (0 : BVec (σ ⊕ κ)) (joinVec z (Mᵀ *ᵥ z))).image (partitionF M)).card
              ≤ ((supp z).image (Sum.inl : σ → σ ⊕ κ)).card := by
              apply Finset.card_le_card
              intro j hj
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
              cases x with
              | inl i =>
                have hzi : z i ≠ 0 := by simpa [pauliSupp, joinVec] using hx
                rw [partitionF_inl, Finset.mem_image]
                exact ⟨i, by simpa [supp] using hzi, rfl⟩
              | inr q =>
                have hq : (Mᵀ *ᵥ z) q ≠ 0 := by simpa [pauliSupp, joinVec] using hx
                obtain ⟨i, hMiq, hzi⟩ := mulVec_ne_zero_exists Mᵀ z q hq
                rw [Matrix.transpose_apply] at hMiq
                rw [partitionF_inr M hdisj i q hMiq, Finset.mem_image]
                exact ⟨i, by simpa [supp] using hzi, rfl⟩
          _ ≤ (supp z).card := Finset.card_image_le
      exact_mod_cast this

end Coupled

end P2M_534e7a33

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (hdisj : SetsDisjoint M) :
    (coupledCode S K M 0).partDist (partitionF M) = S.dist ∧
    (S.dZ = 3 → ¬ KLCorrectable (coupledCode S K M 0) (errorsOnParts (partitionF M) 2)) := by
  have hpd : (coupledCode S K M 0).partDist (partitionF M) = S.dist := by
    apply le_antisymm
    · apply le_min
      · unfold CSSCode.dX
        apply le_iInf₂
        intro v hv
        exact P2M_534e7a33.upperX S K M v hv
      · unfold CSSCode.dZ
        apply le_iInf₂
        intro z hz
        exact P2M_534e7a33.upperZ S K M hdisj z hz
    · unfold CSSCode.partDist
      apply le_iInf₂
      rintro ⟨a, b⟩ hab
      exact P2M_534e7a33.lower S K hK0 M hdisj a b hab
  refine ⟨hpd, ?_⟩
  intro hdZ hKL
  have hQ : (coupledCode S K M 0).IsValid :=
    P2M_534e7a33.coupled0_valid S K hS hK0.le M
  have h1 := P2M_534e7a33.forward _ hQ (partitionF M) 2 hKL
  rw [hpd] at h1
  have h2 : S.dist ≤ 3 := by
    unfold CSSCode.dist
    rw [hdZ]
    exact min_le_right _ _
  have h3 := h1.trans h2
  norm_num at h3
