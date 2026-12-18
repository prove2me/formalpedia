-- Prove2me | solution 1 for AutLimits.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:55:15.150126+00:00
-- url     : https://prove2.me/submissions/822338f1-0737-4252-8b34-9f6ac099648c

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes
import Definitions.hex_ed.hex_26.Def_AutLimits_Polynomials
import Theorems.hex_a5.hex_d6.Thm_AutLimits_lemma_17

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Pointwise Polynomial

namespace AL18

open AutLimits

/-! ### Reversal of polynomials over `𝔽₂` -/

lemma rev_rev (f : (ZMod 2)[X]) (hf : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have h0 : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hf)
  ext n
  rw [coeff_reverse, coeff_reverse, reverse_natDegree, h0, Nat.sub_zero, revAt_invol]

lemma rev_pow (f : (ZMod 2)[X]) (n : ℕ) : (f ^ n).reverse = f.reverse ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, reverse_C]
  | succ m ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

lemma dvd_rev (a b : (ZMod 2)[X]) (h : a ∣ b) : a.reverse ∣ b.reverse := by
  obtain ⟨c, rfl⟩ := h
  rw [reverse_mul_of_domain]
  exact dvd_mul_right _ _

lemma nu_rev (f g : (ZMod 2)[X]) (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0) :
    multiplicity f g.reverse = multiplicity f.reverse g := by
  have : emultiplicity f g.reverse = emultiplicity f.reverse g := by
    rw [emultiplicity_eq_emultiplicity_iff]
    intro n
    constructor
    · intro h
      have := dvd_rev _ _ h
      rwa [rev_pow, rev_rev g hg] at this
    · intro h
      have := dvd_rev _ _ h
      rwa [rev_pow, rev_rev f hf] at this
  unfold multiplicity
  rw [this]

/-! ### `χ_{A⁻¹} = χ_A^*` over `𝔽₂` -/

lemma det_eq_one {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (hA : IsUnit A.det) :
    A.det = 1 := by
  have : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
  exact this _ hA

lemma charpoly_inv {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (hA : IsUnit A.det) :
    A⁻¹.charpoly = A.charpoly.reverse := by
  rw [reverse_charpoly]
  unfold charpolyRev Matrix.charpoly Matrix.charmatrix
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hsc : Matrix.scalar (Fin k) (X : (ZMod 2)[X]) = (X : (ZMod 2)[X]) • (1 : Matrix _ _ _) := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hfact : (1 : Matrix (Fin k) (Fin k) (ZMod 2)[X]) - (X : (ZMod 2)[X]) • A.map C =
      A.map C * -(Matrix.scalar (Fin k) (X : (ZMod 2)[X]) -
        (C : (ZMod 2) →+* (ZMod 2)[X]).mapMatrix A⁻¹) := by
    rw [RingHom.mapMatrix_apply, hsc, neg_sub, Matrix.mul_sub, ← Matrix.map_mul, hAA,
      Matrix.map_one _ (map_zero C) (map_one C), Matrix.mul_smul, Matrix.mul_one]
  rw [hfact, Matrix.det_mul, Matrix.det_neg]
  have hdetC : (A.map C).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_one A hA, map_one]
  rw [hdetC, one_mul, Fintype.card_fin]
  have hneg : (-1 : (ZMod 2)[X]) = 1 := CharTwo.neg_eq 1
  rw [hneg, one_pow, one_mul]

/-! ### The standard symplectic form -/

section Symp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma omega_apply (a b : ι ⊕ ι) : omegaMat ι a b = if a = Sum.swap b then 1 else 0 := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp [omegaMat, Matrix.one_apply, eq_comm]

lemma symp_eq (v w : BVec ι) : symp v w = ∑ a, v a * w (Sum.swap a) := by
  unfold symp sympForm
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, mul_one]
  · intro b _ hb
    rw [omega_apply, if_neg (fun h => hb (by rw [h, Sum.swap_swap])), mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_comm (v w : BVec ι) : symp v w = symp w v := by
  rw [symp_eq, symp_eq, ← (Equiv.sumComm ι ι).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Equiv.sumComm_apply, Sum.swap_swap]
  ring

lemma symp_add_left (u v w : BVec ι) : symp (u + v) w = symp u w + symp v w := by
  unfold symp; rw [LinearMap.map_add₂]

lemma symp_add_right (u v w : BVec ι) : symp u (v + w) = symp u v + symp u w := by
  unfold symp; rw [map_add]

lemma symp_sub_left (u v w : BVec ι) : symp (u - v) w = symp u w - symp v w := by
  unfold symp; rw [LinearMap.map_sub₂]

lemma symp_smul_left (c : ZMod 2) (u w : BVec ι) : symp (c • u) w = c * symp u w := by
  unfold symp; rw [LinearMap.map_smul₂, smul_eq_mul]

lemma symp_smul_right (c : ZMod 2) (u w : BVec ι) : symp u (c • w) = c * symp u w := by
  unfold symp; rw [map_smul, smul_eq_mul]

lemma symp_sum_left {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp (∑ a ∈ s, f a) w = ∑ a ∈ s, symp (f a) w := by
  unfold symp; rw [LinearMap.map_sum₂]

lemma symp_sum_right {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp w (∑ a ∈ s, f a) = ∑ a ∈ s, symp w (f a) := by
  unfold symp; rw [map_sum]

lemma mem_sympPerp (U : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ sympPerp U ↔ ∀ u ∈ U, symp u v = 0 := by
  unfold sympPerp
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

lemma symp_single (v : BVec ι) (a : ι ⊕ ι) : symp v (Pi.single (Sum.swap a) 1) = v a := by
  rw [symp_eq, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [Pi.single_apply, if_neg, mul_zero]
    intro h; apply hb
    have := congrArg Sum.swap h
    simpa using this
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_nondeg : (sympForm ι).Nondegenerate := by
  constructor
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    unfold symp at h2
    rw [h2] at this
    simpa using this
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    rw [symp_comm] at h2
    unfold symp at h2
    rw [h2] at this
    simpa using this

lemma symp_refl : (sympForm ι).IsRefl := by
  intro x y h
  have : symp x y = 0 := h
  rw [symp_comm] at this
  exact this

lemma omega_mul_left (A : BMat ι) (a b : ι ⊕ ι) : (omegaMat ι * A) a b = A (Sum.swap a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, one_mul]
  · intro x _ hx
    rw [omega_apply, if_neg (fun h => hx (by rw [h, Sum.swap_swap])), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_right (A : BMat ι) (a b : ι ⊕ ι) : (A * omegaMat ι) a b = A a (Sum.swap b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap b)]
  · rw [omega_apply, if_pos rfl, mul_one]
  · intro x _ hx
    rw [omega_apply, if_neg hx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_self : omegaMat ι * omegaMat ι = 1 := by
  ext a b
  rw [omega_mul_left, omega_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h; have := congrArg Sum.swap h; simpa using this
  · intro h; rw [h]

end Symp

/-! ### Symplectic matrices -/

section SpFacts

variable {k : ℕ}

lemma J_eq : Matrix.J (Fin k) (ZMod 2) = omegaMat (Fin k) := by
  unfold Matrix.J omegaMat
  have : (-1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> decide
  rw [this]

lemma sp_transpose (h : Sp (Fin k)) :
    (toBMat h)ᵀ * omegaMat (Fin k) * toBMat h = omegaMat (Fin k) := by
  have := SymplecticGroup.mem_iff'.mp h.2
  rwa [J_eq] at this

end SpFacts


/-! ### Invariant Lagrangians and the characteristic polynomial -/

section Lag

variable {k : ℕ}

lemma symp_preserved (h : Sp (Fin k)) (u v : BVec (Fin k)) :
    symp (toBMat h *ᵥ u) (toBMat h *ᵥ v) = symp u v := by
  unfold symp sympForm
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
  calc (toBMat h *ᵥ u) ⬝ᵥ omegaMat (Fin k) *ᵥ (toBMat h *ᵥ v)
      = u ⬝ᵥ ((toBMat h)ᵀ *ᵥ (omegaMat (Fin k) *ᵥ (toBMat h *ᵥ v))) := by
        conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = u ⬝ᵥ (((toBMat h)ᵀ * omegaMat (Fin k) * toBMat h) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ omegaMat (Fin k) *ᵥ v := by rw [sp_transpose]

lemma lag_perp (Λ : Submodule (ZMod 2) (BVec (Fin k))) (hL : IsLagrangian Λ)
    (hdim : Module.finrank (ZMod 2) Λ = k) : sympPerp Λ = Λ := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    rw [mem_sympPerp]
    intro u hu
    exact hL.1 u hu v hv
  · unfold sympPerp
    rw [LinearMap.BilinForm.finrank_orthogonal symp_nondeg, hdim,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega

open Module in
lemma charpoly_split (h : Sp (Fin k)) (Λ : Submodule (ZMod 2) (BVec (Fin k)))
    (hL : IsLagrangian Λ) (hdim : Module.finrank (ZMod 2) Λ = k)
    (hinv : h • (Λ : Set (BVec (Fin k))) = Λ) :
    ∃ g : (ZMod 2)[X], g.coeff 0 ≠ 0 ∧ (toBMat h).charpoly = g * g.reverse := by
  classical
  have hSΛ : ∀ v ∈ Λ, toBMat h *ᵥ v ∈ Λ := by
    intro v hv
    have : h • v ∈ h • (Λ : Set (BVec (Fin k))) := Set.smul_mem_smul_set hv
    rw [hinv] at this
    exact this
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Λ
  have hdimW : Module.finrank (ZMod 2) W = k := by
    have := Submodule.finrank_add_eq_of_isCompl hW
    rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
    omega
  let bΛ : Basis (Fin k) (ZMod 2) Λ := Module.finBasisOfFinrankEq (ZMod 2) Λ hdim
  let bW : Basis (Fin k) (ZMod 2) W := Module.finBasisOfFinrankEq (ZMod 2) W hdimW
  let e := Submodule.prodEquivOfIsCompl Λ W hW
  let b : Basis (Fin k ⊕ Fin k) (ZMod 2) (BVec (Fin k)) := (bΛ.prod bW).map e
  have hb_inl : ∀ i, b (Sum.inl i) = (bΛ i : BVec (Fin k)) := by
    intro i
    simp [b, e, Basis.map_apply, Basis.prod_apply]
  have hb_inr : ∀ i, b (Sum.inr i) = (bW i : BVec (Fin k)) := by
    intro i
    simp [b, e, Basis.map_apply, Basis.prod_apply]
  have hrepΛ : ∀ (x : BVec (Fin k)) (hx : x ∈ Λ) (i : Fin k), b.repr x (Sum.inr i) = 0 := by
    intro x hx i
    have : e.symm x = (⟨x, hx⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left Λ W hW ⟨x, hx⟩
    simp only [b, Basis.map_repr, LinearEquiv.trans_apply, this, Basis.prod_repr_inr, map_zero,
      Finsupp.coe_zero, Pi.zero_apply]
  set Mb := LinearMap.toMatrix b b (Matrix.toLin' (toBMat h)) with hMbdef
  have hMb : ∀ r c, Mb r c = b.repr (toBMat h *ᵥ b c) r := by
    intro r c
    rw [hMbdef, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
  have hchar : (toBMat h).charpoly = Mb.charpoly := by
    rw [hMbdef, LinearMap.charpoly_toMatrix, Matrix.charpoly_toLin']
  have h21 : Mb.toBlocks₂₁ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply]
    rw [hMb, hb_inl]
    exact hrepΛ _ (hSΛ _ (bΛ j).2) i
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin k) (Fin k) (ZMod 2), A = Mb.toBlocks₁₁ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin k) (Fin k) (ZMod 2), D = Mb.toBlocks₂₂ := ⟨_, rfl⟩
  have hAe : ∀ l j, A l j = Mb (Sum.inl l) (Sum.inl j) := by intro l j; rw [hA]; rfl
  have hDe : ∀ m i, D m i = Mb (Sum.inr m) (Sum.inr i) := by intro m i; rw [hD]; rfl
  have hsplit : Mb.charpoly = A.charpoly * D.charpoly := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Mb]
    rw [h21, Matrix.charpoly_fromBlocks_zero₂₁, hA, hD]
  have hTΛ : ∀ j, toBMat h *ᵥ (bΛ j : BVec (Fin k)) = ∑ l, A l j • (bΛ l : BVec (Fin k)) := by
    intro j
    have hsum := b.sum_repr (toBMat h *ᵥ (bΛ j : BVec (Fin k)))
    rw [Fintype.sum_sum_type] at hsum
    rw [← hsum]
    have h2 : ∑ m, b.repr (toBMat h *ᵥ (bΛ j : BVec (Fin k))) (Sum.inr m) • b (Sum.inr m) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      rw [hrepΛ _ (hSΛ _ (bΛ j).2) m, zero_smul]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl
    intro l _
    rw [hb_inl, hAe, hMb, hb_inl]
  have hTW : ∀ i, toBMat h *ᵥ (bW i : BVec (Fin k)) =
      ∑ m, Mb (Sum.inl m) (Sum.inr i) • (bΛ m : BVec (Fin k)) +
        ∑ m, D m i • (bW m : BVec (Fin k)) := by
    intro i
    have hsum := b.sum_repr (toBMat h *ᵥ (bW i : BVec (Fin k)))
    rw [Fintype.sum_sum_type] at hsum
    rw [← hsum]
    congr 1
    · apply Finset.sum_congr rfl
      intro m _
      rw [hb_inl, hMb, hb_inr]
    · apply Finset.sum_congr rfl
      intro m _
      rw [hb_inr, hDe, hMb, hb_inr]
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin k) (Fin k) (ZMod 2),
      G = Matrix.of fun i j => symp (bW i : BVec (Fin k)) (bΛ j : BVec (Fin k)) := ⟨_, rfl⟩
  have hGe : ∀ i j, G i j = symp (bW i : BVec (Fin k)) (bΛ j : BVec (Fin k)) := by
    intro i j; rw [hG]; rfl
  have hiso : ∀ m l, symp (bΛ m : BVec (Fin k)) (bΛ l : BVec (Fin k)) = 0 :=
    fun m l => hL.1 _ (bΛ m).2 _ (bΛ l).2
  have hrel : Dᵀ * G * A = G := by
    ext i j
    have hp := symp_preserved h (bW i : BVec (Fin k)) (bΛ j : BVec (Fin k))
    rw [hTW, hTΛ, symp_add_left, symp_sum_left, symp_sum_left] at hp
    simp only [symp_smul_left, symp_sum_right, symp_smul_right, hiso, mul_zero,
      Finset.sum_const_zero, zero_add] at hp
    rw [hGe i j, ← hp]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hGe, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
  have hGdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    set w : W := ∑ i, c i • bW i with hw
    have hwv : (w : BVec (Fin k)) = ∑ i, c i • (bW i : BVec (Fin k)) := by
      rw [hw]; simp
    have hwG : ∀ j, symp (w : BVec (Fin k)) (bΛ j : BVec (Fin k)) = 0 := by
      intro j
      rw [hwv, symp_sum_left]
      simp_rw [symp_smul_left]
      have := congrFun hc j
      simp only [Matrix.vecMul, dotProduct, hGe, Pi.zero_apply] at this
      rw [← this]
    have hwΛ : (w : BVec (Fin k)) ∈ sympPerp Λ := by
      rw [mem_sympPerp]
      intro u hu
      have hu' : u = ∑ j, bΛ.repr ⟨u, hu⟩ j • (bΛ j : BVec (Fin k)) := by
        have h1 := bΛ.sum_repr ⟨u, hu⟩
        have h2 := congrArg Subtype.val h1
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
        exact h2.symm
      rw [hu', symp_sum_left]
      apply Finset.sum_eq_zero
      intro j _
      rw [symp_smul_left, symp_comm, hwG, mul_zero]
    rw [lag_perp Λ hL hdim] at hwΛ
    have hw0 : (w : BVec (Fin k)) = 0 := by
      have : (w : BVec (Fin k)) ∈ Λ ⊓ W := ⟨hwΛ, w.2⟩
      rw [hW.inf_eq_bot] at this
      exact this
    have hw0' : w = 0 := Subtype.ext hw0
    have hli := bW.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    exact hc0 (funext fun i => hli c (by rw [← hw0', hw]) i)
  have hAdet : IsUnit A.det := by
    have := congrArg Matrix.det hrel
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    apply isUnit_iff_ne_zero.mpr
    intro hA0
    rw [hA0, mul_zero] at this
    exact hGdet this.symm
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hGdet
  have hDT : Dᵀ = G * A⁻¹ * G⁻¹ := by
    calc Dᵀ = Dᵀ * G * A * A⁻¹ * G⁻¹ := by
          rw [Matrix.mul_assoc (Dᵀ * G) A, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one,
            Matrix.mul_assoc, Matrix.mul_nonsing_inv G hGu, Matrix.mul_one]
      _ = G * A⁻¹ * G⁻¹ := by rw [hrel]
  have hDchar : D.charpoly = A.charpoly.reverse := by
    rw [← Matrix.charpoly_transpose D, hDT]
    have hGU : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr hGu
    have := Matrix.charpoly_units_conj hGU.unit A⁻¹
    rw [IsUnit.unit_spec] at this
    rw [this, charpoly_inv A hAdet]
  refine ⟨A.charpoly, ?_, ?_⟩
  · intro h0
    have := Matrix.det_eq_sign_charpoly_coeff A
    rw [h0, mul_zero] at this
    exact (isUnit_iff_ne_zero.mp hAdet) this
  · rw [hchar, hsplit, hDchar]

end Lag

end AL18

open AutLimits AL18 in
/-- **Lemma 18** (reciprocal factors of prime-order automorphism logical actions;
arXiv:2609.19250v1, p. 77). Let `p ≥ 5` be prime and `Σ` an order-`p` logical action induced by an
automorphism gate on a stabilizer code encoding `k` logical qubits, with characteristic polynomial
`χ_Σ` on the `2k`-dimensional logical space. Then for every irreducible factor `f` of `x^p - 1`
over `F₂`, `ν_f(χ_Σ) = ν_{f*}(χ_Σ)` (C36); moreover if `f = f*` then `ν_f(χ_Σ)` is even. -/
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (C : StabilizerCode Q k) (L : LogicalBasis C) (Sg : Sp (Fin k))
    (hSg : Sg ∈ logicalActions L (autGates Q)) (hord : orderOf Sg = p) :
    ∀ f : (ZMod 2)[X], Irreducible f → f ∣ X ^ p - 1 →
      nu f (toBMat Sg).charpoly = nu (recip f) (toBMat Sg).charpoly ∧
      (IsSelfReciprocal f → Even (nu f (toBMat Sg).charpoly)) := by
  intro f hf hdvd
  have hcop : Nat.Coprime (orderOf Sg) 6 := by
    rw [hord, Nat.Prime.coprime_iff_not_dvd hp]
    intro h6
    have := Nat.le_of_dvd (by norm_num) h6
    interval_cases p
    · norm_num at h6
    · exact absurd hp (by norm_num)
  obtain ⟨Λ, hL, hdim, hinv⟩ := AutLimits.lemma_17 C L Sg hSg hcop
  obtain ⟨g, hg0, hχ⟩ := charpoly_split Sg Λ hL hdim hinv
  have hf0 : f.coeff 0 ≠ 0 := by
    intro h0
    have hX : (X : (ZMod 2)[X]) ∣ f := X_dvd_iff.mpr h0
    have hX2 := dvd_trans hX hdvd
    rw [X_dvd_iff, coeff_sub, coeff_X_pow, coeff_one_zero] at hX2
    have hp0 : p ≠ 0 := hp.ne_zero
    rw [if_neg (Ne.symm hp0)] at hX2
    exact absurd hX2 (by decide)
  have hgne : g ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hg0; exact hg0 rfl
  have hgr0 : g.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hgne
  have hχ0 : (toBMat Sg).charpoly.coeff 0 ≠ 0 := by
    rw [hχ, mul_coeff_zero]
    exact mul_ne_zero hg0 hgr0
  have hχrev : (toBMat Sg).charpoly.reverse = (toBMat Sg).charpoly := by
    rw [hχ, reverse_mul_of_domain, rev_rev g hg0, mul_comm]
  constructor
  · unfold nu recip
    calc multiplicity f (toBMat Sg).charpoly
        = multiplicity f (toBMat Sg).charpoly.reverse := by rw [hχrev]
      _ = multiplicity f.reverse (toBMat Sg).charpoly := nu_rev f _ hf0 hχ0
  · intro hself
    unfold IsSelfReciprocal at hself
    unfold nu
    have hprime : Prime f := hf.prime
    have hgg : g * g.reverse ≠ 0 := mul_ne_zero hgne (by
      intro h0; rw [h0, coeff_zero] at hgr0; exact hgr0 rfl)
    have hfin : FiniteMultiplicity f (g * g.reverse) :=
      FiniteMultiplicity.of_not_isUnit hf.not_isUnit hgg
    rw [hχ, multiplicity_mul hprime hfin, nu_rev f g hf0 hg0, hself]
    exact ⟨multiplicity f g, rfl⟩
