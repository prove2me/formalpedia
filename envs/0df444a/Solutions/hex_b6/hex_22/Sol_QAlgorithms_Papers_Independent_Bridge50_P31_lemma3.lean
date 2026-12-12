-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P31.lemma3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:44:18.770359+00:00
-- url     : https://prove2.me/submissions/0aa2cba6-dc05-44b9-b988-850e777e530d

import Definitions.hex_ea.hex_a8.Def_QAlgorithms_Papers_Independent_Bridge50_P31

open Matrix
open scoped Matrix ComplexOrder
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Dependency50.P28 (LE)
open QAlgorithms.Papers.Independent.Support50.P12 (Alg)
open QAlgorithms.Papers.Independent.Bridge50.P31 (SandwichDefined generalizedSandwich)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Inversion on the nonzero spectrum gives the generalized inverse identity. -/
private lemma supportInverseIdentity (c : Mat I) (hc : c.IsHermitian) :
    c * (supportPower c (-1) * c) = c := by
  classical
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else Real.rpow x (-1)
  have hId : cfc (fun x : ℝ => x) c = c := cfc_id' ℝ c hc.isSelfAdjoint
  have hf : ContinuousOn f (spectrum ℝ c) := c.finite_real_spectrum.continuousOn _
  have hcont : ContinuousOn (fun x : ℝ => x) (spectrum ℝ c) := continuous_id.continuousOn
  change c * (cfc f c * c) = c
  calc
    c * (cfc f c * c) = cfc (fun x : ℝ => x * (f x * x)) c := by
      rw [cfc_mul (fun x : ℝ => x) (fun x => f x * x) c hcont (hf.mul hcont),
        cfc_mul f (fun x : ℝ => x) c hf hcont, hId]
    _ = c := by
      refine (cfc_congr (g := fun x : ℝ => x) ?_).trans hId
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [f, hx, Real.rpow_neg_one]

omit [DecidableEq I] in
/-- A vector in the kernel of the lower diagonal block is killed by the upper right block. -/
private lemma offDiagonalKillsKernel {a b c : Mat I}
    (hM : (fromBlocks a b bᴴ c).PosSemidef) {v : I → ℂ} (hv : c *ᵥ v = 0) :
    b *ᵥ v = 0 := by
  let z : I ⊕ I → ℂ := Sum.elim 0 v
  have hz : fromBlocks a b bᴴ c *ᵥ z = Sum.elim (b *ᵥ v) 0 := by
    simp [z, fromBlocks_mulVec, hv]
  have hq : star z ⬝ᵥ (fromBlocks a b bᴴ c *ᵥ z) = 0 := by
    rw [hz]
    simp [z, Function.star_sumElim, sumElim_dotProduct_sumElim]
  have hk := (hM.dotProduct_mulVec_zero_iff z).mp hq
  rw [hz] at hk
  exact funext fun i => congrFun hk (Sum.inl i)

/-- The shear that removes the off-diagonal blocks. -/
private lemma schurFactorization {a b c x : Mat I} (hc : c.IsHermitian) (hx : c * x = bᴴ) :
    (fromBlocks (1 : Mat I) 0 x 1)ᴴ * fromBlocks (a - b * x) 0 0 c *
      fromBlocks (1 : Mat I) 0 x 1 = fromBlocks a b bᴴ c := by
  have hxc : xᴴ * c = b := by
    simpa [conjTranspose_mul, hc.eq] using congrArg conjTranspose hx
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hx, hxc]

/-- The generalized Schur-complement criterion for the lower diagonal block. -/
theorem solution [Nonempty I] (A : Alg I) (a b c : Mat I)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    (Matrix.fromBlocks a b (bᴴ) c).PosSemidef ↔
      c.PosSemidef ∧ SandwichDefined c (bᴴ) ∧ LE (generalizedSandwich c (bᴴ)) a := by
  change (fromBlocks a b bᴴ c).PosSemidef ↔
    c.PosSemidef ∧ SandwichDefined c bᴴ ∧ (a - bᴴᴴ * supportPower c (-1) * bᴴ).PosSemidef
  rw [conjTranspose_conjTranspose, mul_assoc]
  let d := supportPower c (-1)
  let x := d * bᴴ
  have range_iff (hc : c.PosSemidef) : SandwichDefined c bᴴ ↔ c * x = bᴴ := by
    have hInv : c * (d * c) = c := supportInverseIdentity c hc.isHermitian
    constructor
    · intro hr
      apply ext_of_mulVec_single
      intro i
      obtain ⟨v, hv⟩ := hr (LinearMap.mem_range_self bᴴ.mulVecLin (Pi.single i 1))
      change c *ᵥ v = bᴴ *ᵥ Pi.single i 1 at hv
      dsimp only [x]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← hv, mulVec_mulVec, mulVec_mulVec, mul_assoc, hInv]
    · intro hx
      rintro _ ⟨v, rfl⟩
      exact ⟨x *ᵥ v, by simp only [mulVecLin_apply, mulVec_mulVec, hx]⟩
  have schur_iff (hc : c.PosSemidef) (hx : c * x = bᴴ) :
      (fromBlocks a b bᴴ c).PosSemidef ↔ (a - b * x).PosSemidef := by
    let U : Mat (I ⊕ I) := fromBlocks 1 0 x 1
    have hU : IsUnit U := by
      exact (isUnit_fromBlocks_zero₁₂ (C := x)).2 ⟨isUnit_one, isUnit_one⟩
    rw [← schurFactorization hc.isHermitian hx]
    change (star U * fromBlocks (a - b * x) 0 0 c * U).PosSemidef ↔ (a - b * x).PosSemidef
    rw [hU.posSemidef_star_left_conjugate_iff]
    constructor
    · intro h
      exact h.submatrix Sum.inl
    · intro hs
      refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
      · exact IsHermitian.fromBlocks hs.isHermitian (by simp) hc.isHermitian
      rw [← Sum.elim_comp_inl_inr v]
      simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
        add_zero, zero_add, Function.star_sumElim, sumElim_dotProduct_sumElim]
      exact add_nonneg (hs.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
        (hc.dotProduct_mulVec_nonneg (v ∘ Sum.inr))
  constructor
  · intro hM
    have hc : c.PosSemidef := hM.submatrix Sum.inr
    -- The columns of 1 - d*c lie in the kernel of c, so b*(1 - d*c) vanishes.
    have hInv : c * (d * c) = c := supportInverseIdentity c hc.isHermitian
    have hker : c * (1 - d * c) = 0 := by rw [mul_sub, mul_one, hInv, sub_self]
    have hbker : b * (1 - d * c) = 0 := by
      apply ext_of_mulVec_single
      intro i
      rw [← mulVec_mulVec, zero_mulVec]
      apply offDiagonalKillsKernel hM
      rw [mulVec_mulVec, hker, zero_mulVec]
    have hbdc : b * (d * c) = b := by
      rw [mul_sub, mul_one, sub_eq_zero] at hbker
      exact hbker.symm
    have hd : dᴴ = d := IsSelfAdjoint.cfc
    have hx : c * x = bᴴ := by
      simpa [x, conjTranspose_mul, hc.isHermitian.eq, hd, mul_assoc] using
        congrArg conjTranspose hbdc
    exact ⟨hc, (range_iff hc).mpr hx, (schur_iff hc hx).mp hM⟩
  · rintro ⟨hc, hr, hs⟩
    exact (schur_iff hc ((range_iff hc).mp hr)).mpr hs
