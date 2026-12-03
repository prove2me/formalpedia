-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.res_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:58:08.144883+00:00
-- url     : https://prove2.me/submissions/720da96a-5b9a-4dd9-924f-0bef1a772eb2

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_58.hex_11.Thm_Formalism_MainNotions_G_CountingStatementReduction_cellFormula
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_CountingStatementReduction_cell_pow_dvd
import Theorems.hex_a9.hex_91.Thm_Formalism_MainNotions_G_CountingStatementReduction_HB_of_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (r : ℕ) (c : ℤ)
    (ka : Fin (r + 1) → ℤ)
    (hM : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => resMat O r x.1 x.2) (genMat O (r + 1 + 1)).det))
    (f : GLCoord O (r + 1 + 1)) (hf : f ∈ HB O (r + 1) c ka) (a : O)
    (F : MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1))) (ha : a ≠ 0)
    (hF : evalG (R := O) (resMat O r) hM f = algebraMap O _ a * F) :
    ∃ f' ∈ HB O (r + 1) c ka, evalG (R := O) (resMat O r) hM f' = F := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, u, hau⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have h1 := cellFormula O r hf hM
  rw [hF, map_mul, AlgHom.commutes] at h1
  have hdv : algebraMap _ (GLCoord O (r + 1 + 1)) (C ϖ : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1) ) O) ^ k ∣ f := by
    refine cell_pow_dvd O (r + 1) (C ϖ) ((MvPolynomial.prime_C_iff _).2 hϖ.prime) ?_ k f ?_
    · unfold evOne
      rw [aeval_C]
      exact hϖ.not_isUnit
    · refine ⟨algebraMap O (CA O (r + 1)) (u : O) * (((gam O (r + 1) ^ c : (CA O (r + 1))ˣ) : CA O (r + 1)) *
        resEv (cW O (r + 1)) (cD O (r + 1)) (cD_unit O (r + 1)) F), ?_⟩
      have h2 : algebraMap (GLCoord O (r + 1 + 1)) (CA O (r + 1)) f = iotaA O (r + 1) f := rfl
      have h3 : algebraMap (GLCoord O (r + 1 + 1)) (CA O (r + 1)) (algebraMap _ (GLCoord O (r + 1 + 1))
          (C ϖ : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) O)) = algebraMap O (CA O (r + 1)) ϖ := by
        rw [IsScalarTower.algebraMap_apply O (GLCoord O (r + 1 + 1)) (CA O (r + 1)),
          IsScalarTower.algebraMap_apply O (MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) O) (GLCoord O (r + 1 + 1)),
          MvPolynomial.algebraMap_eq]
      rw [h2, h1, h3, hau, map_mul, map_pow]
      ring
  obtain ⟨f0, hf0⟩ := hdv
  have hCa : algebraMap O (GLCoord O (r + 1 + 1)) a =
      algebraMap _ (GLCoord O (r + 1 + 1)) (C ϖ : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) O) ^ k *
        algebraMap O (GLCoord O (r + 1 + 1)) (u : O) := by
    rw [hau, map_mul, map_pow,
      IsScalarTower.algebraMap_apply O (MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) O) (GLCoord O (r + 1 + 1)) ϖ,
      MvPolynomial.algebraMap_eq]
    ring
  set f' : GLCoord O (r + 1 + 1) := algebraMap O (GLCoord O (r + 1 + 1)) ((u⁻¹ : Oˣ) : O) * f0 with hf'
  have hff : f = algebraMap O (GLCoord O (r + 1 + 1)) a * f' := by
    rw [hf0, hCa, hf']
    have : algebraMap O (GLCoord O (r + 1 + 1)) (u : O) * algebraMap O (GLCoord O (r + 1 + 1)) ((u⁻¹ : Oˣ) : O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc _ = algebraMap _ (GLCoord O (r + 1 + 1)) (C ϖ : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) O) ^ k *
          (algebraMap O (GLCoord O (r + 1 + 1)) (u : O) * algebraMap O (GLCoord O (r + 1 + 1)) ((u⁻¹ : Oˣ) : O)) * f0 := by
            rw [this, mul_one]
      _ = _ := by ring
  refine ⟨f', HB_of_smul O (r + 1) c ka a ha f' (hff ▸ hf), ?_⟩
  have h4 : algebraMap O (MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1))) a * evalG (R := O) (resMat O r) hM f' =
      algebraMap O _ a * F := by
    rw [← hF]
    conv_rhs => rw [hff, map_mul, evalG_algebraMap]
  have hne : algebraMap O (MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1))) a ≠ 0 := by
    rw [MvPolynomial.algebraMap_apply]
    intro h
    have h5 := C_injective _ _ (h.trans C_0.symm)
    rw [IsScalarTower.algebraMap_apply O (MvPolynomial (Fin (r + 1) × Fin (r + 1)) O) (GLCoord O (r + 1))] at h5
    have h6 := GL_inj O (r + 1) (h5.trans (map_zero _).symm)
    rw [MvPolynomial.algebraMap_eq] at h6
    exact ha (C_injective _ _ (h6.trans C_0.symm))
  exact mul_left_cancel₀ hne h4
end Formalism.MainNotions.G.CountingStatementReduction
