-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.res_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:44:52.055141+00:00
-- url     : https://prove2.me/submissions/9eb7198c-5954-4233-9d99-8da97870b02f

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_a9.hex_bc.Thm_Formalism_MainNotions_G_CountingStatementReduction_resEv_X
import Theorems.hex_58.hex_11.Thm_Formalism_MainNotions_G_CountingStatementReduction_cellFormula
import Theorems.hex_3e.hex_09.Thm_Formalism_MainNotions_G_CountingStatementReduction_evOne_X
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_CountingStatementReduction_cell_pow_dvd
import Theorems.hex_82.hex_2a.Thm_Formalism_MainNotions_G_CountingStatementReduction_residue_matrix_generic_corner_entry
import Theorems.hex_40.hex_b9.Thm_Formalism_MainNotions_G_CountingStatementReduction_cW_last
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
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] (r : ℕ) (c : ℤ) (ka : Fin (r + 1) → ℤ)
    (hM : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => resMat O r x.1 x.2) (genMat O (r + 1 + 1)).det))
    (f : GLCoord O (r + 1 + 1)) (hf : f ∈ HB O (r + 1) c ka) (e : ℕ) :
    g0r O (r + 1) ^ e ∣ f ↔ X (Fin.last r) ^ e ∣ evalG (R := O) (resMat O r) hM f := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [map_mul, map_pow, residue_matrix_generic_corner_entry]
    exact Dvd.intro _ rfl
  · rintro ⟨F1, hF1⟩
    have h1 := cellFormula O r hf hM
    rw [hF1, map_mul, map_pow, resEv_X, cW_last, mul_pow] at h1
    refine cell_pow_dvd O (r + 1) (X (0, Fin.last (r + 1))) X_prime ?_ e f ?_
    · rw [evOne_X, Matrix.one_apply_ne (Fin.last_pos).ne]
      exact not_isUnit_zero
    · refine ⟨((gam O (r + 1) ^ c : (CA O (r + 1))ˣ) : CA O (r + 1)) *
        (((gam O (r + 1))⁻¹ : (CA O (r + 1))ˣ) : CA O (r + 1)) ^ e *
        resEv (cW O (r + 1)) (cD O (r + 1)) (cD_unit O (r + 1)) F1, ?_⟩
      have h2 : algebraMap (GLCoord O (r + 1 + 1)) (CA O (r + 1)) f = iotaA O (r + 1) f := rfl
      rw [h2, h1]
      unfold g0r
      ring
end Formalism.MainNotions.G.CountingStatementReduction
