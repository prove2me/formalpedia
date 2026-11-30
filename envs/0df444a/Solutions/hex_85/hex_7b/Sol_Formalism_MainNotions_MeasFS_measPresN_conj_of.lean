-- Prove2me | solution 1 for Formalism.MainNotions.MeasFS.measPresN_conj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:28:12.386989+00:00
-- url     : https://prove2.me/submissions/27257ffb-6e21-4636-9191-855d6a9696ac

import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Definitions.hex_4d.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_LieNUpper
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_88.hex_13.Def_Formalism_PeriodIntegrals_BesselPeriodGGP
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_da.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_IsHaarOnUWsetOfIsHaarOnOfUnivEqOne
import Theorems.hex_b7.hex_87.Thm_Formalism_MainNotions_MeasFS_conj_meas
import Theorems.hex_3a.hex_c1.Thm_Formalism_MainNotions_MeasFS_rmul_meas
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_0e.hex_48.Thm_Formalism_FourierDecayAlt_P_b2_conjInvRaw_proof
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_85.hex_a0.Thm_PI_WUN_UH_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.MeasFS
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.MeasFS
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {μN : Measure (Mt k r)}
    (hN : Formalism.FourierDecayAlt.B.IsHaarOn (Nset k r) μN) (hz : inWb k r z) (hT : 0 < Tz k r z) :
    ∀ h ∈ UWset k r z, ∀ m ∈ Nset k r,
      MeasurePreserving (fun x : Mt k r => fun i j => (h⁻¹ * Matrix.of x * h * m) i j) μN μN := by
  intro h hh m hm
  have hdet : IsUnit h.det := PI.WUN.UH_det hh.1
  have hhi : h⁻¹ ∈ UWset k r z := (Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z).inv_mem h hh
  have hC : MeasurePreserving (conjM (k := k) (r := r) h⁻¹) μN μN :=
    ⟨conj_meas h⁻¹, Formalism.FourierDecayAlt.P.b2_conjInvRaw_proof k r z _ hz hT hN h⁻¹ hhi⟩
  have hR : MeasurePreserving (Formalism.FourierDecayAlt.B.rmulF m : Mt k r → Mt k r) μN μN :=
    ⟨rmul_meas m, hN.right m hm⟩
  have e : (fun x : Mt k r => fun i j => (h⁻¹ * Matrix.of x * h * m) i j) =
      (Formalism.FourierDecayAlt.B.rmulF m : Mt k r → Mt k r) ∘ conjM (k := k) (r := r) h⁻¹ := by
    funext x
    exact (congrArg (fun t : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ =>
      (fun i j => (h⁻¹ * Matrix.of x * t * m) i j : Mt k r)) (Matrix.nonsing_inv_nonsing_inv h hdet)).symm
  rw [e]
  exact hR.comp hC
end Formalism.MainNotions.MeasFS
