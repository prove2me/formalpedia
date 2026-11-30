-- Prove2me | solution 1 for PI.WBL.NIS.schurH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:17.00113+00:00
-- url     : https://prove2.me/submissions/a249143f-6f69-4b50-9ddd-ce6e049a436b

import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_26.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_SchurH
import Theorems.hex_34.hex_79.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_fdeg_exists
import Theorems.hex_48.hex_38.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_schur_hpk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.WBL PI.WBL.NIS
namespace PI.WBL.NIS
theorem _root_.solution : Formalism.FourierDecayAlt.ThreeDimData.SchurH := by
  intro k r ε lam H _ _ _ σ μG _ hσ hμ
  obtain ⟨P, hP, hDS⟩ := hσ
  obtain ⟨d, hd⟩ := Formalism.MainNotions.SchurRelationsDiscreteSeries.fdeg_exists (ε := ε) (lam := lam)
    (σ := fun g => σ (P⁻¹ * g * P)) hDS
  exact Formalism.MainNotions.SchurRelationsDiscreteSeries.schur_hpk (σ := σ) (P := P) hP hd hμ
end PI.WBL.NIS
