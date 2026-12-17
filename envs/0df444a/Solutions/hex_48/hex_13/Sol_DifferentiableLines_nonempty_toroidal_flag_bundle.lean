-- Prove2me | solution 1 for DifferentiableLines.nonempty_toroidal_flag_bundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:03:41.524348+00:00
-- url     : https://prove2.me/submissions/4d3daeda-fac8-4a85-8928-f34b239a0edd

import Mathlib
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValuationSubringComplexPrimeMemNonunits
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_48.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagNonempty
import Definitions.hex_ae.hex_ef.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_NonemptyToroidalFlagBundle
import Theorems.hex_ff.hex_b5.Thm_GlobalTheory_CompHS_TorFlagEx_pushInvertible_of_hasTheta
import Theorems.hex_ff.hex_81.Thm_GlobalTheory_CompHS_TorFlagEx_torFlag_of_model
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_ThetaNormal_hasTheta_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
namespace DifferentiableLines
theorem _root_.solution : GlobalTheory.Published.ToroidalCompactification → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l), 1 ≤ D.p + D.q → Nonempty (GlobalTheory.CompHS.TorFlag Xo c) := by
  intro hP E _ _ _ H Dw l Xo c hd
  obtain ⟨Y, hs, hb, hk⟩ := hP E H Dw hd l Xo c
  exact GlobalTheory.CompHS.TorFlagEx.torFlag_of_model Y hs hb hk
    (GlobalTheory.CompHS.TorFlagEx.pushInvertible_of_hasTheta Y (GlobalTheory.ThetaNormal.hasTheta_of_smooth E H Dw hd l Xo c Y hs))
end DifferentiableLines
