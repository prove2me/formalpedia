-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.sxF_GV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:28:19.259993+00:00
-- url     : https://prove2.me/submissions/718f3ad6-fcfa-49f0-b262-a8a278ef7d1f

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_84.hex_59.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_inv
import Theorems.hex_1f.hex_d5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_mul
import Theorems.hex_5c.hex_5d.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_gv_inv
import Theorems.hex_b6.hex_c3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rn_nset
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_41.hex_96.Thm_Formalism_FourierDecayAlt_P_PBE_castM_GV
import Theorems.hex_f6.hex_63.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_nset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
theorem _root_.solution {Bj : B.RealPlaceData k ρ Wp Wq} (e : p + ρ = n) {x : PBQ.XP k p ρ} (hx : PBQ.GoodP Bj x) :
    sxF e x ∈ GV k n := by
  refine Formalism.FourierDecayAlt.P.PBE.castM_GV e (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (LeftFubiniLemmas.rn_nset _).1 ?_)
  rw [← Formalism.FourierDecayAlt.P.Dx2.Tower.lev_eq_embG]
  exact Formalism.FourierDecayAlt.P.Dx2.Tower.lev_GV p ρ _
    (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_inv hx.1.1) (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_inv hx.2.1))
end Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
