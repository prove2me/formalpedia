-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.map_inv_haarLieN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:43:07.610799+00:00
-- url     : https://prove2.me/submissions/38b53e65-7867-4626-971b-52a7dcaa96db

import Definitions.hex_ce.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FdegOfSchur
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
import Theorems.hex_be.hex_2a.Thm_Formalism_FourierDecayAlt_P_S3dx6_mp_inv_N
import Theorems.hex_b7.hex_6e.Thm_Formalism_MainNotions_BridgeCSB_haarLie_N_eq
import Theorems.hex_9e.hex_71.Thm_Formalism_MainNotions_BridgeCSB_isHaarOn_nuN
import Theorems.hex_25.hex_87.Thm_P2M_Formalism_MainNotions_BridgeLemma__hu_haarUp_dec7df511950


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (κ : ℝ≥0∞) :
    (haarLie (Nset k r) κ).map (Formalism.FourierDecayAlt.P.B7.invM (k := k) (r := r)) = haarLie (Nset k r) κ := by
  obtain ⟨c, -, he⟩ := Formalism.MainNotions.BridgeCSB.haarLie_N_eq (k := k) (r := r)
  have h0 := (Formalism.FourierDecayAlt.P.S3dx6.mp_inv_N
    (Formalism.MainNotions.BridgeLemma₃.hu_haarUp.2 k r _ Formalism.MainNotions.BridgeCSB.isHaarOn_nuN)).map_eq
  rw [he κ, Measure.map_smul, Measure.map_smul, h0]
end Formalism.MainNotions.S.Pv.AmpDDPf
