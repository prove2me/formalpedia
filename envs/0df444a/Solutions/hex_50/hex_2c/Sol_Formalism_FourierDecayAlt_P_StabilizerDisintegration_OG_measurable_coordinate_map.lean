-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG.measurable_coordinate_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:33:39.862532+00:00
-- url     : https://prove2.me/submissions/25ce6e4e-b0fa-4b40-a09e-f459aeb9f06c

import Definitions.hex_f3.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdRearrange
import Definitions.hex_b3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMUpper
import Definitions.hex_ae.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbJConvCpt
import Definitions.hex_56.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableCoordinateMap
import Theorems.hex_62.hex_95.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_mul
import Theorems.hex_18.hex_ac.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_star
import Theorems.hex_8c.hex_01.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_tau
import Theorems.hex_73.hex_b9.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OF_measM_lowP
import Theorems.hex_95.hex_f8.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OF_measM_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable (S : B.RealPlaceData k r Wp Wq) (w : Equiv.Perm (Fin (r + 1)))
  (e : ((C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) ≃ᵐ (G.UT (r + 1) → ℂ))
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
theorem _root_.solution : Measurable fun q : RR k r w => Xi0 S w q := by
  have h1 : MeasM fun q : RR k r w => C2.tauM k r S.z (lowP w q.1.2.1)ᴴ * Matrix.of q.1.2.2 :=
    measM_mul (measM_tau _ (measM_star (OF.measM_lowP w measurable_fst.snd.fst))) measurable_fst.snd.snd
  have h2 : MeasM fun q : RR k r w => C2.tauM k r S.z' (G.upper q.2.2.1) * Matrix.of q.2.2.2 :=
    measM_mul (measM_tau _ (OF.measM_upper measurable_snd.snd.fst)) measurable_snd.snd.snd
  exact (measurable_fst.fst.prodMk h1).prodMk (measurable_snd.fst.prodMk h2)
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
