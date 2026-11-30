-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.S3dx4.ae_mem_UWset_and_mem_Nset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:35:21.880879+00:00
-- url     : https://prove2.me/submissions/4a92a0b3-d31b-487e-b851-1890e95db994

import Definitions.hex_84.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuadAOf
import Definitions.hex_a0.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeSS
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
namespace Formalism.FourierDecayAlt.P.S3dx4
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    [SigmaFinite D.μW] [SigmaFinite D.μN] :
    ∀ᵐ p ∂(D.μW.prod D.μN), Matrix.of p.1 ∈ Formalism.QuantumDeterminants.UWset k r D.z ∧ Matrix.of p.2 ∈ Formalism.QuantumDeterminants.Nset k r := by
  have hW : ∀ᵐ x ∂D.μW, Matrix.of x ∈ Formalism.QuantumDeterminants.UWset k r D.z := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx => hx) D.haarW.conc
  have hN : ∀ᵐ x ∂D.μN, Matrix.of x ∈ Formalism.QuantumDeterminants.Nset k r := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx => hx) D.haarN.conc
  exact (Measure.quasiMeasurePreserving_fst.ae hW).and (Measure.quasiMeasurePreserving_snd.ae hN)
end Formalism.FourierDecayAlt.P.S3dx4
