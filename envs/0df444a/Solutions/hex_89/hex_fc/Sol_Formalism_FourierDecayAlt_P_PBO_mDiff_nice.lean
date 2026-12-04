-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBO.mDiff_nice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:47:28.913289+00:00
-- url     : https://prove2.me/submissions/f83068c7-eff2-47c0-9880-0d0952db4594

import Definitions.hex_53.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffForm
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_b3.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormWaveMDiff
import Theorems.hex_a0.hex_28.Thm_Formalism_FourierDecayAlt_P_PBO_mDiff_apply_eq
import Theorems.hex_e1.hex_73.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_add
import Theorems.hex_37.hex_3f.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_smul
import Theorems.hex_2a.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBFV_waveG_nice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
open scoped ComplexConjugate
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBO
theorem _root_.solution (Bs : B.RealPlaceData k ρ Wp Wq) (σ : ℂ) (w : List C.Letter) (ε : ℝ)
    (x : Wd.Ix (Fin w.length) → B.Mat k ρ → (Wq →L[ℂ] Wp)) (hx : ∀ e, JC.NiceCoef Bs ε (x e)) :
    ∀ e, JC.NiceCoef Bs ε (mDiff Bs σ w x e) := by
  intro e
  rw [mDiff_apply_eq]
  have hw : ∀ t, JC.NiceCoef Bs ε (KB.waveG Bs t w x e) := fun t => Formalism.FourierDecayAlt.P.PBFV.waveG_nice Bs ε t w x hx e
  exact Formalism.FourierDecayAlt.P.JCx2.mn_nice_add (Formalism.FourierDecayAlt.P.JCx2.mn_nice_add (Formalism.FourierDecayAlt.P.JCx2.mn_nice_add (hw _)
    (Formalism.FourierDecayAlt.P.JCx2.mn_nice_smul _ (hw _))) (Formalism.FourierDecayAlt.P.JCx2.mn_nice_smul _ (hw _)))
    (Formalism.FourierDecayAlt.P.JCx2.mn_nice_smul _ (hx e))
end Formalism.FourierDecayAlt.P.PBO
