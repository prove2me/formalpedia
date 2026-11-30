-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.eU_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:02.112127+00:00
-- url     : https://prove2.me/submissions/d7775556-0189-48d5-abd7-ebf58463569a

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_1e.hex_05.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_probE
import Theorems.hex_5e.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_dropE_mp
import Theorems.hex_c6.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_probT
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution {m : ℕ} (σ : Equiv.Perm (Fin m)) [IsEmpty (U.LW σ)] :
    MeasurePreserving (eU σ) volume volume := by
  have hT := Dx2.SL.probT m
  have hL : IsProbabilityMeasure (volume : Measure (U.LW σ → ℂ)) := probE
  have s1 : SigmaFinite (volume : Measure (U.LW σ → ℂ)) := inferInstance
  have s2 : SigmaFinite (volume : Measure (G.UT m → ℂ)) := inferInstance
  have s3 : SFinite (volume : Measure ((U.LW σ → ℂ) × (G.UT m → ℂ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h1 := Dx2.SL.dropE_mp ((Fin 0 → Fin m → ℂ) × (Fin m → Fin 0 → ℂ)) ((U.LW σ → ℂ) × (G.UT m → ℂ))
    volume volume
  have h2 := Dx2.SL.dropE_mp (U.LW σ → ℂ) (G.UT m → ℂ) volume volume
  exact h2.comp h1
end Formalism.FourierDecayAlt.P.PBJ.Om
