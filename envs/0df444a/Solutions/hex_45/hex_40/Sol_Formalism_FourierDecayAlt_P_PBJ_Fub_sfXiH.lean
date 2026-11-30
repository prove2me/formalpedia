-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.sfXiH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:22.367663+00:00
-- url     : https://prove2.me/submissions/158e763b-e496-422e-a7d5-f4d1ffe72938

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (P S : ℕ) (σ : Equiv.Perm (Fin P)) : SFinite (volume : Measure (U.XiH P S σ)) := by
  have c1 : SigmaFinite (volume : Measure (Fin S → Fin P → ℂ)) := inferInstance
  have c2 : SigmaFinite (volume : Measure (Fin P → Fin S → ℂ)) := inferInstance
  have c3 : SigmaFinite (volume : Measure (U.LW σ → ℂ)) := inferInstance
  have c4 : SigmaFinite (volume : Measure (G.UT P → ℂ)) := inferInstance
  have c5 : SigmaFinite (volume : Measure ((Fin S → Fin P → ℂ) × (Fin P → Fin S → ℂ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have c6 : SigmaFinite (volume : Measure ((U.LW σ → ℂ) × (G.UT P → ℂ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod]; infer_instance
end Formalism.FourierDecayAlt.P.PBJ.Fub
