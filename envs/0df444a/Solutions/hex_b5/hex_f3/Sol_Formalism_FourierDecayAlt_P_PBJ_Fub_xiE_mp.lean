-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.xiE_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:56:59.380763+00:00
-- url     : https://prove2.me/submissions/c5a7d9da-a420-461c-adb5-178b5e4e84a1

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_fc.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_shearE_mp
import Theorems.hex_29.hex_3e.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_lwSplit_mp
import Theorems.hex_a3.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_utSplit_mp
import Theorems.hex_5e.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_dropE_mp
import Theorems.hex_b5.hex_9c.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_lwSplit_mp
import Theorems.hex_1a.hex_ed.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_measurePreserving_prod_middle_swap
import Theorems.hex_c6.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_probT
import Theorems.hex_5a.hex_43.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_shearE_mp
import Theorems.hex_aa.hex_dc.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_utSplit_mp
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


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
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution : MeasurePreserving (xiE σh σb) volume (volume.prod volume) := by
  have hT := Dx2.SL.probT (p + s)
  have hTb := Dx2.SL.probT s
  have i1 : SigmaFinite (volume : Measure (Fin s → Fin p → ℂ)) := inferInstance
  have i2 : SigmaFinite (volume : Measure (Fin p → Fin s → ℂ)) := inferInstance
  have i3 : SigmaFinite (volume : Measure (U.LW σh → ℂ)) := inferInstance
  have i4 : SigmaFinite (volume : Measure (G.UT p → ℂ)) := inferInstance
  have i5 : SigmaFinite (volume : Measure (G.UT s → ℂ)) := inferInstance
  have i6 : SigmaFinite (volume : Measure (U.LW σb → ℂ)) := inferInstance
  have h1 : MeasurePreserving (Dx2.SL.dropE ((Fin 0 → Fin (p + s) → ℂ) × (Fin (p + s) → Fin 0 → ℂ))
      ((U.LW (sigQ σh σb) → ℂ) × (G.UT (p + s) → ℂ))) volume (volume.prod volume) :=
    Dx2.SL.dropE_mp _ _ volume _
  have h2 := (lwSplit_mp σh σb).prod (utSplit_mp (p := p) (s := s))
  have h3 := Dx2.SL.measurePreserving_prod_middle_swap ((volume : Measure (U.LW σh → ℂ)).prod (volume : Measure (Fin s → Fin p → ℂ)))
    (volume : Measure (U.LW σb → ℂ)) ((volume : Measure (G.UT p → ℂ)).prod (volume : Measure (Fin p → Fin s → ℂ)))
    (volume : Measure (G.UT s → ℂ))
  have h4a := Dx2.SL.measurePreserving_prod_middle_swap (volume : Measure (U.LW σh → ℂ)) (volume : Measure (Fin s → Fin p → ℂ))
    (volume : Measure (G.UT p → ℂ)) (volume : Measure (Fin p → Fin s → ℂ))
  have h4b := shearE_mp σh σb
  have h4c := Measure.measurePreserving_swap
    (μ := ((volume : Measure (U.LW σh → ℂ)).prod (volume : Measure (G.UT p → ℂ))))
    (ν := ((volume : Measure (Fin s → Fin p → ℂ)).prod (volume : Measure (Fin p → Fin s → ℂ))))
  have h5 := (Dx2.SL.dropE_mp ((Fin 0 → Fin s → ℂ) × (Fin s → Fin 0 → ℂ)) ((U.LW σb → ℂ) × (G.UT s → ℂ)) volume
    ((volume : Measure (U.LW σb → ℂ)).prod (volume : Measure (G.UT s → ℂ)))).symm _
  exact ((h4c.comp (h4b.comp h4a)).prod h5).comp (h3.comp (h2.comp h1))
end Formalism.FourierDecayAlt.P.PBJ.Fub
