-- Prove2me | solution 1 for Formalism.L2.Th1.Top.ThmBGaussInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:31.795347+00:00
-- url     : https://prove2.me/submissions/341d4a3e-1ad0-4717-b219-11d242d91a5f

import Definitions.hex_f6.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementD
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_93.hex_73.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussIntOf
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_96.hex_91.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_ce.hex_24.Thm_Formalism_L2_Th1_G_intDThmBGauss
import Theorems.hex_3d.hex_da.Thm_Formalism_L2_Th1_Top_CAux_frame
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Th1_Top_CAux_ne_two
import Theorems.hex_5a.hex_2c.Thm_Formalism_L2_Th1_Top_CAux_norm_d_eq
import Theorems.hex_d6.hex_23.Thm_Formalism_L2_Th1_Top_CAux_norm_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open CAux
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hC : CalcP) (hS : ShapeCM) : ThmBGaussInt := by
  intro dK L hsq hmod hcm p _ h5 hd ι hW O _ _ τ hτ
  obtain ⟨hFr, hF1, hall, hbin⟩ := hC dK L hmod hcm p h5 ι hW
  obtain ⟨-, hu, -⟩ := frame L ι hW
  have hSh := hS dK L hmod hcm p hd ι hW
  have hSh' : Formalism.L2.Th1.G.ShapeAt (Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.E.curveL p L ι))
      (Formalism.L2.Th1.A.expSer (Formalism.L2.Th1.E.curveL p L ι)) (phC p L ι) p := by
    refine ⟨?_, hSh.2⟩
    rw [← norm_d_eq hsq hd]
    exact hSh.1
  exact Formalism.L2.Th1.G.intDThmBGauss p _ _ _ hFr hu hF1 hSh' (norm_two (ne_two hmod hd)) O τ
    (fun α => (hall _ _ (hτ α)).1)
    (fun z hz => hbin _ (by have := hτ z; rwa [hz] at this))
    (fun α => (hall _ _ (hτ α)).2.1) (fun α => (hall _ _ (hτ α)).2.2)
end Formalism.L2.Th1.Top
