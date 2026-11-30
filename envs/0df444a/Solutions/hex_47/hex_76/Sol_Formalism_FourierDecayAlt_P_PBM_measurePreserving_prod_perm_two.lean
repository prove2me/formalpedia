-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.measurePreserving_prod_perm_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:22:24.97513+00:00
-- url     : https://prove2.me/submissions/4fc24ac2-7b35-4801-a9de-de32b80fdb4a

import Definitions.hex_20.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UTransEMp
import Definitions.hex_7d.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdPermThree
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ) [SFinite μa] [SFinite μb] [SFinite μc]
  [SFinite μd]
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution : MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.2.2, p.1.2)))
    ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μd.prod μb)) := by
  have g1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have g2 := (MeasurePreserving.id μa).prod (Measure.measurePreserving_swap (μ := μb) (ν := μc.prod μd))
  have g3 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μd μb)
  have g4 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μa μc (μd.prod μb))
  exact g4.comp (g3.comp (g2.comp g1))
end Formalism.FourierDecayAlt.P.PBM
