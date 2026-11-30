-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.measurePreserving_prod_perm_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:20:04.097875+00:00
-- url     : https://prove2.me/submissions/bf97b42b-3ec0-4c43-a026-1e32dd620553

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
theorem _root_.solution : MeasurePreserving (fun p : α × ((β × γ) × δ) => ((p.2.1.1, p.1), (p.2.1.2, p.2.2)))
    (μa.prod ((μb.prod μc).prod μd)) ((μb.prod μa).prod (μc.prod μd)) := by
  have k1 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd)
  have k2 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μa μb (μc.prod μd))
  have k3 := (Measure.measurePreserving_swap (μ := μa) (ν := μb)).prod (MeasurePreserving.id (μc.prod μd))
  exact k3.comp (k2.comp k1)
end Formalism.FourierDecayAlt.P.PBM
