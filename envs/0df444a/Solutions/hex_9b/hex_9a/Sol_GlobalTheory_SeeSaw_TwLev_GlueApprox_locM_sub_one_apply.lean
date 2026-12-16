-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TwLev.GlueApprox.locM_sub_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:15:36.090922+00:00
-- url     : https://prove2.me/submissions/c9c580f1-98c2-4a69-b946-483391e90767

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_88.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalAtPrimesUnitaryCongruentOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_a9.hex_81.Thm_GlobalTheory_Mem_ColAd_locM_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev GlobalTheory.SeeSaw.TwLev.GlueApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.SeeSaw.TwLev.GlueApprox
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (x : GL (Fin n) (AfE F E)) (i j : Fin n) :
    (ColAd.locM w x - 1) i j =
      adAt F w ((x : Matrix (Fin n) (Fin n) (AfE F E)) i j - (1 : Matrix (Fin n) (Fin n) (AfE F E)) i j) := by
  rw [map_sub, ← ColAd.locM_one (F := F) (P := w)]
  rfl
end GlobalTheory.SeeSaw.TwLev.GlueApprox
