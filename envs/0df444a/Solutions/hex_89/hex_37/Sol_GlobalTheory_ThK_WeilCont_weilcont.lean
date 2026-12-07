-- Prove2me | solution 1 for GlobalTheory.ThK.WeilCont.weilcont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:01:45.964201+00:00
-- url     : https://prove2.me/submissions/e51e8c85-0a8f-4f0b-bf04-8983c566bdb3

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_78.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartzStatement
import Definitions.hex_26.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryLocallyCompactHausdorff
import Definitions.hex_3c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBoundedStatement
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendstoStatement
import Definitions.hex_0f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuous
import Theorems.hex_e9.hex_36.Thm_GlobalTheory_ThK_WeilCont_continuousOn_of_weak
import Theorems.hex_cc.hex_df.Thm_GlobalTheory_ThK_WeilCont_weak_cont
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_01.hex_a0.Thm_GlobalTheory_AdelicUnitaryTop_lcsc_UA
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_69.hex_84.Thm_GlobalTheory_T_weil_action_maps_schwartz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.WeilCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.WeilCont
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ f : SInf F (Fin a' × Fin (a + a')), ContinuousOn (fun g => locOpInf (om' (g, 1)) f) (UAt σ G.V' (evI F)) := by
  intro hP F E _ _ _ _ _ σ B a a' G X om om' hT f
  haveI : SecondCountableTopology (UA σ G.V'.J) := (GlobalTheory.AdelicUnitaryTop.lcsc_UA F E σ a' G.V'.J).2.1
  haveI : FirstCountableTopology (UA σ G.V'.J) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  exact continuousOn_of_weak fun T => weak_cont B G X om om' hT
    (GlobalTheory.T.weil_action_maps_schwartz hP F E σ a' (a + a') G.V' G.W G.M' B.ψ X.α (X.α / X.β) om' hT.base.cm hT.base.std hT.weil') f T
end GlobalTheory.ThK.WeilCont
