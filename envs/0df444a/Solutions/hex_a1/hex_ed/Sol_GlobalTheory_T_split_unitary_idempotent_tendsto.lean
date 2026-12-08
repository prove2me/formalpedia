-- Prove2me | solution 1 for GlobalTheory.T.split_unitary_idempotent_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:41:55.738226+00:00
-- url     : https://prove2.me/submissions/71d4d956-691f-4267-98da-58b2a3808d9c

import Mathlib
import Definitions.hex_de.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryIdempotentTendsto
import Mathlib
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseAdeleExtInfiniteFinite
import Definitions.hex_60.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryIdempotentTendstoStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_22.hex_53.Thm_GlobalTheory_TailFix_tendsto_splU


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J), At (fun u : AF F => u.2) (mat g - 1) → Filter.Tendsto (fun S : Finset (Pl F) => GlobalTheory.TailFix.splU (GlobalTheory.TailFix.idem S) (GlobalTheory.TailFix.idem_mul_self S) g) Filter.atTop (𝓝 g) := by
  first | exact @GlobalTheory.TailFix.tendsto_splU | exact GlobalTheory.TailFix.tendsto_splU | (intros; apply GlobalTheory.TailFix.tendsto_splU <;> assumption)
end _root_.GlobalTheory.T
