-- Prove2me | solution 2 for GlobalTheory.T.hecke_value_not_finite_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:27.781942+00:00
-- url     : https://prove2.me/submissions/906609a7-db6a-4eba-adf3-6a3fcc9961ee

import Mathlib
import Definitions.hex_44.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeValueNotFiniteOrder
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeValueNotFiniteOrderStatement
import Theorems.hex_fe.hex_88.Thm_GlobalTheory_CMSplitValue_not_isOfFinOrder_val
import Theorems.hex_51.hex_d0.Thm_GlobalTheory_SplitValuePow_not_isOfFinOrder_val
import Theorems.hex_b4.hex_e1.Thm_GlobalTheory_SplitValue_not_isOfFinOrder_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → IsGalois ℚ E → ∀ (τ : ∀ w : InfinitePlace F, EmbOver E w) (H : Formalism.L2.Host.HChar E) (n : InfinitePlace F → ℤ), H.HasInf (fun w => (τ w).1) n → (∀ w, n w ≠ 0) → ∀ (p : ℕ), p.Prime → ∀ W : HeightOneSpectrum (𝓞 E), Ideal.absNorm W.asIdeal = p → (p : 𝓞 E) ∉ W.asIdeal ^ 2 → ¬ IsOfFinOrder (H.val W) := by
  first | exact @GlobalTheory.CMSplitValue.not_isOfFinOrder_val | exact GlobalTheory.CMSplitValue.not_isOfFinOrder_val | (intros; apply GlobalTheory.CMSplitValue.not_isOfFinOrder_val <;> assumption)
end _root_.GlobalTheory.T
