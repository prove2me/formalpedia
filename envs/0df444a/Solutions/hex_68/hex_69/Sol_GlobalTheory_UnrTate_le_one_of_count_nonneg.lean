-- Prove2me | solution 1 for GlobalTheory.UnrTate.le_one_of_count_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:51:47.592309+00:00
-- url     : https://prove2.me/submissions/d12abe4b-78f4-49a8-be23-a218d8bcc215

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalIdealOfCountLeOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnrTate
theorem _root_.solution {K : FractionalIdeal (𝓞 E)⁰ E} (hK : K ≠ 0)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), 0 ≤ FractionalIdeal.count E P K) : K ≤ 1 := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' E hK]
  refine finprod_induction (fun I => I ≤ 1) le_rfl (fun a b ha hb => ?_) (fun P => ?_)
  · calc a * b ≤ 1 * 1 := mul_le_mul' ha hb
      _ = 1 := one_mul 1
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (h P)
    show (P.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ FractionalIdeal.count E P K ≤ 1
    rw [hn, zpow_natCast]
    exact pow_le_one' FractionalIdeal.coeIdeal_le_one n
end GlobalTheory.UnrTate
