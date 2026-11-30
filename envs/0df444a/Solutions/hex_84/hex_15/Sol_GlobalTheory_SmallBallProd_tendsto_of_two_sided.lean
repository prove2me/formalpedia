-- Prove2me | solution 1 for GlobalTheory.SmallBallProd.tendsto_of_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:20:37.281636+00:00
-- url     : https://prove2.me/submissions/a204e638-8ef1-411c-b5bd-f43ca1aabeb1

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SmallBallProd
namespace GlobalTheory.SmallBallProd
theorem _root_.solution {f : ℝ → ENNReal} {l : Filter ℝ} {L : ENNReal}
    (h : ∀ t : ENNReal, 1 < t → t ≠ ⊤ → ∀ᶠ r in l, f r ≤ t * t * L ∧ L ≤ t * t * f r) :
    Filter.Tendsto f l (nhds L) := by
  let t : ℕ → ENNReal := fun n => 1 + ((n + 1 : ℕ) : ENNReal)⁻¹
  have ht1 : ∀ n, 1 < t n := fun n =>
    ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  have httop : ∀ n, t n ≠ ⊤ := fun n =>
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (by exact_mod_cast Nat.succ_ne_zero n)⟩
  have htl : Filter.Tendsto t Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ENNReal)⁻¹) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
    have := (tendsto_const_nhds (x := (1 : ENNReal))).add h0
    rw [add_zero] at this
    exact this
  have hsq : ∀ c : ENNReal, c ≠ ⊤ → Filter.Tendsto (fun n => t n * t n * c) Filter.atTop (nhds c) := by
    intro c hc
    have := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul htl (Or.inl one_ne_zero) htl (Or.inl one_ne_zero)) (Or.inr hc)
    rw [one_mul, one_mul] at this
    exact this
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨n, hn⟩ := ((hsq l (ne_top_of_lt hl)).eventually (gt_mem_nhds hl)).exists
    filter_upwards [h (t n) (ht1 n) (httop n)] with x hx
    by_contra hc
    push_neg at hc
    have : t n * t n * f x ≤ t n * t n * l := by gcongr
    exact absurd (hn.trans_le (hx.2.trans this)) (lt_irrefl _)
  · intro u hu
    obtain ⟨n, hn⟩ := ((hsq L (ne_top_of_lt hu)).eventually (gt_mem_nhds hu)).exists
    filter_upwards [h (t n) (ht1 n) (httop n)] with x hx
    exact hx.1.trans_lt hn
end GlobalTheory.SmallBallProd
