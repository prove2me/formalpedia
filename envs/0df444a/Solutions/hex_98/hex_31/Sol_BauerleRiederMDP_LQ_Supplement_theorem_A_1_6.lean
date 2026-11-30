-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_A_1_6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:07:25.810708+00:00
-- url     : https://prove2.me/submissions/312aa3cc-49eb-4ead-a0b8-facf9344d52b

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open Filter Topology
namespace BauerleRiederMDP.LQ.Supplement

/-- **Theorem A.1.6** (Bäuerle & Rieder, *Markov Decision Processes with Applications to Finance*
(2011), Theorem A.1.6, p.350, PDF 356). Let `(v_n)` be a sequence of functions `v_n : M → ℝ` and
`(δ_n) ⊂ ℝ_+` with `lim δ_n = 0` such that `v_n(a) ≥ v_m(a) − δ_m` for `a ∈ M`, `n ≥ m`. Then the
limit `v_∞ := lim v_n` exists and
`lim_n sup_{a ∈ M} v_n(a) = sup_{a ∈ M} lim_n v_n(a) = sup_{a ∈ M} v_∞(a)`.

**Formalization Note.** No topology, measurability or compactness of `M` is assumed (none is used).
The limit may be `+∞` and the suprema may be `+∞`, so they are taken in `EReal`; for empty `M` both
suprema are `−∞`. The middle term `sup_a lim_n v_n(a)` is `sup_a v_∞(a)` by the definition of
`v_∞`. -/
theorem _root_.solution {M : Type*} (v : ℕ → M → ℝ)
    (δ : ℕ → ℝ) (hδ_nonneg : ∀ n, 0 ≤ δ n) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hinc : ∀ a n m, m ≤ n → v m a - δ m ≤ v n a) :
    ∃ vinf : M → EReal,
      (∀ a, Tendsto (fun n => (v n a : EReal)) atTop (𝓝 (vinf a))) ∧
      Tendsto (fun n => ⨆ a, (v n a : EReal)) atTop (𝓝 (⨆ a, vinf a))  := by
  classical
  set S : M → EReal := fun a => ⨆ m, ((v m a - δ m : ℝ) : EReal) with hS
  have lowS : ∀ a m, ((v m a - δ m : ℝ) : EReal) ≤ S a := fun a m =>
    le_iSup (fun m => ((v m a - δ m : ℝ) : EReal)) m
  have gen : ∀ (u : ℕ → EReal) (T : EReal), (∀ c < T, ∀ᶠ n in Filter.atTop, c < u n) →
      (∀ r : ℝ, T < (r : EReal) → ∀ n, u n ≤ ((r + δ n : ℝ) : EReal)) → Filter.Tendsto u Filter.atTop (nhds T) := by
    intro u T hl hu
    refine tendsto_order.2 ⟨hl, fun c hc => ?_⟩
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hr2
    have hrs : r < s := EReal.coe_lt_coe_iff.1 hs1
    have : ∀ᶠ n in Filter.atTop, δ n < s - r := hδ_lim.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with n hn
    refine lt_of_le_of_lt (hu r hr1 n) (lt_trans ?_ hs2)
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have inc : ∀ a (c : EReal), c < S a → ∀ᶠ n in Filter.atTop, c < (v n a : EReal) := by
    intro a c hc
    obtain ⟨m, hm⟩ := lt_iSup_iff.1 hc
    filter_upwards [Filter.eventually_ge_atTop m] with n hn
    exact lt_of_lt_of_le hm (EReal.coe_le_coe_iff.2 (hinc a n m hn))
  have upp : ∀ a (r : ℝ), S a < (r : EReal) → ∀ n, v n a ≤ r + δ n := by
    intro a r h n
    have := EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt (lowS a n) h)
    linarith
  refine ⟨S, fun a => ?_, ?_⟩
  · refine gen _ _ (inc a) (fun r h n => ?_)
    exact EReal.coe_le_coe_iff.2 (upp a r h n)
  · refine gen _ _ (fun c hc => ?_) (fun r h n => ?_)
    · obtain ⟨a, ha⟩ := lt_iSup_iff.1 hc
      filter_upwards [inc a c ha] with n hn
      exact lt_of_lt_of_le hn (le_iSup (fun a => (v n a : EReal)) a)
    · refine iSup_le (fun a => EReal.coe_le_coe_iff.2 (upp a r ?_ n))
      exact lt_of_le_of_lt (le_iSup S a) h


end BauerleRiederMDP.LQ.Supplement

