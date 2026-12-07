-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.critical_divergence_on_countable_times
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:48:55.880119+00:00
-- url     : https://prove2.me/submissions/1335524d-89a9-46bc-a6a2-c654835d9d14

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_9c.hex_c1.Thm_Kyprianou_Ch10_Grey_critical_conditioned_low_observation_bound
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hT : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsPopulationConditioning Y 0 x C)
    (hS : (⨅ n : ℕ, Y.law x {w | Y.process ((n : Time)+1) w ≠ 0}) = 0)
    (S : Set Time) (hCount : S.Countable) :
    ∀ᵐ w ∂C.tilted, ∀ b : ℕ, ∃ n : ℕ, ∀ t : Time, t ∈ S → (n : Time)+1 ≤ t →
      (b : Mass) < Y.process t w := by
  let r (n : ℕ) : Time := n+1
  let E (b n : ℕ) := ⋃ i : ↥(S ∩ Ici (r n)), {w | Y.process i.1 w ≤ ((b : Time) : Mass)}
  have hBound (b n : ℕ) : C.tilted (E b n) ≤
      (((b : Time) : Mass) / (x : Mass)) * Y.law x {w | Y.process (r n) w ≠ 0} := by
    letI : Countable ↥(S ∩ Ici (r n)) := (hCount.mono inter_subset_left).to_subtype
    exact Kyprianou.Ch10.Grey.critical_conditioned_low_observation_bound
      Y T hM hT x (b : Time) (r n) (by dsimp [r]; positivity) hx C hC
      (Subtype.val : ↥(S ∩ Ici (r n)) → Time) (fun _ _ h => h) (fun i => i.2.2)
  let K (b : ℕ) : Mass := ((b : Time) : Mass) / (x : Mass)
  have hK (b : ℕ) : K b ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.coe_ne_zero.mpr hx.ne')
  have hNull (b : ℕ) : C.tilted (⋂ n, E b n) = 0 := by
    have H : C.tilted (⋂ n, E b n) ≤
        ⨅ n : ℕ, K b * Y.law x {w | Y.process (r n) w ≠ 0} :=
      le_iInf fun n => (measure_mono (iInter_subset (E b) n)).trans (hBound b n)
    rw [← ENNReal.mul_iInf (fun h => False.elim (hK b h))] at H
    change C.tilted (⋂ n, E b n) ≤ K b * (⨅ n : ℕ, Y.law x {w | Y.process ((n : Time)+1) w ≠ 0}) at H
    rw [hS,mul_zero] at H
    exact le_antisymm H zero_le
  have hGood (b : ℕ) : ∀ᵐ w ∂C.tilted, w ∉ ⋂ n, E b n := by
    rw [ae_iff,show {w | ¬ w ∉ ⋂ n, E b n} = ⋂ n, E b n by ext; simp]
    exact hNull b
  filter_upwards [ae_all_iff.mpr hGood] with w hw
  intro b
  obtain ⟨n,hn⟩ : ∃ n, w ∉ E b n := by simpa only [mem_iInter,not_forall] using hw b
  refine ⟨n,fun t ht hr => ?_⟩
  apply lt_of_not_ge
  intro H
  exact hn (mem_iUnion.mpr ⟨⟨t,ht,hr⟩,by simpa using H⟩)
