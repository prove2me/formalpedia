-- Prove2me | solution 1 for Mata2024.Bridges.switchEnvelopeSpecification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:45:21.622918+00:00
-- url     : https://prove2.me/submissions/3d348af6-2a18-4a8c-bf99-ce6d43ea9165

import Theorems.hex_7e.hex_fc.Thm_Mata2024_Bridges_switchEnvelopeIntegrability
import Theorems.hex_ec.hex_bf.Thm_Mata2024_Bridges_switchPathSegmentEnvelope
import Theorems.hex_72.hex_22.Thm_Mata2024_Bridges_finiteUnitEnvelope
import Theorems.hex_36.hex_33.Thm_Mata2024_Bridges_switchDiscountBound
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (i : E) :
    ∃ (a c : ℝ) (B : ℕ → Ω → ℝ≥0∞), 0 < a ∧ (∀ j, a ≤ S.q j ∧ S.q j ≤ c) ∧
      (∀ n, Measurable (B n)) ∧
      (∫⁻ ω, ∑' n, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))*B n ω ∂S.Pmap i) < ⊤ ∧
      (∀ᵐ ω ∂S.Pmap i, Measurable (fun t : ℝ => S.q (S.H t.toNNReal ω)) ∧
        (∀ t, discount S t ω ≤ Real.exp (-a*(t : ℝ))) ∧
        ∀ t u : ℝ≥0, u ≤ t → ENNReal.ofReal (|S.X u ω|) ≤
          ∑' n, if epoch S n ω ≤ t then B n ω else 0) := by
  obtain ⟨a,c,ha,hkBound,hDisc⟩ := Mata2024.Bridges.switchDiscountBound S hS.1
  let G := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
    ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
      (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
  let P := S.Pmap i
  let W (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
  let B (n : ℕ) (ω : Ω) := G (S.hold n ω,S.driver (n,S.state n ω) ω) +
    ENNReal.ofReal (|S.mark (n,S.state n ω,S.state (n+1) ω) ω|)
  let Z (ω : Ω) := ∑' n,W n ω*B n ω
  have H := Mata2024.Bridges.switchEnvelopeIntegrability S hS i a ha
  have hB : ∀ n, Measurable (B n) := H.1
  have hZ : (∫⁻ ω,Z ω ∂P) < ⊤ := H.2
  have hmW (n : ℕ) : Measurable (W n) := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      ((measurable_coe_nnreal_real.comp (Finset.measurable_sum _ fun l _ =>
        (hS.1.2.2.2.1 l).2)).const_mul _))
  have hmZ : Measurable Z := Measurable.tsum (fun n => (hmW n).mul (hB n))
  refine ⟨a,c,B,ha,hkBound,hB,hZ,?_⟩
  have hRaw := hS.1
  obtain ⟨_,_,_,_,_,_,_,_,hCad,_,_,_,_⟩ := hRaw
  filter_upwards [hDisc i,ae_lt_top hmZ hZ.ne,hCad i,
    Mata2024.Bridges.switchEpochBracket S hS.1 i,
    Mata2024.Bridges.switchPathSegmentEnvelope S hS.1 i] with ω hd hfin hDRV hE hSeg
  have hWpos (n : ℕ) : 0 < W n ω := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hfinB (n : ℕ) : B n ω ≠ ⊤ := by
    intro htop
    have hN : W n ω * B n ω ≤ Z ω := ENNReal.le_tsum n
    rw [htop,ENNReal.mul_top (hWpos n).ne'] at hN
    exact hfin.not_ge hN
  let B₀ (n : ℕ) := (B n ω).toReal
  have hB₀ (n : ℕ) : ENNReal.ofReal (B₀ n) = B n ω := ENNReal.ofReal_toReal (hfinB n)
  have hDriver (n : ℕ) (t : ℝ≥0) (ht : t ≤ S.hold n ω) :
      ENNReal.ofReal (|S.driver (n,S.state n ω) ω t|) ≤ G (S.hold n ω,S.driver (n,S.state n ω) ω) :=
    Mata2024.Bridges.finiteUnitEnvelope _ (hDRV n (S.state n ω)).1
      (fun s => ((hDRV n (S.state n ω)).2 s).1) _ _ ht
  have hMagnitude (t u : ℝ≥0) (hut : u ≤ t) : |S.X u ω| ≤ ∑ n ∈ Finset.range (segmentIndex S t ω+1), B₀ n := by
    apply hSeg B₀ (fun _ => ENNReal.toReal_nonneg) _ _ t u hut
    · intro n u hu
      have h : ENNReal.ofReal (|S.driver (n,S.state n ω) ω u|) ≤ B n ω :=
        (hDriver n u hu).trans le_self_add
      simpa [B₀,abs_nonneg] using ENNReal.toReal_mono (hfinB n) h
    · intro n
      have h : ENNReal.ofReal (|S.driver (n,S.state n ω) ω (S.hold n ω)|+
              |S.mark (n,S.state n ω,S.state (n+1) ω) ω|) ≤ B n ω := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact add_le_add (hDriver n _ le_rfl) le_rfl
      simpa [B₀,ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _))] using
        ENNReal.toReal_mono (hfinB n) h
  refine ⟨hd.1,fun t => (hd.2 t).2,?_⟩
  intro t u hut
  have H := ENNReal.ofReal_le_ofReal (hMagnitude t u hut)
  change _ ≤ ∑' n, if epoch S n ω ≤ t then B n ω else 0
  apply H.trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  change (∑ n ∈ Finset.range (segmentIndex S t ω+1), ENNReal.ofReal (B₀ n)) ≤ _
  simp only [hB₀]
  let F (n : ℕ) := if epoch S n ω ≤ t then B n ω else 0
  have hIn (n : ℕ) (hn : n ∈ Finset.range (segmentIndex S t ω+1)) :
      B n ω = F n := by
    have hp₀ := (hE.2.2.2.2 t (segmentIndex S t ω)).mp rfl
    have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hτ : epoch S n ω ≤ t := (hE.1.monotone hn').trans hp₀.1
    simp [F,hτ]
  rw [Finset.sum_congr rfl hIn]
  exact ENNReal.sum_le_tsum _
