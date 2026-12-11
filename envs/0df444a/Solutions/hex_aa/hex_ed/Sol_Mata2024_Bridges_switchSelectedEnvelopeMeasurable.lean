-- Prove2me | solution 1 for Mata2024.Bridges.switchSelectedEnvelopeMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:49:55.33059+00:00
-- url     : https://prove2.me/submissions/a8547641-4bd4-42a1-a29f-10da89e7e3d0

import Theorems.hex_56.hex_9c.Thm_Mata2024_Bridges_measurableFiniteUnitEnvelope
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (n : ℕ) :
    let G := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
      ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
        (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
    Measurable (fun ω => G (S.hold n ω,S.driver (n,S.state n ω) ω) +
      ENNReal.ofReal (|S.mark (n,S.state n ω,S.state (n+1) ω) ω|)) := by
  dsimp only
  let G := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
    ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
      (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
  let Z (ω : Ω) := (S.state n ω,S.state (n+1) ω)
  let D (e : E×E) (ω : Ω) := G (S.hold n ω,S.driver (n,e.1) ω) +
    ENNReal.ofReal (|S.mark (n,e.1,e.2) ω|)
  let U (e : E×E) : Set Ω := {ω | S.state n ω = e.1 ∧ S.state (n+1) ω = e.2}
  have hg : Measurable G := Mata2024.Bridges.measurableFiniteUnitEnvelope
  have hmD (e : E×E) : Measurable (D e) := by
    have hg' : Measurable (fun ω => G (S.hold n ω,S.driver (n,e.1) ω)) :=
      hg.comp ((hS.2.2.2.1 n).2.prodMk (hS.2.2.2.2.1 n e.1))
    have hj : Measurable (fun ω => ENNReal.ofReal (|S.mark (n,e.1,e.2) ω|)) :=
      ENNReal.measurable_ofReal.comp ((hS.2.2.2.2.2.1 n e.1 e.2).abs)
    exact hg'.add hj
  have hmU (e : E×E) : MeasurableSet (U e) :=
    ((hS.2.1 {e.1}).preimage (hS.2.2.2.1 n).1).inter
      ((hS.2.1 {e.2}).preimage (hS.2.2.2.1 (n+1)).1)
  have he : (fun ω => D (Z ω) ω) = fun ω => ∑ e : E×E, (U e).indicator (D e) ω := by
    funext ω
    rw [Finset.sum_eq_single (Z ω)]
    · have h : ω ∈ U (Z ω) := ⟨rfl,rfl⟩
      exact (Set.indicator_of_mem h _).symm
    · intro e _ he
      apply Set.indicator_of_notMem
      intro h
      have hh : S.state n ω = e.1 ∧ S.state (n+1) ω = e.2 := h
      exact he (Prod.ext hh.1.symm hh.2.symm)
    · simp
  change Measurable (fun ω => D (Z ω) ω)
  rw [he]
  exact Finset.measurable_sum _ fun e _ => (hmD e).indicator (hmU e)
