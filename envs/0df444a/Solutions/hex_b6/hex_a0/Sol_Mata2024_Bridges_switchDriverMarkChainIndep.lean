-- Prove2me | solution 1 for Mata2024.Bridges.switchDriverMarkChainIndep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:35:11.749022+00:00
-- url     : https://prove2.me/submissions/6de75d11-aae5-4aab-b8c0-e04b6cb96b4b

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j k : E) (n : ℕ) :
    let H := fun ω => (fun l => S.state l ω, fun l => S.hold l ω)
    Measurable H ∧ IndepFun (S.driver (n,j)) H (S.Pmap i) ∧
      IndepFun (S.mark (n,j,k)) H (S.Pmap i) := by
  let H := fun ω => (fun l => S.state l ω, fun l => S.hold l ω)
  let A := fun ω => (fun a => S.driver a ω, fun a => S.mark a ω)
  obtain ⟨_,_,_,hSH,_,_,_,_,_,_,_,hInd,_⟩ := hS
  have HI : IndepFun A H (S.Pmap i) := (hInd i).2.2.2
  have hmH : Measurable H :=
    (measurable_pi_lambda _ (fun n => (hSH n).1)).prodMk
      (measurable_pi_lambda _ (fun n => (hSH n).2))
  refine ⟨hmH,?_,?_⟩
  · have hm : Measurable (fun z : (ℕ×E → (ℝ≥0 → ℝ)) × (ℕ×E×E → ℝ) => z.1 (n,j)) :=
      (measurable_pi_apply _).comp measurable_fst
    exact HI.comp hm measurable_id
  · have hm : Measurable (fun z : (ℕ×E → (ℝ≥0 → ℝ)) × (ℕ×E×E → ℝ) => z.2 (n,j,k)) :=
      (measurable_pi_apply _).comp measurable_snd
    exact HI.comp hm measurable_id
