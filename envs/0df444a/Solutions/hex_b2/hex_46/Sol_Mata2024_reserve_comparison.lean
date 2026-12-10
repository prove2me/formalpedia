-- Prove2me | solution 1 for Mata2024.reserve_comparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T12:45:22.24209+00:00
-- url     : https://prove2.me/submissions/c9e84d56-e4a8-4d8e-8f4c-952d6384919c

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x ε : ℝ) (hb : 0 < b) (hx : 0 ≤ x) (he : 0 ≤ ε) (hxe : x+ε ≤ b) :
  let π := barrier M b x;
    let ρ := barrier M b (x+ε);
    ∀ᵐ ω ∂P,
      Monotone (fun t => ρ.L t ω-π.L t ω) ∧ Monotone (fun t => π.R t ω-ρ.R t ω) ∧
      Antitone (fun t => reserve M (x+ε) ρ t ω-reserve M x π t ω) ∧
      ∀ t, reserve M (x+ε) ρ t ω-reserve M x π t ω ∈ Icc 0 ε ∧
        ρ.L t ω-π.L t ω ∈ Icc 0 ε ∧ π.R t ω-ρ.R t ω ∈ Icc 0 ε := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have H := Noba2021.reserve_perturbation P F N b x ε hb hx he hxe
  dsimp only at H ⊢
  filter_upwards [H] with ω ho
  refine ⟨ho.1,ho.2.1,?_,fun t => ⟨(ho.2.2 t).2.2,(ho.2.2 t).1,(ho.2.2 t).2.1⟩⟩
  intro s t hst
  have A := ho.1 hst
  have B := ho.2.1 hst
  change Noba2021.reserve N (x+ε) (Noba2021.barrier N b (x+ε)) t ω -
    Noba2021.reserve N x (Noba2021.barrier N b x) t ω ≤
    Noba2021.reserve N (x+ε) (Noba2021.barrier N b (x+ε)) s ω -
    Noba2021.reserve N x (Noba2021.barrier N b x) s ω
  simp only [Noba2021.reserve]
  linarith
