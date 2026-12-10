-- Prove2me | solution 1 for Mata2024.Bridges.earlyDownwardJumpsDrawdown
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:28:19.691848+00:00
-- url     : https://prove2.me/submissions/d1c0675e-3768-4fcd-85b6-ba9113c5b83b

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (h : ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧
      ∃ l : ℝ, Tendsto (fun s : ℝ≥0 => M.X s ω) (𝓝[<] t) (𝓝 l) ∧ M.X t ω < l) :
    ∀ᵐ ω ∂P, strictBelow (upper M 0 0) 0 ω = 0 := by
  filter_upwards [h,M.levy.cadlag_ae] with ω ho hcad
  let S := LevyExtrema.SBA.runSup (fun t => M.X t ω)
  have hS := Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hcad
    (congrFun M.levy.start_zero ω)
  let T := strictBelow (upper M 0 0) 0 ω
  have H (ε : ℝ≥0) (hε : 0 < ε) : T < (ε : WithTop ℝ≥0) := by
    obtain ⟨t,ht,hte,l,hl,hlt⟩ := ho ε hε
    have hlS : l ≤ S t := by
      haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
      apply le_of_tendsto hl
      have E : ∀ᶠ s in 𝓝[<] t, s ∈ Iio t := self_mem_nhdsWithin
      exact E.mono (fun s hs => (hS.2.1 s).1.trans (hS.1 (mem_Iio.mp hs).le))
    have hUnder : upper M 0 0 t ω < 0 := by
      simp only [upper,sub_self,zero_sub,Kyprianou.Ch03.reflectedSup,neg_lt_zero]
      exact sub_pos.mpr (hlt.trans_le (hlS.trans (le_max_right 0 (S t))))
    have htT : T ≤ (t:WithTop ℝ≥0) := sInf_le ⟨t,hUnder,rfl⟩
    exact htT.trans_lt (WithTop.coe_lt_coe.mpr hte)
  change T = 0
  cases hT : T with
  | top => exact (not_lt_of_ge le_top (hT ▸ H 1 zero_lt_one)).elim
  | coe r =>
    by_cases hr : r = 0
    · simp [hr]
    · exfalso
      exact (lt_irrefl (r:WithTop ℝ≥0)) (hT ▸ H r (pos_iff_ne_zero.mpr hr))
