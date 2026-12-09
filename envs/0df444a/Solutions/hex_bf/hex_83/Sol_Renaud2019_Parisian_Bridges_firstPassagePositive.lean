-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.firstPassagePositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:51:30.111536+00:00
-- url     : https://prove2.me/submissions/85aaa57d-e981-42f0-8dc1-ad7c89d10aef

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_0d.hex_a3.Thm_AvramDividend_Classical_levy_positive_root_exact_strict_upcrossing_discount

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r : ℝ) (hr : 0 < r) :
    IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = r} (phi L r) ∧
    ∀ x b : ℝ, x < b →
      (∫⁻ ω, finiteDiscount r (firstUp L x b ω) ∂P) =
        ENNReal.ofReal (Real.exp (-phi L r*(b-x))) := by
  have hn : Noba2018.Periodic.RiskModel L := by
    refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
    exact le_rfl
  obtain ⟨hφ, hroot, _⟩ :=
    Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hn r hr
  change 0 < phi L r at hφ
  refine ⟨hroot, fun x b hxb => ?_⟩
  have h := levy_positive_root_exact_strict_upcrossing_discount L r hr
    (phi L r) hφ hroot.1.2 (b-x) (sub_pos.mpr hxb)
  simp only [neg_mul] at h ⊢
  rw [← h]
  apply lintegral_congr
  intro ω
  rw [firstUp, if_pos hxb.le, finiteDiscount]
  split <;> rename_i hh
  · simp [hh]
  · have hh' : twoSidedExitUpTimeCorrected L (b-x) ω < ⊤ := lt_top_iff_ne_top.mpr hh
    simp [hh', neg_mul]
