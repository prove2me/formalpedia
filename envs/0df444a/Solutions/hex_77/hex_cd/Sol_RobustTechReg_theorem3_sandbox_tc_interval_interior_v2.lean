-- Prove2me | solution 1 for RobustTechReg.theorem3_sandbox_tc_interval_interior_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:02:43.242117+00:00
-- url     : https://prove2.me/submissions/1d0e1d58-6aaa-4314-b7bd-6ee2380b31ce

import Theorems.hex_04.hex_c3.Thm_RobustTechReg_theorem3_sandbox_tc_finite_v2
import Theorems.hex_c6.hex_cd.Thm_RobustTechReg_theorem3_stop_case_interval_v2
import Theorems.hex_c9.hex_79.Thm_RobustTechReg_theorem3_cont_case_interval_v2
import Theorems.hex_6f.hex_76.Thm_RobustTechReg_theorem3_cont_case_top_interval_v2
import Theorems.hex_8e.hex_8a.Thm_RobustTechReg_theorem3_stop_case_infsubsidy_interval_v2
import Theorems.hex_cc.hex_fe.Thm_RobustTechReg_theorem3_cont_case_infsubsidy_interval_v2

set_option autoImplicit false

open MeasureTheory

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω}
    {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (a b : ℝ) (hab : a ≤ b) (hL : L.carrier = Set.Icc a b)
    (hp : 0 < M.prior ∧ M.prior < 1) :
    TimeConsistent_v2 S (sandbox ℓbar) := by
  by_cases hfin : L.carrier.Finite
  · exact theorem3_sandbox_tc_finite_v2 S ℓbar hℓbar huniq hfin
  obtain ⟨hp0, hp1⟩ := hp
  intro h hh
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, hwp, hd⟩
    by_cases hninf : NoInfSubsidy S φ
    · exact theorem3_stop_case_interval_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf hd
    · exact theorem3_stop_case_infsubsidy_interval_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp
        hninf hd
  · rintro ⟨φ, hφ, hwp, hd⟩
    by_cases hninf : NoInfSubsidy S φ
    · by_cases hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} = 0
      · exact theorem3_cont_case_top_interval_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp
          hninf hnt hd
      · exact theorem3_cont_case_interval_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf
          hnt hd
    · exact theorem3_cont_case_infsubsidy_interval_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp
        hninf hd
