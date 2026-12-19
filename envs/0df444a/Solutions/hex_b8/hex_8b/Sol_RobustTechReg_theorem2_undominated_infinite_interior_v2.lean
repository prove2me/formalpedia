-- Prove2me | solution 1 for RobustTechReg.theorem2_undominated_infinite_interior_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:18:14.33932+00:00
-- url     : https://prove2.me/submissions/7313e99a-fcea-4ac2-aff7-371ee3e65fcf

import Theorems.hex_53.hex_b9.Thm_RobustTechReg_theorem2_undominated_infinite_noinf_v2
import Theorems.hex_be.hex_3c.Thm_RobustTechReg_theorem2_undominated_infinite_infsubsidy_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω}
    {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hinf : ¬ L.carrier.Finite) (hp : 0 < M.prior ∧ M.prior < 1) :
    Undominated_v2 S (sandbox ℓbar) := by
  rintro ⟨φ, hφ, hdom⟩
  by_cases hn : NoInfSubsidy S φ
  · exact theorem2_undominated_infinite_noinf_v2 S ℓbar hℓbar huniq hinf hp.1 hp.2 ⟨φ, hφ, hn, hdom⟩
  · exact theorem2_undominated_infinite_infsubsidy_v2 S ℓbar hℓbar huniq hinf hp.1 hp.2
      ⟨φ, hφ, hn, hdom⟩
