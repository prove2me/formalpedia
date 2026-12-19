-- Prove2me | solution 1 for RobustTechReg.proposition1_necessity_finite_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:14:01.673588+00:00
-- url     : https://prove2.me/submissions/e49cacf6-96bf-4f5e-a52a-04aa521055fb

import Theorems.hex_e6.hex_4d.Thm_RobustTechReg_corollary1_finite_v2
import Theorems.hex_c2.hex_04.Thm_RobustTechReg_lemma5_option_finite_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω}
    {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top) :
    IsLimitWithOption S φ ℓbar := by
  refine ⟨fun s _ => ?_, fun s hs hle =>
    lemma5_option_finite_v2 S ℓbar hℓbar huniq hfin hp0 hp1 φ hφ hninf hnt s hs hle⟩
  filter_upwards [(corollary1_finite_v2 S ℓbar hℓbar huniq hfin hp0 hp1 φ hφ hninf).1]
    with ω h hlt
  exact h _ hlt
