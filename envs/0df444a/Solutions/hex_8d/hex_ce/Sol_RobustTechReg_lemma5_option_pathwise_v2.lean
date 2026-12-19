-- Prove2me | solution 1 for RobustTechReg.lemma5_option_pathwise_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:56:39.228412+00:00
-- url     : https://prove2.me/submissions/68cc68de-b914-4ea2-aba5-8ef84bb57718

import Theorems.hex_c2.hex_04.Thm_RobustTechReg_lemma5_option_finite_v2
import Theorems.hex_cd.hex_a6.Thm_RobustTechReg_lemma5_option_pathwise_infinite_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by
  by_cases hfin : L.carrier.Finite
  · haveI : Finite L.Lvl := hfin.to_subtype
    haveI : Countable L.Lvl := Finite.to_countable
    refine ae_all_iff.2 fun l => ?_
    -- the constant level `l ∧ ℓ̄` is a `G`-stopping level below `ℓ̄`
    have hst : IsStopLevel S.G (fun ω => min l (ℓbar ω)) := by
      have h1 : IsStoppingTime S.G (fun _ : Ω => ((l : L.Lvl) : WithTop L.Lvl)) :=
        isStoppingTime_const S.G _
      have h2 : IsStoppingTime S.G (fun ω => ((ℓbar ω : L.Lvl) : WithTop L.Lvl)) := hℓbar.1.1
      have e : (fun ω => (((min l (ℓbar ω) : L.Lvl)) : WithTop L.Lvl)) =
          fun ω => min ((l : L.Lvl) : WithTop L.Lvl) ((ℓbar ω : L.Lvl) : WithTop L.Lvl) := by
        funext ω; exact WithTop.coe_min _ _
      unfold IsStopLevel
      rw [e]
      exact h1.min h2
    have h := lemma5_option_finite_v2 S ℓbar hℓbar huniq hfin hp0 hp1 φ hφ hninf hnt
      (fun ω => min l (ℓbar ω)) hst (Filter.Eventually.of_forall fun ω => min_le_right _ _)
    filter_upwards [h] with ω hω hl
    rwa [min_eq_left hl] at hω
  · exact lemma5_option_pathwise_infinite_v2 S ℓbar hℓbar huniq hfin hp0 hp1 φ hφ hninf hnt
