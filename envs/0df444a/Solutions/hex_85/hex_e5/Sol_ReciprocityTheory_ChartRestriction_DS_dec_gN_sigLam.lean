-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dec_gN_sigLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:46:14.142583+00:00
-- url     : https://prove2.me/submissions/ed0c9bfe-0118-4332-8be2-ef7d7dec87ae

import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_da.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroDecay
import Theorems.hex_74.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_sigZeroDecay_one_le_hs
import Theorems.hex_64.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_sigZeroDecay_real
import Theorems.hex_68.hex_71.Thm_ReciprocityTheory_ChartRestriction_DS_S7_hs_exp_leVG
import Theorems.hex_bb.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_hs_kmulVG
import Theorems.hex_23.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_S7_hs_nonnegVG
import Theorems.hex_78.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_S7_polar_exists
import Theorems.hex_f9.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_dec_sigLam
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) {h : ℝ} (hq : 1 ≤ S7.q0 ε)
    (hdec : ∀ (k : S7.KG ε) (X : Matrix (Fin n) (Fin n) ℂ), inP ε X →
      ‖Ψ (S7.toMK k * NormedSpace.exp X)‖ ≤
        Real.exp (-(h / 8) * min (S7.hs X) (Real.sqrt (S7.hs X) / Real.sqrt (2 * S7.q0 ε))))
    (v v' : T.V) :
    ∃ C : ℝ, ∀ g ∈ UJset ε,
      ‖inner ℂ (uniformisationL2 ε Ψ v₀ v') (rreg ε g (uniformisationL2 ε Ψ v₀ v))‖ ≤
        C * Real.sqrt (S7.hs g) ^ (-(h / (8 * Real.sqrt (2 * (S7.q0 ε : ℝ))))) := by

  have hqn : S7.q0 ε ≤ n := by
    unfold S7.q0 pOf
    exact (min_le_left _ _).trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))
  have hn : 0 < n := lt_of_lt_of_le one_pos (hq.trans hqn)
  have hG1 : ∀ g ∈ UJset ε, 1 ≤ Real.sqrt (S7.hs g) := fun g hg =>
    Real.one_le_sqrt.mpr (sigZeroDecay_one_le_hs hg ⟨0, hn⟩)
  set c := Real.sqrt (2 * (S7.q0 ε : ℝ)) with hcdef
  have hc : 1 ≤ c := by
    rw [hcdef, Real.one_le_sqrt]
    have : (1 : ℝ) ≤ S7.q0 ε := by exact_mod_cast hq
    linarith
  rcases le_or_gt h 0 with hh | hh
  ·
    refine ⟨‖uniformisationL2 ε Ψ v₀ v'‖ * ‖uniformisationL2 ε Ψ v₀ v‖, fun g hg => ?_⟩
    have hiso : ‖rreg ε g (uniformisationL2 ε Ψ v₀ v)‖ = ‖uniformisationL2 ε Ψ v₀ v‖ := (rreg_isURepOn ε).2.1 g hg _
    have hpow : 1 ≤ Real.sqrt (S7.hs g) ^ (-(h / (8 * c))) := by
      refine Real.one_le_rpow (hG1 g hg) ?_
      have : h / (8 * c) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hh (by linarith)
      linarith
    calc ‖inner ℂ (uniformisationL2 ε Ψ v₀ v') (rreg ε g (uniformisationL2 ε Ψ v₀ v))‖
        ≤ ‖uniformisationL2 ε Ψ v₀ v'‖ * ‖rreg ε g (uniformisationL2 ε Ψ v₀ v)‖ := norm_inner_le_norm _ _
      _ = ‖uniformisationL2 ε Ψ v₀ v'‖ * ‖uniformisationL2 ε Ψ v₀ v‖ := by rw [hiso]
      _ ≤ ‖uniformisationL2 ε Ψ v₀ v'‖ * ‖uniformisationL2 ε Ψ v₀ v‖ * Real.sqrt (S7.hs g) ^ (-(h / (8 * c))) :=
          le_mul_of_one_le_right (by positivity) hpow
  ·
    refine ⟨‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 * ‖v'‖ * ‖v‖ *
      (Real.exp (h / (8 * c)) * Real.sqrt n ^ (h / (8 * c))), fun g hg => ?_⟩
    obtain ⟨k, X, hX, rfl⟩ := S7.polar_exists hg
    have hd := dec_sigLam hgap hP hv₀ hdec k hX v v'
    set s := Real.sqrt (S7.hs X) with hsdef
    have hsX : S7.hs X = s ^ 2 := (Real.sq_sqrt (S7.hs_nonnegVG X)).symm
    have hN : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hGpos : 0 < Real.sqrt (S7.hs (S7.toMK k * NormedSpace.exp X)) :=
      lt_of_lt_of_le one_pos (hG1 _ hg)
    have hGle : Real.sqrt (S7.hs (S7.toMK k * NormedSpace.exp X)) ≤ Real.sqrt n * Real.exp s := by
      rw [S7.hs_kmulVG]
      have h2 : S7.hs (NormedSpace.exp X) ≤ (Real.sqrt n * Real.exp s) ^ 2 := by
        have e2 : Real.exp s ^ 2 = Real.exp (2 * s) := by
          rw [← Real.exp_nat_mul]; norm_num
        have := S7.hs_exp_leVG X
        rw [← hsdef] at this
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), e2]
        exact this
      calc Real.sqrt (S7.hs (NormedSpace.exp X)) ≤ Real.sqrt ((Real.sqrt n * Real.exp s) ^ 2) :=
            Real.sqrt_le_sqrt h2
        _ = Real.sqrt n * Real.exp s := Real.sqrt_sq (by positivity)
    have hr := sigZeroDecay_real hh hc hN hGpos hGle
    rw [← hsX] at hr
    have hM : 0 ≤ ‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 * ‖v'‖ * ‖v‖ := by positivity
    calc _ ≤ ‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 * ‖v'‖ * ‖v‖ *
          Real.exp (-(h / 8) * min (S7.hs X) (Real.sqrt (S7.hs X) / Real.sqrt (2 * S7.q0 ε))) := hd
      _ ≤ ‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 * ‖v'‖ * ‖v‖ *
          ((Real.exp (h / (8 * c)) * Real.sqrt n ^ (h / (8 * c))) *
            Real.sqrt (S7.hs (S7.toMK k * NormedSpace.exp X)) ^ (-(h / (8 * c)))) :=
          mul_le_mul_of_nonneg_left hr hM
      _ = _ := by ring
end ReciprocityTheory.ChartRestriction.DS
