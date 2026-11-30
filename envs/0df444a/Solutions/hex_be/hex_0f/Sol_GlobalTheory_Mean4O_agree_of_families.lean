-- Prove2me | solution 1 for GlobalTheory.Mean4O.agree_of_families
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:38:06.465254+00:00
-- url     : https://prove2.me/submissions/7f405ead-8973-4047-a2cf-efb1a6a1a904

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_5d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinearStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_de.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormulaStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
import Theorems.hex_fa.hex_09.Thm_GlobalTheory_Mean4O_AgreePf_first_chern_form_levi_sum
import Theorems.hex_7b.hex_fd.Thm_GlobalTheory_Mean4O_AgreePf_key
import Theorems.hex_35.hex_6c.Thm_GlobalTheory_Mean4O_AgreePf_norm_le_supAbs
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory.Mean4O.AgreePf
namespace GlobalTheory.Mean4O
theorem _root_.solution (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y) (A : SlopeTestRemainingChoices Y)
    (hR : ∀ c, (T.F c).FamR Y.j) (hS : ∀ c, (T.F c).FamS) (hP : TiePs T A) (hM : TieM T A) : Agree A := by
  intro Λ
  choose s₀ hs₀ C hC using fun c => key (T.M c) (T.F c) Y.j (hR c) (hS c) (Λ + ‖A.dir‖)
  obtain ⟨t, ht, ht1, hts⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ c, t ≤ s₀ c := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c, t ≤ s₀ c :=
      Filter.eventually_all.2 fun c => nhdsWithin_le_nhds (ge_mem_nhds (hs₀ c))
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 := nhdsWithin_le_nhds (ge_mem_nhds one_pos)
    obtain ⟨t, h⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨t, h.2.2, h.2.1, h.1⟩
  refine ⟨t, ht, ∑ c, |C c|, fun B hB u s hu hΛ hs hst hd c => ?_⟩
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn : ‖A.sh u s‖ ≤ Λ + ‖A.dir‖ := by
    have : A.sh u s = u - (s : ℝ) • A.dir := rfl
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_le_supAbs Y u).trans hΛ) ?_)
    rw [norm_smul, Real.norm_of_nonneg hs'.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hst.trans ht1)
  have hk := fun c => hC c (T.K B c) (T.L B c (A.sh u s) + (s : ℝ) • T.a B c) (A.sh u s) s hd hn hs'
    (hst.trans (hts c)) (fun g hg σ => first_chern_form_levi_sum T B c _ _ g hg σ)
  rw [((hM B hB u s hu hs).2 hd fun c => (hk c).1).1 c]
  have hlim := ((tendsto_const_nhds (x := (T.K B c).top (T.L B c (A.sh u s) + (s : ℝ) • T.a B c +
    (T.K B c).ar ((T.F c).phS (A.sh u s) s)))).sub ((hP B hB c).2 (A.sh u s) s)).abs
  have hb := le_of_tendsto hlim (b := C c * s) (by
    filter_upwards [eventually_ge_atTop (Real.exp 2), eventually_ge_atTop ((((s : ℝ) ^ 2)⁻¹) ^ 2)] with R h1 h2
    exact (hk c).2 R h1 h2)
  refine hb.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) hs'.le)
  exact Finset.single_le_sum (f := fun c => |C c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
end GlobalTheory.Mean4O
