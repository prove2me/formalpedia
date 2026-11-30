-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.famR_of_inR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:11:06.748416+00:00
-- url     : https://prove2.me/submissions/d3766baa-18eb-4b00-a33b-7ab661d66af7

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Theorems.hex_69.hex_fc.Thm_GlobalTheory_Mean4O_InterpFam_LvBd_mono
import Theorems.hex_55.hex_27.Thm_GlobalTheory_Mean4O_InterpFam_exists_lvBd_lin
import Theorems.hex_c0.hex_24.Thm_GlobalTheory_Mean4O_InterpFam_one_le_log
import Theorems.hex_7a.hex_a9.Thm_GlobalTheory_Mean4O_InterpFam_comb_one
import Theorems.hex_b8.hex_d2.Thm_GlobalTheory_Mean4O_InterpFam_th_linear
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono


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
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
namespace GlobalTheory.Mean4O.InterpFam
theorem _root_.solution (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y) (c : Y.Comp)
    (ha : ∀ σ, IsPsh ((T.M c).A σ) ((T.F c).a σ)) (hS : (T.F c).Size) (hR : (T.F c).InR Y.j) :
    (T.F c).FamR Y.j := by
  intro Λ
  obtain ⟨-, -, -, C₁, hC₁⟩ := hS
  have hmul : ∀ (C : ℝ) (u : Wt Y), ‖u‖ ≤ Λ → C * ‖u‖ ≤ |C| * |Λ| := fun C u hu =>
    mul_le_mul (le_abs_self C) (hu.trans (le_abs_self Λ)) (norm_nonneg _) (abs_nonneg _)
  have h2 : ∀ R : ℝ, Real.exp 2 ≤ R → 2 ≤ R := fun R h => by linarith [Real.add_one_le_exp 2]
  have key : ∀ σ, ∃ K₁ : ℝ, ∀ K, K₁ ≤ K → ∀ u : Wt Y, DomL Y.j u → ‖u‖ ≤ Λ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ R : ℝ,
      Real.exp 2 ≤ R → ((T.M c).A σ).Smooth ((T.F c).phR R u σ) ∧
      Comb ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) ((T.M c).Om σ) K ((T.F c).form u s ((T.F c).phR R u) σ) ∧
      ∀ x, x ∉ (T.M c).Z σ → |(T.F c).phR R u σ x| ≤ K * Real.log ((T.M c).r σ x) ∧
        ((T.M c).r σ x ≤ Real.sqrt R → |(T.F c).phR R u σ x - (T.F c).ph u σ x| ≤ K / R) := by
    intro σ
    obtain ⟨b, p, hb, C₂, hC₂⟩ := hR σ
    have hbd := (T.M c).bd σ
    obtain ⟨K₀, hK₀, hth⟩ := exists_lvBd_lin hbd.2.2.1 hbd.2.2.2.1 (fun u => (T.F c).th u σ)
      (fun u => T.th_pot c u σ) (th_linear T c σ)
    obtain ⟨K₁, hK₁⟩ := comb_one hbd (T.a_pot c σ) (ha σ) hb (|Λ| * K₀) (|C₁| * |Λ|) (|C₂| * |Λ|)
      (by positivity) (by positivity) (by positivity)
    refine ⟨max K₁ (max (|C₁| * |Λ|) (|C₂| * |Λ|)), fun K hK u hu hΛ s hs R hR' => ?_⟩
    obtain ⟨hKa, hK'⟩ := max_le_iff.1 hK
    obtain ⟨hKb, hKc⟩ := max_le_iff.1 hK'
    obtain ⟨hsm, hps, hx⟩ := hC₂ u R (h2 R hR')
    have hlog := fun x (hx : x ∉ (T.M c).Z σ) => zero_le_one.trans (one_le_log hbd.2.2.2.2.2.1 hx)
    have hg : ∀ x, x ∉ (T.M c).Z σ → |(T.F c).phR R u σ x| ≤ |C₁| * |Λ| * Real.log ((T.M c).r σ x) := fun x hx =>
      ((hC₁ u σ x hx).2 R (h2 R hR')).trans (mul_le_mul_of_nonneg_right (hmul C₁ u hΛ) (hlog x hx))
    refine ⟨hsm, hK₁ K hKa _ _ _ (T.th_pot c u σ) ((hth u).mono hbd.2.2.2.1
      (mul_le_mul_of_nonneg_right (hΛ.trans (le_abs_self Λ)) hK₀)) hsm hg (hmul C₂ u hΛ) (hps hu) s hs,
      fun x hxZ => ⟨(hg x hxZ).trans (mul_le_mul_of_nonneg_right hKb (hlog x hxZ)), fun h => ?_⟩⟩
    exact ((hx x hxZ).2 h).trans
      (div_le_div_of_nonneg_right ((hmul C₂ u hΛ).trans hKc) (by linarith [h2 R hR']))
  choose K₁ hK₁ using key
  refine ⟨∑ σ, |K₁ σ|, fun u hu hΛ s hs R hR' σ => hK₁ σ _ ?_ u hu hΛ s hs R hR'⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (K₁ i)) (Finset.mem_univ σ))
end GlobalTheory.Mean4O.InterpFam
