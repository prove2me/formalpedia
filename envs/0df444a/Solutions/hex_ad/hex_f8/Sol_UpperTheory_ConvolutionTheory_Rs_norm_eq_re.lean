-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Rs.norm_eq_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:15:24.337285+00:00
-- url     : https://prove2.me/submissions/8606d597-cd0c-407e-ac1a-e681bb64c3c3

import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
import Definitions.hex_ef.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_NeZeroOne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_c5.hex_93.Thm_P2M_PositivityTheory_RgJS_DirichletSeriesUnbounded__cc_nonneg_31edcbb41409
import Theorems.hex_63.hex_05.Thm_P2M_PositivityTheory_RgJS_DirichletSeriesUnbounded__sum_lterm_af7624365c87
import Theorems.hex_c8.hex_eb.Thm_PositivityTheory_RgJS_Common0Aux_cc_nonneg
import Theorems.hex_8e.hex_de.Thm_PositivityTheory_RgJS_Common0Aux_sum_lterm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_95.hex_5d.Thm_UpperTheory_ConvolutionTheory_Rs_conv1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Rs
open PositivityTheory.RgJS
variable {W X : Type} {q : W → ℕ} {d : X → ℕ} {A : ∀ x, W → Fin (d x) → ℂ}
namespace UpperTheory.ConvolutionTheory.Rs
theorem _root_.solution (hS : Sys q X d A) {ι : Type} [Fintype ι] (x : ι → X) (σ : ℝ) (hσ : 1 < σ) :
    ‖∑ i, ∑ j, ∑' p, lterm q (A (x i)) (A (x j)) σ p‖ = (∑ i, ∑ j, ∑' p, lterm q (A (x i)) (A (x j)) σ p).re := by
  have hq : ∀ w, (0 : ℝ) < q w := fun w => by
    have := hS.primes.two w
    exact_mod_cast (by omega : 0 < q w)
  have hs : ∀ i j, Summable fun p => lterm q (A (x i)) (A (x j)) σ p := fun i j =>
    ((conv1 W q X d A hS (x i) (x j)).1 σ hσ).of_norm
  have e : ∑ i, ∑ j, ∑' p, lterm q (A (x i)) (A (x j)) σ p =
      ((∑' p, DirichletSeriesUnbounded₂.cc A x p * Real.exp (-(DirichletSeriesUnbounded₂.ll q p * σ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    simp_rw [← DirichletSeriesUnbounded₂.sum_lterm q A x hq σ]
    rw [Summable.tsum_finsetSum fun i _ => summable_sum (s := Finset.univ) fun j _ => hs i j]
    exact Finset.sum_congr rfl fun i _ => (Summable.tsum_finsetSum fun j _ => hs i j).symm
  rw [e, Complex.norm_real, Complex.ofReal_re,
    Real.norm_of_nonneg (tsum_nonneg fun p => mul_nonneg (DirichletSeriesUnbounded₂.cc_nonneg A x p) (Real.exp_pos _).le)]
end UpperTheory.ConvolutionTheory.Rs
