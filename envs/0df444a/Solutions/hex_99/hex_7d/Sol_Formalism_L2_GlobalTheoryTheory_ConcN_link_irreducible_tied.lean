-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.link_irreducible_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:46:44.557822+00:00
-- url     : https://prove2.me/submissions/a1a15919-dcb2-402e-87e3-32754f95fbfa

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_07.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_numbers_dominant_large
import Theorems.hex_4a.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_weight_numbers_bound
import Theorems.hex_8e.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_epsilon_bound_large_x
import Theorems.hex_a7.hex_73.Thm_Formalism_BasicNotions_D7_RRFull_D_eq
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution : IrreducibleOfCompatibleForms := by
  intro hSF hBRU hV7 eps Cs c he he1 hc Fm k _ HH _ _ _ e₁ e₂ hT
  obtain ⟨x0, hx0⟩ := hT
  have hez : 0 < Fm.ez := div_pos he (lt_of_lt_of_le one_pos Fm.one_le_J)
  have hez1 : Fm.ez ≤ 1 := (div_le_self he.le Fm.one_le_J).trans he1
  have hev := ((numbers_dominant_large hV7 (3 * Cs + 3) Fm.ez hez).and (weight_numbers_bound Fm.ez Cs hez hez1)).and (epsilon_bound_large_x c hc)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max x0 x1, fun x hx i => ?_⟩
  obtain ⟨hS, hC⟩ := hx0 x (le_trans (le_max_left _ _) hx) i
  obtain ⟨⟨hnum, hw⟩, heps⟩ := hx1 x (le_trans (le_max_right _ _) hx)
  obtain ⟨h1, h2, h12, hall, hbad, PP₁, PP₂, Dstar, h0, hlt, hD, hP1, hP1W, hP2, hP2W, hA, hc1, hc2⟩ := hC
  have hU := hBRU k (HH x i) (e₁ x i) (e₂ x i) h1 h2 h12
  have hsh := hSF _ _ _ PP₁ PP₂ _ _ (Module.finrank k (HH x i) : ℝ) Dstar
    (Module.finrank k (LinearMap.range (e₁ x i + e₂ x i - e₁ x i ∘ₗ e₂ x i)) : ℝ) h0 hlt hD hP1 hP1W hP2 hP2W hA
    hc1 hc2 (by exact_mod_cast hU)
  have hN : NumbersAt x Fm.ez (epsC c (Fm.D x i).R.r (Fm.D x i).R.f) (3 * Cs + 3)
      (Wg (Fm.D x i).R.f (Fm.D x i).R.m (Fm.D x i).R.r ((Fm.D x i).host.g 0) (Fm.D x i).host.q (Fm.D x i).host.d)
      (Wg (Fm.D x i).R.f (Fm.D x i).R.m (Fm.D x i).R.r ((Fm.D x i).host.g 1) (Fm.D x i).host.q (Fm.D x i).host.d) :=
    ⟨(Real.exp_pos _).le, heps _ _ (hS 0).2.2.2.2.1 (hS 0).2.1, hw _ _ _ _ _ _ (hS 0), hw _ _ _ _ _ _ (hS 1)⟩
  have hle := hnum _ _ _ hN
  set b : ℝ := (Module.finrank k (LinearMap.range (e₁ x i + e₂ x i - e₁ x i ∘ₗ e₂ x i)) : ℝ) with hb
  set A : ℝ := (Module.finrank k (HH x i) : ℝ) with hAdef
  have hApos : 0 < A := by
    have := (abs_sub_le_iff.1 hA).2
    nlinarith
  have hbE : b ≤ LChain6.E7 x Fm.ez * A := by
    have := hsh.trans hle
    rwa [div_le_iff₀ hApos] at this
  have hb0 : 0 ≤ b := by positivity
  have hDeq := (Fm.D x i).what₂.D_eq
  have hAll : ((Fm.D x i).what₂.Dall : ℝ) = A := by rw [hAdef, hall]
  have hSum : ((Fm.D x i).what₂.Drows : ℝ) + b = A := by
    rw [hb, ← hAll]; exact_mod_cast hbad
  rw [hAll] at hDeq
  have hdel : (Fm.D x i).what₂.delp * A = b := by linarith
  refine ⟨?_, ?_⟩
  · show 0 ≤ (Fm.D x i).what₂.delp
    by_contra hneg
    push Not at hneg
    have : (Fm.D x i).what₂.delp * A < 0 := mul_neg_of_neg_of_pos hneg hApos
    linarith
  · have : (Fm.D x i).what₂.delp * A ≤ LChain6.E7 x Fm.ez * A := by rw [hdel]; exact hbE
    exact le_of_mul_le_mul_right this hApos
end Formalism.L2.GlobalTheoryTheory.ConcN
