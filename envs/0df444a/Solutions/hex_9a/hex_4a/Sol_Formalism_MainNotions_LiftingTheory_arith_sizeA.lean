-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.arith_sizeA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:41.043515+00:00
-- url     : https://prove2.me/submissions/cf2b4155-d19e-4552-bbd2-b90583d9827c

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_67.hex_bd.Thm_Formalism_MainNotions_LiftingTheory_arith_ePA_eq
import Theorems.hex_f0.hex_ec.Thm_Formalism_MainNotions_LiftingTheory_arith_eWA_mono
import Theorems.hex_fe.hex_ce.Thm_Formalism_RepresentationBoundsCohomology_N2_lifting_size_bounds_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) (M h H : ℕ) (jumps : Finset ℤ)
    (hM : M ≤ H) (hh : h ≤ H) (hj : ∀ a ∈ jumps, -(M : ℤ) ≤ a ∧ a ≤ h) :
    (ePA l M H jumps : ℝ) ≤ 23 * (1 + (H : ℝ) / l + (1 + Real.logb l ((H : ℝ) + 1))) := by
  have hp : l.Prime := Fact.out
  have hl3 : 3 ≤ l := by
    have := hp.two_le
    omega
  have hl3' : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
  have hS := Formalism.RepresentationBoundsCohomology.N2.lifting_size_bounds_all.2.2.2.2.2 l hl M h (2 * H) jumps (by omega) hj
  have hmono : eWA l H ≤ eWA l (2 * H) := arith_eWA_mono l hp.two_le (by omega)
  have hle : ePA l M H jumps ≤
      2 * Formalism.RepresentationBoundsCohomology.N2.eWA l (2 * H) + Formalism.RepresentationBoundsCohomology.N2.eUA l M (Formalism.RepresentationBoundsCohomology.N2.JSet jumps M) := by
    rw [arith_ePA_eq]
    have : Formalism.RepresentationBoundsCohomology.N2.eWA l H ≤ Formalism.RepresentationBoundsCohomology.N2.eWA l (2 * H) := hmono
    omega
  have hle' : (ePA l M H jumps : ℝ) ≤
      ((2 * Formalism.RepresentationBoundsCohomology.N2.eWA l (2 * H) + Formalism.RepresentationBoundsCohomology.N2.eUA l M (Formalism.RepresentationBoundsCohomology.N2.JSet jumps M) : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hcast : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
  rw [hcast] at hS

  have h1 : 15 / 2 * (2 * (H : ℝ)) / ((l : ℝ) - 1) ≤ 45 / 2 * ((H : ℝ) / l) := by
    rw [div_le_iff₀ (by linarith)]
    have hl0 : (l : ℝ) ≠ 0 := by positivity
    have : 45 / 2 * ((H : ℝ) / l) * ((l : ℝ) - 1) = 45 / 2 * (H : ℝ) - 45 / 2 * ((H : ℝ) / l) := by
      field_simp
    rw [this]
    have h3 : (H : ℝ) / l ≤ (H : ℝ) / 3 := div_le_div_of_nonneg_left hH0 (by norm_num) hl3'
    linarith

  have h2 : Real.logb l (2 * (H : ℝ) + 1) ≤ 1 + Real.logb l ((H : ℝ) + 1) := by
    have hl1 : (1 : ℝ) < (l : ℝ) := by linarith
    have hprod : Real.logb l ((l : ℝ) * ((H : ℝ) + 1)) = 1 + Real.logb l ((H : ℝ) + 1) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_self_eq_one hl1]
    rw [← hprod]
    apply Real.logb_le_logb_of_le hl1 (by linarith)
    nlinarith
  have h4 : 0 ≤ Real.logb l ((H : ℝ) + 1) :=
    Real.logb_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ (H : ℝ) / l := by positivity
  linarith
end Formalism.MainNotions.LiftingTheory
