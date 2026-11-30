-- Prove2me | solution 1 for GlobalTheory.Cyc.TwistLift.isCyc_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:07:05.761019+00:00
-- url     : https://prove2.me/submissions/106690c5-996c-4c14-93c1-390780fe5faf

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GalExtCContinuous
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Theorems.hex_16.hex_4f.Thm_GlobalTheory_Cyc_exists_primRoot_pow
import Theorems.hex_f8.hex_a7.Thm_GlobalTheory_Cyc_exists_zpow_neg_lt
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_Cyc_padic_norm_sub_le_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open ReciprocityTheory.Gal Filter Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TwistLift
theorem _root_.solution {χ χ' : GQ l →* ℚ_[l]ˣ} (h : IsCyc χ) (h' : IsCyc χ') : χ = χ' := by
  ext g
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  by_contra hne
  obtain ⟨m, hm⟩ := exists_zpow_neg_lt (l := l) (not_le.1 hne)
  obtain ⟨ζ, hζ⟩ := exists_primRoot_pow (l := l) m
  obtain ⟨a, ha, hga⟩ := h g m ζ hζ.pow_eq_one
  obtain ⟨a', ha', hga'⟩ := h' g m ζ hζ.pow_eq_one
  have h0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  have h1 : ζ ^ ((a : ℤ) - a') = 1 := by
    rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, ← hga, ← hga', div_self]
    exact (map_ne_zero g).2 h0
  have h2 := (hζ.zpow_eq_one_iff_dvd _).1 h1
  have h3 : ‖(a : ℚ_[l]) - a'‖ ≤ (l : ℝ) ^ (-(m : ℤ)) := by
    have := (Padic.norm_int_le_pow_iff_dvd (p := l) ((a : ℤ) - a') m).2 (by exact_mod_cast h2)
    exact_mod_cast this
  rw [norm_sub_rev] at ha'
  exact absurd (padic_norm_sub_le_trans ha (padic_norm_sub_le_trans h3 ha')) (not_le.2 hm)
end GlobalTheory.Cyc.TwistLift
