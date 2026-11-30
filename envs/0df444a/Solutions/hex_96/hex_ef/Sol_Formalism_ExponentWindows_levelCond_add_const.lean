-- Prove2me | solution 1 for Formalism.ExponentWindows.levelCond_add_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:41:09.803173+00:00
-- url     : https://prove2.me/submissions/2de2510c-793b-4242-8402-ca8540018de1

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_79.hex_eb.Thm_Formalism_ExponentWindows_ext_add_const_mem
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} {r : ℕ} {q R : PowerSeries O} {H bb : ℕ} {kk : Kind}
    {V : Submodule O (Fin r → O)} {u : Fin r → PowerSeries O} (v : Fin r → O)
    (hv : kk ≠ Kind.down ∨ v ∈ V ∨ bb = 0)
    (h : LevelCond ϖ q H bb kk V u) : LevelCond ϖ q H bb kk V (u + (q ^ H * R) • cst v) := by
  cases kk with
  | thin =>
    obtain ⟨N, z, hz⟩ := h
    refine ⟨N, z + (PowerSeries.C (ϖ ^ N) * R) • cst v, ?_⟩
    funext i
    have := congrFun hz i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this ⊢
    linear_combination this
  | up =>
    obtain ⟨N, c, z, hc, hz⟩ := h
    refine ⟨N, c, z + (PowerSeries.C (ϖ ^ N) * R) • cst v, hc, ?_⟩
    funext i
    have := congrFun hz i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this ⊢
    linear_combination this
  | down =>
    obtain ⟨N, c, z, hc, hz⟩ := h
    rcases hv with hv | hv | hv
    · exact absurd rfl hv
    · refine ⟨N, c + (PowerSeries.C (ϖ ^ N) * R) • cst v, z,
        ext_add_const_mem _ hc hv, ?_⟩
      funext i
      have := congrFun hz i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this ⊢
      linear_combination this
    · subst hv
      refine ⟨N, c, z + (PowerSeries.C (ϖ ^ N) * R) • cst v, hc, ?_⟩
      funext i
      have := congrFun hz i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_zero] at this ⊢
      linear_combination this
end Formalism.ExponentWindows
