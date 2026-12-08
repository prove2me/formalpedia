-- Prove2me | solution 1 for GlobalTheory.InertGenusOne.exists_transcendental_norm_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:59:11.003041+00:00
-- url     : https://prove2.me/submissions/4f9ae3b0-aad7-43e2-bfa9-e3d77229c030

import Mathlib
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_f8.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CM4
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_2d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTranscendental
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_1f.hex_74.Thm_Formalism_L2_Th1_F_Iota_mk_padicComplex
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_15.hex_9f.Thm_GlobalTheory_PadicComplexIso_mk_padicComplex
import Theorems.hex_83.hex_e8.Thm_PI_KLW_Unimod_sub_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertGenusOne
open Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend PowerSeries Cardinal
namespace GlobalTheory.InertGenusOne
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    ∃ t : ℂ_[p], Transcendental ℚ t ∧ 1 < ‖t‖ := by
  have hA : #(algebraicClosure ℚ ℂ_[p]) ≤ ℵ₀ := by
    have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ_[p]) := algebraicClosure.isAlgebraic ℚ ℂ_[p]
    have := Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ_[p])
    rwa [Cardinal.mkRat, max_self] at this
  have htr : ∀ y : ℂ_[p], y ∉ algebraicClosure ℚ ℂ_[p] → Transcendental ℚ y :=
    fun y hy h => hy (mem_algebraicClosure_iff.2 h)
  obtain ⟨x, hx⟩ : ∃ x : ℂ_[p], x ∉ algebraicClosure ℚ ℂ_[p] := by
    by_contra h
    push_neg at h
    have h1 : #ℂ_[p] ≤ #(algebraicClosure ℚ ℂ_[p]) :=
      Cardinal.mk_le_of_injective (f := fun y : ℂ_[p] => (⟨y, h y⟩ : algebraicClosure ℚ ℂ_[p]))
        (fun a b hab => congrArg Subtype.val hab)
    have h2 := h1.trans hA
    rw [GlobalTheory.PadicComplexIso.mk_padicComplex p] at h2
    exact absurd Cardinal.aleph0_lt_continuum (not_lt.2 h2)
  by_cases hx1 : 1 < ‖x‖
  · exact ⟨x, htr x hx, hx1⟩
  · push_neg at hx1
    have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hpn : ‖(p : ℂ_[p])‖ < 1 := Formalism.L2.Th1.D.UnramifiedCompletion.normL_lt_one p
    have hpi : 1 < ‖(p : ℂ_[p])⁻¹‖ := by
      rw [norm_inv]
      exact one_lt_inv₀ (norm_pos_iff.2 hp0) |>.2 hpn
    refine ⟨x + (p : ℂ_[p])⁻¹, htr _ ?_, ?_⟩
    · intro hm
      apply hx
      have : x = (x + (p : ℂ_[p])⁻¹) - (p : ℂ_[p])⁻¹ := by ring
      rw [this]
      exact sub_mem hm (inv_mem (natCast_mem _ p))
    · by_contra hle
      push_neg at hle
      have e : (p : ℂ_[p])⁻¹ = (x + (p : ℂ_[p])⁻¹) + -x := by ring
      have := IsUltrametricDist.norm_add_le_max (x + (p : ℂ_[p])⁻¹) (-x)
      rw [← e, norm_neg] at this
      have : ‖(p : ℂ_[p])⁻¹‖ ≤ 1 := this.trans (max_le hle hx1)
      linarith
end GlobalTheory.InertGenusOne
