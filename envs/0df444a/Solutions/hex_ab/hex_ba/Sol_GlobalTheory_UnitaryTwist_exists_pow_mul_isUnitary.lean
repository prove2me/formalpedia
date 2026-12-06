-- Prove2me | solution 1 for GlobalTheory.UnitaryTwist.exists_pow_mul_isUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:01.126497+00:00
-- url     : https://prove2.me/submissions/d7151dd3-c7f3-4819-9f1f-190ae340ca58

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulIsUnitary
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTwist
namespace GlobalTheory.UnitaryTwist
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (ω : HChar E) (a : ℕ),
    1 ≤ a → ∃ ν : HChar E, (ω * ν ^ a).IsUnitary := by
  intro E _ _ _ ω a ha
  refine ⟨normTwist ω (-(1 / (a : ℝ))), fun x => ?_⟩
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 ha)
  have ht : 0 < ‖((ω.1 x : ℂˣ) : ℂ)‖ := norm_pos_iff.2 (ω.1 x).ne_zero
  set t : ℝ := ‖((ω.1 x : ℂˣ) : ℂ)‖ with htdef
  have hv : (((normTwist ω (-(1 / (a : ℝ)))).1 x : ℂˣ) : ℂ) = ((t ^ (-(1 / (a : ℝ))) : ℝ) : ℂ) := rfl
  have hm : (((ω * normTwist ω (-(1 / (a : ℝ))) ^ a).1 x : ℂˣ) : ℂ) =
      ((ω.1 x : ℂˣ) : ℂ) * (((normTwist ω (-(1 / (a : ℝ)))).1 x : ℂˣ) : ℂ) ^ a := by
    rw [Subgroup.coe_mul, Subgroup.coe_pow, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul,
      Units.val_pow_eq_pow_val]
  show ‖(((ω * normTwist ω (-(1 / (a : ℝ))) ^ a).1 x : ℂˣ) : ℂ)‖ = 1
  rw [hm, hv, norm_mul, norm_pow, ← htdef, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_natCast,
    ← Real.rpow_mul ht.le, show -(1 / (a : ℝ)) * (a : ℝ) = -1 by field_simp, Real.rpow_neg_one,
    mul_inv_cancel₀ ht.ne']
end GlobalTheory.UnitaryTwist
