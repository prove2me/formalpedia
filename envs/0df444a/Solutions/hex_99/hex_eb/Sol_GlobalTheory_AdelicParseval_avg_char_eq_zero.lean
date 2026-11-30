-- Prove2me | solution 1 for GlobalTheory.AdelicParseval.avg_char_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:40:06.428134+00:00
-- url     : https://prove2.me/submissions/3176962c-a40f-4177-989c-18a0452373c1

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_d2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralFundamentalDomainEqMassMulAverage
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariant
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
import Definitions.hex_cc.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotient
import Theorems.hex_04.hex_74.Thm_GlobalTheory_AdelicParseval_exists_dot_ne_one
import Theorems.hex_78.hex_80.Thm_GlobalTheory_CuspGeneric_StdPsi_per_twist
import Theorems.hex_4b.hex_2f.Thm_GlobalTheory_CuspGeneric_avg_add_right
import Theorems.hex_28.hex_be.Thm_GlobalTheory_CuspGeneric_avg_const_mul
import Theorems.hex_46.hex_af.Thm_GlobalTheory_CuspGeneric_dot_add_right
import Theorems.hex_db.hex_ef.Thm_GlobalTheory_CuspGeneric_isCoLat_ratV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.AdelicParseval
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] {ψ : AddChar (Ad E) ℂ}
namespace GlobalTheory.AdelicParseval
theorem _root_.solution (hψ : StdPsi ψ) {ξ : ι → E} (hξ : ξ ≠ 0) :
    avg (ratV E ι) (fun x => ψ (-dot ξ x) * 1) = 0 := by
  obtain ⟨y, hy⟩ := exists_dot_ne_one hψ hξ
  have hP : Per (ratV E ι) (fun x => ψ (-dot ξ x) * 1) :=
    hψ.per_twist (Φ := fun _ => 1) ⟨continuous_const, fun _ _ _ => rfl⟩ ξ
  have h1 := avg_add_right _ _ (isCoLat_ratV E ι) _ hP y
  have h2 : (fun x => ψ (-dot ξ (x + y)) * 1) = fun x => ψ (-dot ξ y) * (ψ (-dot ξ x) * 1) := by
    funext x
    rw [dot_add_right, neg_add, AddChar.map_add_eq_mul]
    ring
  rw [h2, avg_const_mul] at h1
  have h3 : (ψ (-dot ξ y) - 1) * avg (ratV E ι) (fun x => ψ (-dot ξ x) * 1) = 0 := by
    rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hy)
end GlobalTheory.AdelicParseval
