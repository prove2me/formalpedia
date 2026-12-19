-- Prove2me | solution 1 for GlobalTheory.JSW.Rigid.unrOutside_of_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:56:52.508486+00:00
-- url     : https://prove2.me/submissions/d83ef186-78f2-4b9f-80d4-c7e7051bc3a5

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormulaStatement
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLTendstoNeZeroAtOneStatement
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTerm
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetShalikaRigidityHolds
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_47.hex_49.Thm_GlobalTheory_BlockComplement_HasTrace_twist
import Theorems.hex_8c.hex_02.Thm_GlobalTheory_CuspRep_CG_HasSat_twist_absPow
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_f2.hex_9f.Thm_GlobalTheory_CuspRep_CG_absPow_neg_mul
import Theorems.hex_c1.hex_66.Thm_GlobalTheory_CuspRep_CG_twist_mul
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
import Theorems.hex_8d.hex_49.Thm_UpperTheory_V_TR_CuspSub_twist_mul
import Theorems.hex_00.hex_16.Thm_UpperTheory_V_TR_CuspSub_twist_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.HeckeGal.Model
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Rigid
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.JSW.Rigid
theorem _root_.solution {a : ℕ} {σ σ₀ : CG E a} {s : ℝ} (he : σ = σ₀.twist (absPow E s))
    {T : Finset (HeightOneSpectrum (𝓞 E))} (h : ∀ w ∉ T, ∃ B, σ.HasSat w B) : UnrOutside T σ₀ := by
  intro w hw
  obtain ⟨B, hB⟩ := h w hw
  have e : σ.twist (absPow E (-s)) = σ₀ := by
    rw [he, ← CG.twist_mul, mul_comm, CG.absPow_neg_mul, CG.twist_one]
  rw [← e]
  exact ⟨_, (hB.twist_absPow (-s)).1⟩
end GlobalTheory.JSW.Rigid
