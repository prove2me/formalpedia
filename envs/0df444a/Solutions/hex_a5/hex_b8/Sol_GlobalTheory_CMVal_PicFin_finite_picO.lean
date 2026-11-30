-- Prove2me | solution 1 for GlobalTheory.CMVal.PicFin.finite_picO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:35:06.794965+00:00
-- url     : https://prove2.me/submissions/56b3e477-1552-478a-948e-592a260d9b5d

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Theorems.hex_3c.hex_0d.Thm_GlobalTheory_CMVal_PicFin_finiteIndex_top
import Theorems.hex_8d.hex_3c.Thm_GlobalTheory_CMVal_PicFin_finiteIndex_units

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.PicFin
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.PicFin
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (c : Ideal (OF E)), c ≠ ⊥ → Finite (PicO c) := by
  intro E _ _ _ c hc
  let U : Subgroup (Af E)ˣ := (intR E).toSubmonoid.units
  let K : Subgroup (Af E)ˣ := princ ⊔ hatOUnits c
  have h1 := finiteIndex_units hc
  have h2 : (K.subgroupOf U).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := (hatOUnits c).subgroupOf U) (Subgroup.comap_mono le_sup_right)
  have := finiteIndex_top (E := E)
  have h3 : (U ⊔ K).FiniteIndex := Subgroup.finiteIndex_of_le (H := U ⊔ princ) (sup_le_sup_left le_sup_left _)
  have : K.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (le_sup_right : K ≤ U ⊔ K), Subgroup.relIndex_sup_right]
    exact mul_ne_zero h2.1 h3.1⟩
  exact Subgroup.finite_quotient_of_finiteIndex
end GlobalTheory.CMVal.PicFin
