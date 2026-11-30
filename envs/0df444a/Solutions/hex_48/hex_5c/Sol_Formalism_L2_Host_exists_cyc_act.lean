-- Prove2me | solution 1 for Formalism.L2.Host.exists_cyc_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:18:44.539919+00:00
-- url     : https://prove2.me/submissions/db34000c-7a37-44c9-8640-e401b62912c9

import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_a2.hex_20.Def_Formalism_LocalToGlobal_UnitaryNorms_PowValCast
import Definitions.hex_60.hex_89.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostRam
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Theorems.hex_76.hex_6a.Thm_Formalism_L2_Host_range_cyc
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IntermediateField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.L2.Host
theorem _root_.solution (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ∃ s : Qb ≃ₐ[ℚ] Qb, ∀ z ∈ mus N, s z = z ^ (u : ZMod N).val := by
  have hco : (u : ZMod N).val.Coprime N := ZMod.val_coe_unit_coprime u
  obtain ⟨σ, hσ⟩ := Cond.aut N (u : ZMod N).val hco
  let κ : CyclotomicField N ℚ →ₐ[ℚ] Qb := IsAlgClosed.lift
  let _ : Algebra (CyclotomicField N ℚ) Qb := κ.toRingHom.toAlgebra
  have : IsScalarTower ℚ (CyclotomicField N ℚ) Qb := IsScalarTower.of_algebraMap_eq fun x => (κ.commutes x).symm
  have : IsGalois ℚ (CyclotomicField N ℚ) := IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  have : IsAlgClosure ℚ Qb := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  refine ⟨σ.liftNormal Qb, fun z hz => ?_⟩
  have hzr : z ∈ κ.fieldRange := by rw [range_cyc N κ]; exact subset_adjoin ℚ _ hz
  obtain ⟨w, rfl⟩ := hzr
  have hw : w ^ N = 1 := κ.toRingHom.injective (by
    show κ (w ^ N) = κ 1
    rw [map_pow, map_one]; exact hz)
  have h := AlgEquiv.liftNormal_commutes σ Qb w
  calc σ.liftNormal Qb (κ w) = κ (σ w) := h
    _ = κ w ^ (u : ZMod N).val := by rw [hσ w hw, map_pow]
end Formalism.L2.Host
