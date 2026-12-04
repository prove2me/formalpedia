-- Prove2me | solution 1 for GlobalTheory.QNormal.exists_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:00:23.285676+00:00
-- url     : https://prove2.me/submissions/bfed584f-a778-42f5-91d0-7b98f1b29a26

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Theorems.hex_2a.hex_e2.Thm_GlobalTheory_QNormal_inX_mem_Ufl
import Theorems.hex_c1.hex_cb.Thm_GlobalTheory_QNormal_inX_of_mem_Ufl
import Theorems.hex_33.hex_08.Thm_GlobalTheory_QNormal_inX_injective
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.QNormal
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K]
variable {F : Type} [Field F] {n c : ℕ}
namespace GlobalTheory.QNormal
theorem _root_.solution {r : (Fin (n + c) → F) ≃ₗ[F] (Fin (n + c) → F)} (hr : r ∈ Loc.R1 F n c) :
    ∃ γ : (Fin n → F) ≃ₗ[F] (Fin n → F), ∀ x, r (Loc.inX F n c x) = Loc.inX F n c (γ x) := by
  have key : ∀ s : (Fin (n + c) → F) ≃ₗ[F] (Fin (n + c) → F), Loc.R1cond F n c s → ∀ x,
      Loc.inX F n c ((LinearMap.funLeft F F (Fin.castAdd c) ∘ₗ s.toLinearMap ∘ₗ Loc.inX F n c) x) = s (Loc.inX F n c x) :=
    fun s hs x => inX_of_mem_Ufl (hs.1 0 _ (inX_mem_Ufl 0 x))
  refine ⟨LinearEquiv.ofLinear (LinearMap.funLeft F F (Fin.castAdd c) ∘ₗ r.toLinearMap ∘ₗ Loc.inX F n c)
    (LinearMap.funLeft F F (Fin.castAdd c) ∘ₗ (r⁻¹).toLinearMap ∘ₗ Loc.inX F n c) ?_ ?_, fun x => (key r hr.1 x).symm⟩
  · refine LinearMap.ext fun x => inX_injective (c := c) ?_
    rw [LinearMap.comp_apply, key r hr.1, key r⁻¹ hr.2]
    exact r.apply_symm_apply _
  · refine LinearMap.ext fun x => inX_injective (c := c) ?_
    rw [LinearMap.comp_apply, key r⁻¹ hr.2, key r hr.1]
    exact r.symm_apply_apply _
end GlobalTheory.QNormal
