-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_indRep_blockEmb_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:16.97448+00:00
-- url     : https://prove2.me/submissions/ba62a0b4-425d-4a69-b167-a6fef6dd7369

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
import Theorems.hex_6a.hex_14.Thm_GroundTheory_Automorphic_Parabolic_mem_cellLeviSub_of_diagonal
import Theorems.hex_08.hex_d0.Thm_GroundTheory_Automorphic_Parabolic_exists_normInducing_blockEmb_center
import Theorems.hex_1c.hex_01.Thm_GroundTheory_Automorphic_Parabolic_indRep_eq_smul_of_central
import Theorems.hex_94.hex_2f.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mem_center
import Theorems.hex_48.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_coe_blockEmb_apply_of_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
universe u
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W} {w : Equiv.Perm (Fin n)}
namespace GroundTheory.Automorphic.Parabolic
private theorem _root_.p2mImportedProof [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hinc : ∀ a b, β (w a) = β (w b) → δ a = δ b) {a : Set.range δ}
    {z : GL (Fin (blockSize δ a)) F} (hz : z ∈ Subgroup.center (GL (Fin (blockSize δ a)) F)) :
    ∃ c : ℂ, ∀ f, indRep (cellLeviSub F β δ w) (normInducing σ δ w) (blockEmb F δ a z) f = c • f := by
  obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  have hmem : blockEmb F δ a z ∈ cellLeviSub F β δ w :=
    mem_cellLeviSub_of_diagonal _ _ (coe_blockEmb_apply_of_scalar hs.symm)
  obtain ⟨c, hc⟩ := exists_normInducing_blockEmb_center σ hσ hinc hz hmem
  exact ⟨c, indRep_eq_smul_of_central (fun x => Subgroup.mem_center_iff.1 (blockEmb_mem_center hz) x)
    hmem hc⟩
end GroundTheory.Automorphic.Parabolic

private abbrev p2mImportedClaim.{p2mUniv0,p2mUniv1} : Prop := type_of% @p2mImportedProof.{p2mUniv0,p2mUniv1}
theorem _root_.solution.{p2mUniv0,p2mUniv1} : p2mImportedClaim.{p2mUniv0,p2mUniv1} := @p2mImportedProof.{p2mUniv0,p2mUniv1}
