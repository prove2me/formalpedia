-- Prove2me | solution 1 for GlobalTheory.DiscSpec.ByClassModel.exists_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:05:33.603781+00:00
-- url     : https://prove2.me/submissions/ae98bb1a-814e-4cae-b459-0ac65678744e

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_75.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DegreesPos_87e90d87123b4ca3
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
import Theorems.hex_de.hex_02.Thm_GlobalTheory_DiscSpec_ByClassModel_isSimpleModule_toOp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.ByClassModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable {M O : Type} [AddCommGroup M] [Module ℂ M] (A : O → Module.End ℂ M)
namespace GlobalTheory.DiscSpec.ByClassModel
theorem _root_.solution {s : Set (Submodule ℂ M)} (hs : ∀ J ∈ s, IsIrr A J) {V : Submodule ℂ M} (hV : IsIrr A V)
    (hle : V ≤ sSup s) : ∃ J ∈ s, ∃ g : M →ₗ[ℂ] M, J.map g = V ∧ ∀ o, ∀ φ ∈ J, g (A o φ) = A o (g φ) := by
  let t : Set (Submodule (Algebra.adjoin ℂ (Set.range A)) M) := {S | ∃ (J : _) (h : J ∈ s), S = toOp A J (hs J h).1}
  haveI : ∀ m : t, IsSimpleModule (Algebra.adjoin ℂ (Set.range A)) m := by
    rintro ⟨_, J, h, rfl⟩
    exact isSimpleModule_toOp A (hs J h)
  haveI := isSimpleModule_toOp A hV
  have ht : toOp A V hV.1 ≤ sSup t := fun φ hφ => by
    have : sSup s ≤ (sSup t).restrictScalars ℂ := sSup_le fun J h ψ hψ =>
      (le_sSup (s := t) ⟨J, h, rfl⟩ : toOp A J (hs J h).1 ≤ _) hψ
    exact this (hle hφ)
  obtain ⟨_, ⟨J, hJ, rfl⟩, ⟨T⟩⟩ := (toOp A V hV.1).linearEquiv_of_le_sSup t ht
  replace T := T.symm
  let T₀ : J →ₗ[ℂ] M :=
    { toFun := fun φ => (T ⟨φ.1, φ.2⟩).1
      map_add' := fun φ ψ => congrArg Subtype.val (T.map_add ⟨φ.1, φ.2⟩ ⟨ψ.1, ψ.2⟩)
      map_smul' := fun c φ => congrArg Subtype.val ((T.toLinearMap.restrictScalars ℂ).map_smul c ⟨φ.1, φ.2⟩) }
  obtain ⟨g, hg⟩ := T₀.exists_extend
  have hg' : ∀ φ (hφ : φ ∈ J), g φ = (T ⟨φ, hφ⟩).1 := fun φ hφ => LinearMap.congr_fun hg ⟨φ, hφ⟩
  refine ⟨J, hJ, g, le_antisymm ?_ fun ψ hψ => ⟨(T.symm ⟨ψ, hψ⟩).1, (T.symm ⟨ψ, hψ⟩).2, ?_⟩, fun o φ hφ => ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    rw [hg' φ hφ]
    exact (T ⟨φ, hφ⟩).2
  · rw [hg' _ hφ, hg' _ ((hs J hJ).1 o φ hφ)]
    exact congrArg Subtype.val
      (T.map_smul (⟨A o, Algebra.subset_adjoin ⟨o, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range A)) ⟨φ, hφ⟩)
  · rw [hg' _ (T.symm ⟨ψ, hψ⟩).2]
    exact congrArg Subtype.val (T.apply_symm_apply ⟨ψ, hψ⟩)
end GlobalTheory.DiscSpec.ByClassModel
