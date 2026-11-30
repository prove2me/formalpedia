-- Prove2me | solution 1 for GlobalTheory.ZH.MonomialImmersion.closure_eq_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:47:46.128677+00:00
-- url     : https://prove2.me/submissions/019a580c-c5a4-4230-9cc9-4e7dabe4f18c

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_b2.hex_a9.Thm_GlobalTheory_ZH_constFn_id_bijective
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.MonomialImmersion
variable (k : Type) [Field k] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
namespace GlobalTheory.ZH.MonomialImmersion
theorem _root_.solution {J : Type} (a : J → X) :
    Subring.closure (Set.range (fun c : k => (AddMonoidAlgebra.single 0 (constFn (𝟙 (Sp k)) ⊤ c) :
      AddMonoidAlgebra Γ(Sp k, ⊤) X)) ∪ Set.range fun j => AddMonoidAlgebra.single (a j) 1) = ⊤ ↔
      AddSubmonoid.closure (Set.range a) = ⊤ := by
  constructor
  · intro h
    let M := AddSubmonoid.closure (Set.range a)
    have hle : (⊤ : Subring (AddMonoidAlgebra Γ(Sp k, ⊤) X)) ≤
        (AddMonoidAlgebra.mapDomainRingHom Γ(Sp k, ⊤) M.subtype).range := by
      rw [← h, Subring.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨AddMonoidAlgebra.single 0 (constFn (𝟙 (Sp k)) ⊤ c), by simp⟩
      · exact ⟨AddMonoidAlgebra.single ⟨a j, AddSubmonoid.subset_closure ⟨j, rfl⟩⟩ 1, by simp⟩
    refine top_le_iff.1 fun α _ => ?_
    obtain ⟨y, hy⟩ := hle (Subring.mem_top (AddMonoidAlgebra.single α 1))
    by_contra hα
    have h0 : (AddMonoidAlgebra.mapDomainRingHom Γ(Sp k, ⊤) M.subtype y).coeff α = 0 :=
      Finsupp.mapDomain_notin_range _ _ (by rintro ⟨m, rfl⟩; exact hα m.2)
    rw [hy] at h0
    simp at h0
  · intro h
    set S := Subring.closure (Set.range (fun c : k => (AddMonoidAlgebra.single 0 (constFn (𝟙 (Sp k)) ⊤ c) :
      AddMonoidAlgebra Γ(Sp k, ⊤) X)) ∪ Set.range fun j => AddMonoidAlgebra.single (a j) 1) with hS
    have mono : ∀ α ∈ AddSubmonoid.closure (Set.range a), AddMonoidAlgebra.single α (1 : Γ(Sp k, ⊤)) ∈ S := by
      intro α hα
      induction hα using AddSubmonoid.closure_induction with
      | zero => exact one_mem S
      | mem _ hj =>
        obtain ⟨j, rfl⟩ := hj
        exact Subring.subset_closure (Or.inr ⟨j, rfl⟩)
      | add β β' _ _ hβ hβ' => simpa [AddMonoidAlgebra.single_mul_single] using mul_mem hβ hβ'
    refine top_le_iff.1 fun x hx => ?_
    clear hx
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single α c =>
      obtain ⟨c, rfl⟩ := (constFn_id_bijective k).2 c
      have hc : AddMonoidAlgebra.single 0 (constFn (𝟙 (Sp k)) ⊤ c) ∈ S := Subring.subset_closure (Or.inl ⟨c, rfl⟩)
      simpa [AddMonoidAlgebra.single_mul_single] using mul_mem hc (mono α (h ▸ AddSubmonoid.mem_top α))
end GlobalTheory.ZH.MonomialImmersion
