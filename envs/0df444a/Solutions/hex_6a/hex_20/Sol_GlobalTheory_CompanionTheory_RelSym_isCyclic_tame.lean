-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelSym.isCyclic_tame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:00:17.101967+00:00
-- url     : https://prove2.me/submissions/b3504b08-ae93-45f5-8ddb-d6634ebca2c7

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_d5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerMaps
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Theorems.hex_da.hex_e5.Thm_GlobalTheory_TameInertiaGen_exists_tameGenAt
import Theorems.hex_c2.hex_4d.Thm_GlobalTheory_WeilDeligne_tameGenAt_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open NumberField IsDedekindDomain Pointwise
namespace ReciprocityTheory.Gal
open Formalism.ConjugateSelfDual
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
private theorem portHelper3437317a2fbf {σ : G F Ω} (x : Ω) : σ ((σ⁻¹ : G F Ω) x) = x := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
end ReciprocityTheory.Gal
end
end


section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial TensorProduct Module
namespace GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
open Pointwise
private theorem portHelper12ead9dfe229 : Wild E A ≤ Ine (F := E) A := by
  intro σ h
  have h1 : ∀ x : Ω, x ≠ 0 → A.valuation (σ x - x) < A.valuation x := fun x hx => by
    have e : σ x - x = (σ x / x - 1) * x := by field_simp
    have h0 : 0 < A.valuation x := zero_lt_iff.mpr (by simpa using hx)
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left h0 (h x hx)
  have h2 : ∀ x : Ω, A.valuation (σ x) = A.valuation x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact Valuation.map_eq_of_sub_lt _ (h1 x hx)
  refine ⟨?_, fun x hx => ?_⟩
  · change σ • A = A
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← A.valuation_le_one_iff,
      ← A.valuation_le_one_iff, ← h2, AlgEquiv.smul_def, ReciprocityTheory.Gal.portHelper3437317a2fbf]
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · exact (h1 x hx0).trans_le hx
end GlobalTheory.WeilDeligne
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelSym
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open scoped commutatorElement
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem solution (hh : IsPlaceOver A w) (N : Subgroup (G E Ω)) [N.Normal]
    (hNo : IsOpen (N : Set (G E Ω))) [hJ : ((Wild E A).subgroupOf (Ine (F := E) A) ⊔
      N.subgroupOf (Ine (F := E) A)).Normal] :
    IsCyclic (↥(Ine (F := E) A) ⧸ ((Wild E A).subgroupOf (Ine (F := E) A) ⊔
      N.subgroupOf (Ine (F := E) A))) := by
  obtain ⟨γ, hγ⟩ := GlobalTheory.TameInertiaGen.exists_tameGenAt E Ω w A hh
  obtain ⟨hγ1, hγ2⟩ := tameGenAt_iff.mp hγ
  set J := (Wild E A).subgroupOf (Ine (F := E) A) ⊔ N.subgroupOf (Ine (F := E) A) with hJd
  let γ' : ↥(Ine (F := E) A) := ⟨γ, hγ1⟩
  refine ⟨QuotientGroup.mk γ', fun x => ?_⟩
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  have hcl := hγ2 σ.2
  have ho : IsOpen ((fun x : G E Ω => σ.1⁻¹ * x) ⁻¹' (N : Set (G E Ω))) :=
    hNo.preimage (continuous_const_mul _)
  obtain ⟨a, ha1, ha2⟩ := mem_closure_iff.mp hcl _ ho (by simp [N.one_mem])
  let B' : Subgroup (G E Ω) :=
    ((Subgroup.zpowers (QuotientGroup.mk' J γ')).comap (QuotientGroup.mk' J)).map
      (Ine (F := E) A).subtype
  have hle : Subgroup.closure (insert γ (Wild E A : Set (G E Ω))) ≤ B' := by
    rw [Subgroup.closure_le]
    rintro u (rfl | hu)
    · exact ⟨γ', Subgroup.mem_zpowers _, rfl⟩
    · refine ⟨⟨u, GlobalTheory.WeilDeligne.portHelper12ead9dfe229 hu⟩, ?_, rfl⟩
      have : QuotientGroup.mk' J (⟨u, GlobalTheory.WeilDeligne.portHelper12ead9dfe229 hu⟩ : ↥(Ine (F := E) A)) = 1 := by
        refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ?_)
        exact hu
      show QuotientGroup.mk' J (⟨u, GlobalTheory.WeilDeligne.portHelper12ead9dfe229 hu⟩ : ↥(Ine (F := E) A)) ∈ Subgroup.zpowers (QuotientGroup.mk' J γ')
      rw [this]
      exact one_mem _
  obtain ⟨a', ha', rfl⟩ := hle ha2
  have e1 : (QuotientGroup.mk σ : ↥(Ine (F := E) A) ⧸ J) = QuotientGroup.mk a' := by
    rw [QuotientGroup.eq]
    refine Subgroup.mem_sup_right ?_
    exact ha1
  rw [e1]
  exact ha'
