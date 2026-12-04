-- Prove2me | solution 1 for GlobalTheory.HilbertFromArtin.mem_hilbertSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:38.763493+00:00
-- url     : https://prove2.me/submissions/f73c4e2b-e1fb-4998-899c-ef767257e0c0

import Mathlib
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgro
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRestrictScalarsPowModInertia
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormCloseToOneOfCloseAbovePlace
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetPlacesOverFinsetPlaces
import Definitions.hex_f2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernel
import Definitions.hex_41.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlace
import Definitions.hex_ef.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormNearNegOneAtRealPlaceStatement
import Definitions.hex_fa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfIdeleNegOneNotMemClosurePrincipalIdentityCompStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
import Theorems.hex_a8.hex_23.Thm_GlobalTheory_HilbertFromArtin_art_mem_of_class
import Theorems.hex_91.hex_19.Thm_GlobalTheory_HilbertFromArtin_mem_ine_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.NormCompat Neutral.HilbertClassField
open GlobalTheory GlobalTheory.HilbertFromArtin
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {art : Ideles E →* Gab E Ω}
namespace GlobalTheory.HilbertFromArtin
theorem _root_.solution (ha : IsGlobalArtin art) (σ : G E Ω) (x : Ideles E)
    (hσ : art x = GlobalTheory.HeckeGal.toAb E Ω σ) (hx : GlobalTheory.Mem.UnitIndex.classHom E x = 1) : σ ∈ hilbertSubgroup E Ω := by
  haveI : IsGalois E Ω := {}
  let N : ClosedSubgroup (G E Ω) := ⟨hilbertSubgroup E Ω, Subgroup.isClosed_topologicalClosure _⟩
  have hN : (IntermediateField.fixedField (hilbertSubgroup E Ω)).fixingSubgroup = hilbertSubgroup E Ω :=
    InfiniteGalois.fixingSubgroup_fixedField N
  rw [← hN, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  let V := MulAction.stabilizer (G E Ω) y
  have hV : IsOpen (V : Set (G E Ω)) := stabilizer_isOpen_of_isIntegral y
  have hHV : hilbertSubgroup E Ω ≤ V := fun g hg => (IntermediateField.mem_fixedField_iff _ y).1 hy g hg
  have hgen : ∀ g ∈ ((commutator (G E Ω) : Set (G E Ω)) ∪
      {σ | ∃ A : ValuationSubring Ω, σ ∈ (A.inertiaSubgroup E).map (A.decompositionSubgroup E).subtype} ∪
      {c | IsComplexConjugation c}), g ∈ V := fun g hg =>
    hHV (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hg))
  have hker : (GlobalTheory.HeckeGal.toAb E Ω).ker ≤ V := by
    rw [GlobalTheory.HeckeGal.toAb, QuotientGroup.ker_mk']
    exact Subgroup.topologicalClosure_minimal _ (fun g hg => hgen g (Or.inl (Or.inl hg))) (V.isClosed_of_isOpen hV)
  have h := art_mem_of_class ha (V.map (GlobalTheory.HeckeGal.toAb E Ω)) (QuotientGroup.isOpenMap_coe _ hV)
    (fun A τ hτ => ⟨τ, hgen τ (Or.inl (Or.inr ⟨A, (mem_ine_iff A τ).2 hτ⟩)), rfl⟩)
    (fun c hc => ⟨c, hgen c (Or.inr hc), rfl⟩) x hx
  rw [hσ, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self hker] at h
  exact h
end GlobalTheory.HilbertFromArtin
