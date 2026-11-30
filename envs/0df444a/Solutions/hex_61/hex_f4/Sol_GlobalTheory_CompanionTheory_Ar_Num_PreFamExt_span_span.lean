-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.span_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:30:13.508307+00:00
-- url     : https://prove2.me/submissions/94289704-4bb9-49e2-bc2e-8966ee188da7

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_mem_spanOver_of_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {O O' Ω' C : Type} [CommRing O] [CommRing O'] [Field Ω'] [Field C] [Algebra O Ω'] [Algebra O' C]
  [Algebra Ω' C]
namespace GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
theorem _root_.solution {V₀ V₁ V₂ : Type} [AddCommGroup V₁] [Module Ω' V₁] [AddCommGroup V₂] [Module C V₂]
    (R₁ : Subalgebra O Ω') (RC : Subalgebra O' C) (hR : ∀ a ∈ R₁, algebraMap Ω' C a ∈ RC) (g : V₁ →+ V₂)
    (hg : ∀ (a : Ω') (v : V₁), g (a • v) = algebraMap Ω' C a • g v) (h : V₀ → V₁) (S : Set V₀) :
    spanOver RC (g '' (spanOver R₁ (h '' S) : Set V₁)) = spanOver RC ((fun v => g (h v)) '' S) := by
  have key : ∀ t ∈ RC, ∀ x ∈ spanOver R₁ (h '' S), t • g x ∈ spanOver RC ((fun v => g (h v)) '' S) := by
    intro t ht x hx
    unfold spanOver at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, _, ⟨e, he, rfl⟩, rfl⟩ := hx
      rw [hg, smul_smul]
      exact AddSubgroup.subset_closure ⟨_, RC.mul_mem ht (hR a ha), _, ⟨e, he, rfl⟩, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, smul_add]
      exact add_mem hx hy
    | neg x _ hx =>
      rw [map_neg, smul_neg]
      exact neg_mem hx
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact key t ht x hx
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨t, ht, _, ⟨e, he, rfl⟩, rfl⟩
    exact AddSubgroup.subset_closure ⟨t, ht, _, ⟨h e, mem_spanOver_of_mem R₁ ⟨e, he, rfl⟩, rfl⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
