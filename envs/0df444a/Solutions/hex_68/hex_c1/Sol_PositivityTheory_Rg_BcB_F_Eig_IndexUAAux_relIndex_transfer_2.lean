-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.F.Eig.IndexUAAux.relIndex_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:23:20.451484+00:00
-- url     : https://prove2.me/submissions/0826bf90-8ca0-4c7b-a8e4-bb79d42ae894

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_d8.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_IndexUA
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.BCT GlobalTheory.BorelUMod GlobalTheory.LGrp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
namespace PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
theorem _root_.solution {G : Type*} [Group G] {X Y H : Subgroup G} (hYX : Y ≤ X)
    (h : ∀ x ∈ X, ∃ y ∈ Y, ∃ z ∈ H, x = y * z) : H.relIndex X = H.relIndex Y := by
  show (H.subgroupOf X).index = (H.subgroupOf Y).index
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  let f : Y ⧸ H.subgroupOf Y → X ⧸ H.subgroupOf X :=
    Quotient.map' (fun y : Y => (⟨y.1, hYX y.2⟩ : X)) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab)
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    have hab' : ((⟨a.1, hYX a.2⟩ : X) : X ⧸ H.subgroupOf X) = ((⟨b.1, hYX b.2⟩ : X) : X ⧸ H.subgroupOf X) := hab
    rw [QuotientGroup.eq] at hab' ⊢
    exact hab'
  have hsurj : Function.Surjective f := by
    intro xb
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective xb
    obtain ⟨y, hy, z, hz, hxyz⟩ := h x.1 x.2
    refine ⟨((⟨y, hy⟩ : Y) : Y ⧸ H.subgroupOf Y), ?_⟩
    show ((⟨y, hYX hy⟩ : X) : X ⧸ H.subgroupOf X) = (x : X ⧸ H.subgroupOf X)
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    show y⁻¹ * x.1 ∈ H
    rw [hxyz, inv_mul_cancel_left]
    exact hz
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
end PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
