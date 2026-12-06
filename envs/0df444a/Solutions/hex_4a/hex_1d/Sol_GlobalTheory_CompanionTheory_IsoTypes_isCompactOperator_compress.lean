-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IsoTypes.isCompactOperator_compress
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:59.471318+00:00
-- url     : https://prove2.me/submissions/205c5363-83d0-470e-9fbe-a7de0ed22de2

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFiniteStatement
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_1b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFinite
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_63.hex_32.Thm_GlobalTheory_SchurProjCompare_IsCyclic_ext
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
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
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutMult
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsoTypes
variable {G Γ G' L : Type} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ] [Group G']
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
omit [CompleteSpace L]
namespace GlobalTheory.CompanionTheory.IsoTypes
theorem _root_.solution {X Y : Submodule ℂ L} [X.HasOrthogonalProjection] (hXY : X ≤ Y)
    {T : L →L[ℂ] L} {T' : Y →L[ℂ] Y} (hT : ∀ y : Y, (T' y : L) = T y) (hc : IsCompactOperator T') :
    IsCompactOperator (compress X T) := by
  let i₁ : X →L[ℂ] Y := X.subtypeL.codRestrict Y fun x => hXY x.2
  let i₂ : Y →L[ℂ] X := (X.starProjection ∘L Y.subtypeL).codRestrict X fun _ => X.starProjection_apply_mem _
  have e2 : compress X T = i₂ ∘L T' ∘L i₁ := by
    ext x
    change X.starProjection (T x) = X.starProjection _
    exact congrArg _ (hT (i₁ x)).symm
  rw [e2]
  exact (hc.comp_clm i₁).clm_comp i₂
end GlobalTheory.CompanionTheory.IsoTypes
