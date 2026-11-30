-- Prove2me | solution 1 for LateralTheory.E.E4.CurveCut.CoverPf.leafTwoPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:42:19.107788+00:00
-- url     : https://prove2.me/submissions/4cc8e292-60d3-430a-8207-6a1d422411d8

import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
import Theorems.hex_12.hex_d3.Thm_LateralTheory_E_E4_CurveCut_CoverPf_krullDim_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.CurveCut LateralTheory.E.E4.CurveCut.CoverPf
open LateralTheory.E.E4
namespace LateralTheory.E.E4.CurveCut.CoverPf
theorem _root_.solution : LeafTwoPts := by
  intro Ω _ _ C c hc
  have hc' := hc
  obtain ⟨hI, hP, hS⟩ := hc
  have hL : LocallyOfFiniteType c := inferInstance
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace c
  by_contra hne
  have hsub' : (closedPoints C).Subsingleton := fun p hp p' hp' => by
    by_contra h
    exact hne ⟨p, p', h, hp, hp'⟩
  have hcl : closure (closedPoints C) = Set.univ := closure_closedPoints
  have hsub : Subsingleton C := by
    rcases hsub'.eq_empty_or_singleton with h | ⟨p, h⟩
    · rw [h, closure_empty] at hcl
      exact ⟨fun x _ => by
        have hx : x ∈ (∅ : Set C) := hcl ▸ Set.mem_univ x
        exact absurd hx (Set.notMem_empty x)⟩
    · have hp : IsClosed ({p} : Set C) := by
        have : p ∈ closedPoints C := by rw [h]; rfl
        exact this
      rw [h, hp.closure_eq] at hcl
      exact ⟨fun x y => by
        have hx : x ∈ ({p} : Set C) := hcl ▸ Set.mem_univ x
        have hy : y ∈ ({p} : Set C) := hcl ▸ Set.mem_univ y
        rw [Set.mem_singleton_iff] at hx hy
        rw [hx, hy]⟩
  obtain ⟨x⟩ : Nonempty C := inferInstance
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, -⟩ := C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have h1 := krullDim_eq_one c hc' W hW ⟨x, hx⟩
  have hsW : Subsingleton W := ⟨fun a b => Subtype.ext (hsub.elim _ _)⟩
  have hsP : Subsingleton (PrimeSpectrum Γ(C, W)) := by
    have := hsW
    exact hW.isoSpec.inv.isOpenEmbedding.injective.subsingleton
  have hK0 : Ring.KrullDimLE 0 Γ(C, W) := Ring.KrullDimLE.mk₀ fun I hI => by
    obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hI.ne_top
    have h' : (⟨I, hI⟩ : PrimeSpectrum Γ(C, W)) = ⟨M, hM.isPrime⟩ := Subsingleton.elim _ _
    have hIM' : I = M := congrArg PrimeSpectrum.asIdeal h'
    rw [hIM']
    exact hM
  have := (Ring.krullDimLE_iff (n := 0)).mp hK0
  rw [h1] at this
  norm_num at this
end LateralTheory.E.E4.CurveCut.CoverPf
