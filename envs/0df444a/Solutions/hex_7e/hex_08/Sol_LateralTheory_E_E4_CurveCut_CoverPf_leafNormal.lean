-- Prove2me | solution 1 for LateralTheory.E.E4.CurveCut.CoverPf.leafNormal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:05.966196+00:00
-- url     : https://prove2.me/submissions/7e11dfb5-683d-450e-8bd6-284bfb583b43

import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
import Theorems.hex_25.hex_3a.Thm_GlobalTheory_isIntegrallyClosed_of_smooth
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.CurveCut LateralTheory.E.E4.CurveCut.CoverPf
open LateralTheory.E.E4
namespace LateralTheory.E.E4.CurveCut.CoverPf
theorem _root_.solution : LeafNormal := by
  intro Ω _ _ C c hc W hW hWn
  obtain ⟨hI, _, hS⟩ := hc
  have : Nonempty W := hWn.to_subtype
  have hSm : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let φ : Ω →+* Γ(C, W) := (c.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv.hom
  letI : Algebra Ω Γ(C, W) := φ.toAlgebra
  have hφ : φ.Smooth := by
    have h1 : (c.appLE ⊤ W le_top).hom.Smooth :=
      HasRingHomProperty.appLE @Smooth c hSm ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ (by simp)
    exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv.symm.bijective) h1
  have : Algebra.Smooth Ω Γ(C, W) := hφ
  exact GlobalTheory.isIntegrallyClosed_of_smooth Ω Γ(C, W)
end LateralTheory.E.E4.CurveCut.CoverPf
