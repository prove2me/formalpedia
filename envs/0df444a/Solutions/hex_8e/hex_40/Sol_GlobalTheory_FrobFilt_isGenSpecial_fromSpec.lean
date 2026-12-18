-- Prove2me | solution 1 for GlobalTheory.FrobFilt.isGenSpecial_fromSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:31:15.276501+00:00
-- url     : https://prove2.me/submissions/e3cc65a6-1ecf-4909-b956-ba1396c5ecdd

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_d3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExistsStatement
import Definitions.hex_89.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelFrobeniusNoEmbedding
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_8b.hex_f8.Thm_GlobalTheory_Specialise_specializes_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_68.hex_72.Thm_GlobalTheory_mem_minimalPrimes_span_singleton_of_height_eq_one
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.FrobFilt
open TopologicalSpace
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : GlobalTheory.Vert.Model O}
namespace GlobalTheory.FrobFilt
theorem _root_.solution {W : B.X.Opens} (hW : IsAffineOpen W) [Nonempty W] {a : Γ(B.X, W)}
    (ha : a ≠ 0) (hD : B.X.basicOpen a = W ⊓ B.gen) (q : PrimeSpectrum Γ(B.X, W))
    (hq : q.asIdeal.height = 1) (haq : a ∈ q.asIdeal) : IsGenSpecial B (hW.fromSpec q) := by
  haveI : IsNoetherianRing Γ(B.X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have key : ∀ r : PrimeSpectrum Γ(B.X, W), hW.fromSpec r ∈ B.gen ↔ a ∉ r.asIdeal := fun r => by
    have h1 : hW.fromSpec r ∈ B.X.basicOpen a ↔ a ∉ r.asIdeal := by
      change r ∈ hW.fromSpec ⁻¹ᵁ B.X.basicOpen a ↔ _
      rw [hW.fromSpec_preimage_basicOpen]
      rfl
    have h2 : hW.fromSpec r ∈ W := by
      have : hW.fromSpec r ∈ Set.range hW.fromSpec := ⟨r, rfl⟩
      rwa [hW.range_fromSpec] at this
    rw [← h1, hD]
    exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩
  refine ⟨fun h => (key q).1 h haq, fun y hy hyx => ?_⟩
  have hx : hW.fromSpec q ∈ W := by
    have : hW.fromSpec q ∈ Set.range hW.fromSpec := ⟨q, rfl⟩
    rwa [hW.range_fromSpec] at this
  have hyW : y ∈ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    exact hyx.mem_open W.isOpen hx
  obtain ⟨r, rfl⟩ := hyW
  have hle : r.asIdeal ≤ q.asIdeal := (PrimeSpectrum.le_iff_specializes r q).2
    (hW.fromSpec.isOpenEmbedding.isInducing.specializes_iff.1 hyx)
  have har : a ∈ r.asIdeal := by
    by_contra h
    exact hy ((key r).2 h)
  have hge := (mem_minimalPrimes_span_singleton_of_height_eq_one hq ha haq).2
    ⟨r.isPrime, (Ideal.span_singleton_le_iff_mem _).2 har⟩ hle
  rw [show r = q from PrimeSpectrum.ext (le_antisymm hle hge)]
end GlobalTheory.FrobFilt
