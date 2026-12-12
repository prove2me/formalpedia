-- Prove2me | solution 1 for GlobalTheory.ComplexAbVarSurj.surjective_of_surjective_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:44:13.012487+00:00
-- url     : https://prove2.me/submissions/a95ef4b2-b222-4dfa-a544-e947378a47f1

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_23.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfSurjectiveOnPoints
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_48.Thm_GlobalTheory_OpenSubgroupScheme_range_eq_univ
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ComplexAbVarSurj
namespace GlobalTheory.ComplexAbVarSurj
theorem _root_.solution : ∀ (A X : Over (Sp ℂ)) [GrpObj A] [GrpObj X] (ψ : A ⟶ X), IsAbelianScheme A → IsAbelianScheme X →
    (∀ y : 𝟙_ (Over (Sp ℂ)) ⟶ X, ∃ x : 𝟙_ (Over (Sp ℂ)) ⟶ A, x ≫ ψ = y) → Surjective ψ.left := by
  intro A X _ _ ψ hA hX h
  have hAp : IsProper A.hom := hA.proper
  have hXp : IsProper X.hom := hX.proper
  have : UniversallyClosed (ψ.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have : UniversallyClosed ψ.left := UniversallyClosed.of_comp_of_isSeparated ψ.left X.hom
  have hcl : IsClosed (Set.range ψ.left) := ψ.left.isClosedMap.isClosed_range
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let pt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  have hsub : closedPoints X.left ⊆ Set.range ψ.left := by
    intro z hz
    obtain ⟨x, hx⟩ := h (Over.homMk (pointOfClosedPoint (K := ℂ) X.hom z hz)
      (pointOfClosedPoint_comp (K := ℂ) X.hom z hz))
    refine ⟨x.left pt, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hx]
    exact pointOfClosedPoint_apply (K := ℂ) X.hom z hz pt
  have hall : Set.range ψ.left = Set.univ := by
    have := closure_mono hsub
    rw [closure_closedPoints, hcl.closure_eq] at this
    exact Set.eq_univ_of_univ_subset this
  exact ⟨Set.range_eq_univ.mp hall⟩
end GlobalTheory.ComplexAbVarSurj
