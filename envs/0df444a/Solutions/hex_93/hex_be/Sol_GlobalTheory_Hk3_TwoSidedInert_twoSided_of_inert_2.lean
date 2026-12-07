-- Prove2me | solution 2 for GlobalTheory.Hk3.TwoSidedInert.twoSided_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:54:12.538912+00:00
-- url     : https://prove2.me/submissions/2252e74c-609e-43d9-a6f2-f2214ac39c82

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_77.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeterssonFormProportionalClassSumAllLevelsStatement
import Definitions.hex_f2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalThetaCorrespondenceInertPlaceOfHoweStatement
import Definitions.hex_f9.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHeckeStatement
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoSidedHeckePartnerInertPrime
import Theorems.hex_30.hex_33.Thm_GlobalTheory_Hk3_TwoSidedInert_dualC_dualC
import Theorems.hex_e7.hex_ff.Thm_GlobalTheory_Hk3_TwoSidedInert_exists_down
import Theorems.hex_ed.hex_20.Thm_GlobalTheory_Hk3_TwoSidedInert_exists_up
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_bb.hex_86.Thm_GlobalTheory_T_matchE_of_chainStep_matches
import Theorems.hex_25.hex_90.Thm_GlobalTheory_T_sphericalThetaCorrespondence_inertPlace_of_howe
import Theorems.hex_1a.hex_13.Thm_GlobalTheory_T_thetaLiftGoodProjector_intertwines_matchedHecke
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.TwoSidedInert
namespace GlobalTheory.Hk3.TwoSidedInert
theorem _root_.solution : HoweUnram → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Chain.LiftInteg D → Core R F → SchurAll R → ∀ t P, Good R t P → conjPl P = P → FixAll R t P → TwoSided R t P := by
  intro hHowe D G _ _ Pl0 T A Ks _ _ _ R F hLift hCore hSchur t P hGood hconj hFix

  have hY : ∀ k, k + 1 < D.R.m → SphCorr R.ψ (R.ωY t k) P := fun k hk =>
    GlobalTheory.T.sphericalThetaCorrespondence_inertPlace_of_howe hHowe R.ψ _ _ _ _ (R.ωY t k) P (hCore.chain.ωY t k hk) hconj (hFix.1 k hk)
  have hX : SphCorr R.ψ (R.ωX t) P :=
    GlobalTheory.T.sphericalThetaCorrespondence_inertPlace_of_howe hHowe R.ψ _ _ _ _ (R.ωX t) P (hCore.chain.ωX t) hconj hFix.2.1
  have hP : ∀ i, SphCorr R.ψ (R.ωP i t) P := fun i =>
    GlobalTheory.T.sphericalThetaCorrespondence_inertPlace_of_howe hHowe R.ψ _ _ _ _ (R.ωP i t) P (hCore.thP.ωP i t) hconj (hFix.2.2 i)
  refine ⟨⟨fun cX => ?_, fun c0 => ?_⟩, fun i => ⟨fun cV => ?_, fun cW => ?_⟩⟩
  ·
    obtain ⟨cm, hcm⟩ := hX.2.1 (dualC cX)
    obtain ⟨cs, hcs, hQ⟩ := exists_down
      (fun k c c' => k + 1 < D.R.m → Match R.ψ (R.ωY t k) P c (dualC c'))
      (fun k c' => by
        by_cases hk : k + 1 < D.R.m
        · exact ((hY k hk).2.1 (dualC c')).imp fun c hc _ => hc
        · exact ⟨c', fun h => absurd h hk⟩) (D.R.m - 1) cm
    refine ⟨cs 0, GlobalTheory.T.matchE_of_chainStep_matches R F hLift hCore hSchur t P hGood hFix cX cs ?_ fun k hk => ?_⟩
    · rw [hcs]; exact hcm
    · exact hQ k (by omega) hk
  ·
    obtain ⟨cs, hcs0, hQ⟩ := exists_up
      (fun k c c' => k + 1 < D.R.m → Match R.ψ (R.ωY t k) P c (dualC c'))
      (fun k c => by
        by_cases hk : k + 1 < D.R.m
        · obtain ⟨cT, hcT⟩ := (hY k hk).2.2 c
          exact ⟨dualC cT, fun _ => by rw [dualC_dualC]; exact hcT⟩
        · exact ⟨c, fun h => absurd h hk⟩) c0
    obtain ⟨cT, hcT⟩ := hX.2.2 (cs (D.R.m - 1))
    refine ⟨dualC cT, ?_⟩
    rw [← hcs0]
    refine GlobalTheory.T.matchE_of_chainStep_matches R F hLift hCore hSchur t P hGood hFix (dualC cT) cs ?_ fun k hk => hQ k hk
    rw [dualC_dualC]; exact hcT
  · obtain ⟨cW, hcW⟩ := (hP i).2.2 (dualC cV)
    exact ⟨cW, GlobalTheory.T.thetaLiftGoodProjector_intertwines_matchedHecke R F hCore hSchur i t P hGood (hFix.2.2 i) cV cW hcW⟩
  · obtain ⟨cS, hcS⟩ := (hP i).2.1 cW
    refine ⟨dualC cS, GlobalTheory.T.thetaLiftGoodProjector_intertwines_matchedHecke R F hCore hSchur i t P hGood (hFix.2.2 i) (dualC cS) cW ?_⟩
    rw [dualC_dualC]; exact hcS
end GlobalTheory.Hk3.TwoSidedInert
