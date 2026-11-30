-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.single_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:46:02.759129+00:00
-- url     : https://prove2.me/submissions/f99d55c2-d95a-4817-8128-10fbdd1da316

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
  {Lt : Letters (Fin N)} {B : Fin N → ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution
    (hspan : Submodule.span O {G | ∃ P : PPath r N Lt B, ∃ I : ℤ → Finset (Fin r), IsSt P.mu I ∧ G = Psi O P.mu I} =
      Pol O r B)
    (hA3 : ∀ th M : Fin N → ℤ, Formalism.MainNotions.CovariantDegrees.A3at O N r Lt B th M) (Bd : ℤ)
    (hBd : ∀ (P : PPath r N Lt B) (I : ℤ → Finset (Fin r)), IsSt P.mu I → ∀ i a, -Bd ≤ P.mu i a ∧ P.mu i a ≤ Bd)
    (i : Fin N) (Mz : ℤ) (G : MvPolynomial (Fin N × Fin r) O) (hG : G ∈ Pol O r B) :
    lam1S Lt {j | j ≤ i} G ≤ ((Mz : ℤ) : WithBot ℤ) ↔
      G ∈ Submodule.span O ((fun x : TIdx r N Lt B => Psi O x.1.1.mu x.1.2) '' {x | x.1.1.mu i.succ 0 ≤ Mz}) := by
  have hall : ∀ i' : Fin N, (((-Bd : ℤ)) : WithTop ℤ) ≤ valS Lt {j | j ≤ i'} G ∧
      lam1S Lt {j | j ≤ i'} G ≤ ((Bd : ℤ) : WithBot ℤ) := by
    have h := hA3 (fun _ => -Bd) (fun _ => Bd)
    unfold Formalism.MainNotions.CovariantDegrees.A3at at h
    have hmem : G ∈ (Submodule.span O {G | ∃ P : PPath r N Lt B, ∃ I : ℤ → Finset (Fin r), IsSt P.mu I ∧
        (∀ i : Fin N, (fun _ => -Bd) i ≤ P.mu i.succ (lastIdx r) ∧ P.mu i.succ 0 ≤ (fun _ => Bd) i) ∧
          G = Psi O P.mu I} : Set _) := by
      rw [← hspan] at hG
      refine Submodule.span_mono ?_ hG
      rintro _ ⟨P, I, h1, rfl⟩
      exact ⟨P, I, h1, fun i => ⟨(hBd P I h1 _ _).1, (hBd P I h1 _ _).2⟩, rfl⟩
    rw [← h] at hmem
    exact hmem.2
  have h := hA3 (fun _ => -Bd) (fun i' => if i' = i then Mz else Bd)
  unfold Formalism.MainNotions.CovariantDegrees.A3at at h
  constructor
  · intro hl
    have h1 : G ∈ {G : MvPolynomial (Fin N × Fin r) O | G ∈ Pol O r B ∧ ∀ i' : Fin N,
        (((fun _ => -Bd) i' : ℤ) : WithTop ℤ) ≤ valS Lt {j | j ≤ i'} G ∧
          lam1S Lt {j | j ≤ i'} G ≤ (((fun i' => if i' = i then Mz else Bd) i' : ℤ) : WithBot ℤ)} := by
      refine ⟨hG, fun i' => ⟨(hall i').1, ?_⟩⟩
      by_cases hi : i' = i
      · subst hi; simpa using hl
      · simpa [hi] using (hall i').2
    rw [h] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨P, I, h1, h2, rfl⟩
    exact ⟨⟨(P, I), h1⟩, by simpa using (h2 i).2, rfl⟩
  · intro hs
    have h1 : G ∈ (Submodule.span O {G | ∃ P : PPath r N Lt B, ∃ I : ℤ → Finset (Fin r), IsSt P.mu I ∧
        (∀ i' : Fin N, (fun _ => -Bd) i' ≤ P.mu i'.succ (lastIdx r) ∧
          P.mu i'.succ 0 ≤ (fun i' => if i' = i then Mz else Bd) i') ∧ G = Psi O P.mu I} : Set _) := by
      refine Submodule.span_mono ?_ hs
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x.1.1, x.1.2, x.2, fun i' => ⟨(hBd x.1.1 x.1.2 x.2 _ _).1, ?_⟩, rfl⟩
      by_cases hi : i' = i
      · subst hi; simpa using hx
      · simpa [hi] using (hBd x.1.1 x.1.2 x.2 i'.succ 0).2
    rw [← h] at h1
    simpa using (h1.2 i).2
end Formalism.MainNotions.ColumnSystems.Pf
