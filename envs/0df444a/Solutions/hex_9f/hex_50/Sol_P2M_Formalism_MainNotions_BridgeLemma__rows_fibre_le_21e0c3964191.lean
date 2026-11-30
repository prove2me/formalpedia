-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_fibre_le_21e0c3964191
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:32.577844+00:00
-- url     : https://prove2.me/submissions/25eeec01-5a85-4dd9-b019-9eb509ab0adb

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Theorems.hex_82.hex_8f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_25.hex_34.Thm_Formalism_MainNotions_S_Lem_Cnt_PEqv_refl
import Theorems.hex_e4.hex_0e.Thm_Formalism_MainNotions_S_Lem_Cnt_card_le_cntCl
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {X}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (Z' Z'' : GramM D) (s : ℕ) (De : ℝ) (Λ : LatV D) (S : Finset (D.s.Pair u u'))
    (hS : ∀ p ∈ S, X.abelian₂ (D.s.pfst p) = Λ ∧ D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧
      ZEquiv (termGramMatrix X (D.s.pfst p)) Z' ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) Z'' ∧ D.s.s0 p = s ∧ pairDeterminant X p ≤ De) :
    ((S.card : ℕ) : ℕ∞) ≤ cntPairs D Λ ((Tu D u' : ℕ) : D.host.E) (lf D Y.F0) Z' Z'' s De := by
  have hmem : ∀ p ∈ S,
      pairToTriple X p ∈ PairSet D Λ ((Tu D u' : ℕ) : D.host.E) (lf D Y.F0) Z' Z'' s De := by
    intro p hp
    obtain ⟨hΛ, hG1, hG2, hZ1, hZ2, hs, hDe⟩ := hS p hp
    have hΛ2 : X.abelian₂ (D.s.psnd p) = Λ := (X.16 p).symm.trans hΛ
    have hfl : X.fl (D.s.pfst p) = lf D Y.F0 := Y.fl_eq _
    have hfl2 : X.fl (D.s.psnd p) = lf D Y.F0 := Y.fl_eq _
    simp only [PairSet, pairToTriple, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hΛ]
      exact rows_isTermF Y _ hG1
    · rw [← hΛ2]
      exact rows_isTermF Y _ hG2
    · rw [← hΛ, ← hfl]
      exact X.19 p
    · rw [← hfl]
      exact hZ1
    · rw [← hfl2]
      exact hZ2
    · rw [← hΛ, ← hfl, ← X.20 p]
      exact hs
    · rw [← hΛ, ← hfl]
      exact hDe
  have hinj : ∀ i j : S, PEqv D Λ (lf D Y.F0) (pairToTriple X i.1) (pairToTriple X j.1) → i = j := by
    intro i j h
    apply Subtype.ext
    refine Y.pair_inj _ _ ?_ ?_
    · rw [(hS i.1 i.2).1, (hS j.1 j.2).1]
    · rw [(hS i.1 i.2).1]
      exact h
  have key := Formalism.MainNotions.S.Lem.Cnt.card_le_cntCl (PairSet D Λ ((Tu D u' : ℕ) : D.host.E) (lf D Y.F0) Z' Z'' s De)
    (PEqv D Λ (lf D Y.F0)) (fun a _ => Formalism.MainNotions.S.Lem.Cnt.PEqv_refl D Λ _ a) (fun i : S => pairToTriple X i.1)
    (fun i => hmem i.1 i.2) hinj
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at key
  exact key
end Formalism.MainNotions.BridgeLemma₂
