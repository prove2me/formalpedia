-- Prove2me | solution 1 for GlobalTheory.LoopC.PairMean.pair_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:48:24.94147+00:00
-- url     : https://prove2.me/submissions/e0a24cf2-21a9-4f53-bfed-66f96c2df8c6

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_5b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMass
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_17.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopCountExponentBound
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_54.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMeanStatement
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthTransversalFlagsInfIsotropicEqBotStatement
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftedFlagLatticeChainSpansStatement
import Definitions.hex_ff.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairLatticeLeLiftedPairLatticeSupIsotropicStatement
import Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonSublatticeSmallDetStatement
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesBoundedDetLeSumStatement
import Definitions.hex_dd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XLamLeSmulSupXLamAdmissibleFlagStatement
import Definitions.hex_a3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormPosOnOrthLiftedFlagStatement
import Definitions.hex_c6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsometryUniqueOnOrthModIsotropicStatement
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPairMoveByIntegralUnipotentStatement
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSeenInDefiniteSpaceDetRankIndexStatement
import Definitions.hex_ba.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CntPrimLatticeImageIsometryStatement
import Definitions.hex_26.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeSizeZ
import Theorems.hex_9b.hex_36.Thm_GlobalTheory_LoopC_PairMean_seen_mono
import Theorems.hex_63.hex_bf.Thm_GlobalTheory_LoopC_PairMean_term_seen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_48.hex_d8.Thm_GlobalTheory_T_exists_common_sublattice_small_det
import Theorems.hex_90.hex_bb.Thm_GlobalTheory_T_latticeSeenInDefiniteSpace_det_rank_index
import Theorems.hex_a9.hex_49.Thm_GlobalTheory_T_liftedFlag_lattice_chain_spans
import Theorems.hex_3f.hex_20.Thm_GlobalTheory_T_orth_transversal_flags_inf_isotropic_eq_bot
import Theorems.hex_08.hex_42.Thm_GlobalTheory_T_pairLattice_le_liftedPairLattice_sup_isotropic
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PairMean
namespace GlobalTheory.LoopC.PairMean
theorem _root_.solution (D : D7) {T T' : D.host.E} (F : Fg D T) (Λ : LatV D) (hF : FixedHyp D Λ F)
    (hW : WHyp D F (Wsp D)) (hpos : IsPosDef (D.sp.X 0).hT) (hfg : (L0X D Λ F).FG)
    (hint : Formalism.HermitianLatticesTheory.IsIntegralLat (D.sp.X 0).hT (L0X D Λ F)) (Z' Z'' : GramM D) (s : ℕ) (hs : 1 ≤ s) (De : ℝ)
    (p : Trip D T') (hp : p ∈ PairSet D Λ T' F Z' Z'' s De) :
    ∃ P ∈ {P : LatW D | P ≤ L0X D Λ F ∧ rkW D P = D.R.k - s ∧ detW D P ≤ De},
      p.1 ∈ FrSet D Λ F T' Z' P ∧ p.2.1 ∈ FrSet D Λ F T' Z'' P := by
  obtain ⟨t1, t2, hpr, z1, z2, hs0, hd⟩ := hp
  obtain ⟨a1, a2, a3, a4⟩ := term_seen D F p.1 Λ hF hW t1
  obtain ⟨b1, b2, b3, b4⟩ := term_seen D F p.2.1 Λ hF hW t2
  obtain ⟨c1, -, c3⟩ := GlobalTheory.T.orth_transversal_flags_inf_isotropic_eq_bot _ _ _ _ _ Λ F p.1 hF.1 hF.2.2.1 t1.1.1 t1.1.2.2
  obtain ⟨-, d2, -, d4⟩ := GlobalTheory.T.liftedFlag_lattice_chain_spans _ _ _ _ _ Λ (gS D) F p.1 hF.1 hF.2.2.1 t1.1.1
  have hM : Mlat Λ F p.1 p.2.1 p.2.2 (gS D) ≤ La Λ (gS D) F p.1 := inf_le_left
  have hMH := hM.trans (d2.trans inf_le_right)
  obtain ⟨e1, e2, -⟩ := GlobalTheory.T.latticeSeenInDefiniteSpace_det_rank_index D T F _ hW c1 c3 _ _ hMH hMH
  have m1 := seen_mono D F (hM.trans le_sup_left)
  have m2 := seen_mono D F (GlobalTheory.T.pairLattice_le_liftedPairLattice_sup_isotropic _ _ _ _ _ Λ (gS D) F p.1 p.2.1 p.2.2 hpr)
  obtain ⟨P, q1, q2, q3, q4, q5⟩ := GlobalTheory.T.exists_common_sublattice_small_det D _ _ _ _ _ _ hpos hfg hint m1 m2 a1 b1 a2 b2 a3 b3
  refine ⟨P, ⟨q1.trans (m1.trans a1), ?_, ?_⟩, ⟨t1, z1, q2⟩, ⟨t2, z2, q3⟩⟩
  · rw [q4, e2, d4]
    unfold s0 at hs0
    omega
  · rw [e1, a4, b4] at q5
    exact q5.trans hd
end GlobalTheory.LoopC.PairMean
