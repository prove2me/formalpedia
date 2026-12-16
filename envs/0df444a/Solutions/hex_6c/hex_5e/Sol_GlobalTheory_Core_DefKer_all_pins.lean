-- Prove2me | solution 1 for GlobalTheory.Core.DefKer.all_pins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:14:14.501564+00:00
-- url     : https://prove2.me/submissions/59b9954e-0872-4e72-a46a-b1fb94c5308e

import Mathlib
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTrueWith
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerEntTiedWithEnt
import Definitions.hex_20.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntriesCompatibleTrueColumns
import Definitions.hex_db.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelChoicesStandardTrueColumns
import Definitions.hex_25.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfIsAllOfSame
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrXSPiAndVal
import Definitions.hex_18.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStdFStdLvC
import Definitions.hex_9f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsKerTie
import Theorems.hex_2c.hex_46.Thm_GlobalTheory_Core_DefKer_stdRd_keep
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_16.hex_7b.Thm_GlobalTheory_Mem_Col2_StdModel_stdKer_iff
import Theorems.hex_00.hex_7a.Thm_GlobalTheory_Mem_Col2_TC_k_pins_tie
import Theorems.hex_9b.hex_5a.Thm_GlobalTheory_Mem_Col2_TC_kerEntTied_true
import Theorems.hex_ff.hex_36.Thm_GlobalTheory_Mem_Col2_TC_kerEntTied_withEnt
import Theorems.hex_18.hex_29.Thm_GlobalTheory_Mem_Col2_TC_kernel_inputs
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace GlobalTheory.Core.DefKer
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (hP : TC.Pins B X) (hTw : I.IsTw) (l : I.Laws)
    (Z : TC.Later B (I.cols l))
    {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : G.Inst (I.rec7 l Z) L} {Gl : G.LatInst (I.rec7 l Z)} {K : G.Consts}
    {Y : DivX (I.rec7 l Z)} {cX : ExtraC} (ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX)
    (O : ∀ u a, GL3Theta.LiftObj (I.rec7 l Z) ((I.rec7 l Z).chTw u a)) (E : KerEnt (I.rec7 l Z) Y ex.tw) (hQ : I.QpIs Y.Qp)
    (hO : I.StdO l Z Y.Qp O) (hU : ∀ u a i, i < B.R.m → UnfIsAll (O u a) i) (hE : EntOk E O)
    (hS : ∀ u w h, ThAtServed (ex.ker u w h) E)
    (hC : ∃ (Pl : Examples₂.EntPl (I.rec7 l Z)) (Bs : PlaceMatrixFamily (I.rec7 l Z)) (h : KerEntHyp Pl O Bs Y ex.tw), E = kerEntC Pl O Bs h)
    (hpi : ex.errX.piT = X.piT) :
    ∃ t : KerEntTied ex, I.StdKer l Z t ∧ GlobalTheory.Pdv.StdRd I l Z t ∧ GlobalTheory.Pdv.IsEntC t ∧ t.Adapted ∧ t.TopPinned ∧ t.AAUnit ∧ t.UnfAll ∧
      t.ChTie ∧ t.MemSideU ∧ t.MtTwTie ∧ ∀ a, (t.cst a).sharp = true := by
  obtain ⟨t1, s1, o1, -, p1⟩ := kerEntTied_true I hOk hP l Z L hT Gi Gl K Y cX ex O E hQ hO hU hE hS
  obtain ⟨t0, s0, o0, e0, a0, -⟩ := kerEntTied_withEnt I l Z O E hE hS t1 s1 o1 p1
  obtain ⟨t, s, r, p, o, e⟩ := GlobalTheory.Core.DefKer.stdRd_keep I hOk l Z t0 ((StdModel.stdKer_iff I l Z t0).2 s0)
  obtain ⟨k1, k2⟩ := kernel_inputs I hOk hP l Z L hT Gi Gl K Y cX ex t s p hTw
  obtain ⟨c1, c2, c3, c4⟩ := k_pins_tie I hOk hP l Z L hT Gi Gl K Y cX ex t ((StdModel.stdKer_iff I l Z t).1 s) hpi
  refine ⟨t, s, r, ?_, ?_, p, k1, k2, c1, c2, c3, c4⟩
  · unfold GlobalTheory.Pdv.IsEntC
    rw [o, e, o0, e0]
    exact hC
  · unfold KerEntTied.Adapted at a0 ⊢
    rw [o, e]
    exact a0
end GlobalTheory.Core.DefKer
