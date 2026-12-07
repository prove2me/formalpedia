-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.blkComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:49:53.857095+00:00
-- url     : https://prove2.me/submissions/676f8560-8ec6-4e99-9ebc-0b9ab825a40d

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_7c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_LogSizeInv
import Theorems.hex_12.hex_ef.Thm_PositivityTheory_Rg_BcB_F_Op_mulOp
import Theorems.hex_f0.hex_70.Thm_PositivityTheory_Rg_BcB_F_Op_commPhi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution (h1 : OpEx) (h2 : MultAlg) (h3 : TensTest) (h4 : TensMul) : BlockPureTensorsCommute := by
  intro E _ _ _ B t t' ht ht' hψ
  show t.op * t'.op = t'.op * t.op
  rw [← Op.mulOp B h1 h3 h4 t t' ht ht', ← Op.mulOp B h1 h3 h4 t' t ht' ht]
  exact congrArg B.opOf (Op.commPhi B h2 t t' ht ht' hψ)
end PositivityTheory.Rg.BcB.F
