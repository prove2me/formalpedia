-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.blkOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:53:53.031031+00:00
-- url     : https://prove2.me/submissions/2c9b3960-51fe-4e72-bc9d-fa960f0fbfff

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_7c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_LogSizeInv
import Theorems.hex_af.hex_e3.Thm_PositivityTheory_Rg_BcB_F_Op_test
import Theorems.hex_bd.hex_33.Thm_PositivityTheory_Rg_BcB_F_Op_rop
import Theorems.hex_2c.hex_08.Thm_PositivityTheory_Rg_BcB_F_Op_mulOk
import Theorems.hex_12.hex_ef.Thm_PositivityTheory_Rg_BcB_F_Op_mulOp
import Theorems.hex_52.hex_d7.Thm_PositivityTheory_Rg_BcB_F_Op_adjOk
import Theorems.hex_99.hex_ea.Thm_PositivityTheory_Rg_BcB_F_Op_adjOp
import Theorems.hex_a6.hex_83.Thm_PositivityTheory_Rg_BcB_F_Op_mulVal
import Theorems.hex_d0.hex_0b.Thm_PositivityTheory_Rg_BcB_F_Op_adjValEq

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
theorem _root_.solution (h1 : OpEx) (h2 : MultAlg) (h3 : TensTest) (h4 : TensMul) : BlockOperatorsProductAdjoint := by
  intro E _ _ _ B t t' ht ht'
  exact ⟨Op.test B h3 t ht, Op.rop B h1 h3 t ht, Op.mulOk B h2 h4 t t' ht ht', Op.mulOp B h1 h3 h4 t t' ht ht',
    Op.adjOk B h2 t ht, Op.adjOp B h1 h2 h3 t ht, Op.mulVal B t t', Op.adjValEq B h2 t ht⟩
end PositivityTheory.Rg.BcB.F
