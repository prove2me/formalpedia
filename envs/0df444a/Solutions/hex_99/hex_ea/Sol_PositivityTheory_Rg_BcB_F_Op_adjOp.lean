-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Op.adjOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:43:33.183503+00:00
-- url     : https://prove2.me/submissions/d1a4cea2-c2c9-458b-bd12-736e115d05b5

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_7c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_LogSizeInv
import Theorems.hex_81.hex_31.Thm_PositivityTheory_Rg_BcB_F_Op_opOf_eq
import Theorems.hex_af.hex_e3.Thm_PositivityTheory_Rg_BcB_F_Op_test
import Theorems.hex_bd.hex_33.Thm_PositivityTheory_Rg_BcB_F_Op_rop
import Theorems.hex_52.hex_d7.Thm_PositivityTheory_Rg_BcB_F_Op_adjOk
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
open PositivityTheory.Rg.BcB.F.Op
attribute [local instance] bsG bsF
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (B : Block E)
namespace PositivityTheory.Rg.BcB.F.Op
theorem _root_.solution (h1 : OpEx) (h2 : MultAlg) (h3 : TensTest) (t : PT B) (ht : t.Ok) :
    t.adj.op = ContinuousLinearMap.adjoint t.op := by
  haveI := B.ha; haveI := B.hb
  have ha := h3 E B.a B.b B.μa B.μb B.Ma B.Mb B.κ t.ka t.kb t.va t.vb t.T t.ψ ht.ka ht.kb ht.ψ
  have hΦ : t.adj.Φ = adjM t.Φ := ha.2.symm
  have h := (h1 E B.a B.b B.D B.I).2 t.Φ t.Φ t.op t.op (test B h3 t ht) (test B h3 t ht) (rop B h1 h3 t ht)
    (rop B h1 h3 t ht)
  have htest : IsTestM (adjM t.Φ) := hΦ ▸ test B h3 t.adj (adjOk B h2 t ht)
  show B.opOf t.adj.Φ = _
  rw [hΦ]
  exact opOf_eq B h1 htest h.2.2
end PositivityTheory.Rg.BcB.F.Op
