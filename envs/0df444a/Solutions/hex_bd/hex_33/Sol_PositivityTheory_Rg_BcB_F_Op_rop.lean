-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Op.rop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:39.453323+00:00
-- url     : https://prove2.me/submissions/07c9d6fa-cc66-45db-86ae-862788ea465f

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_7c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_LogSizeInv
import Theorems.hex_af.hex_e3.Thm_PositivityTheory_Rg_BcB_F_Op_test
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists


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
theorem _root_.solution (h1 : OpEx) (h3 : TensTest) (t : PT B) (ht : t.Ok) : IsROp B.D t.Φ t.op := by
  have hex := ((h1 E B.a B.b B.D B.I).1 t.Φ (test B h3 t ht)).exists
  have e : B.opOf t.Φ = hex.choose := dif_pos hex
  show IsROp B.D t.Φ (B.opOf t.Φ)
  rw [e]
  exact hex.choose_spec
end PositivityTheory.Rg.BcB.F.Op
