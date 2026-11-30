-- Prove2me | solution 1 for GlobalTheory.Mem.DivModel.Nu_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:15:36.261132+00:00
-- url     : https://prove2.me/submissions/8acff1a0-e4f4-43cc-a5b3-3457ae83a960

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
namespace GlobalTheory.Mem.DivModel
theorem _root_.solution {B : Base} {C : Cols B} {W : RowsRest B C} (V : DivStage B C W) (u : B.Word) :
    Module.finrank B.LL (V.div.Nu u).V = (C.mem u).A.du := by
  have h1 := Module.finrank_eq_card_basis (V.div.Nu u).b
  have h2 := Module.finrank_eq_card_basis (Module.Basis.mk (V.jN_basis u).1 (le_of_eq (V.jN_basis u).2.symm))
  have h3 : Module.finrank ℂ (W.Mu u) = (C.mem u).A.du := (W.eMu u).finrank_eq
  omega
end GlobalTheory.Mem.DivModel
