-- Prove2me | solution 1 for GlobalTheory.HeckeSplitGen.conj_mkEF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:38:32.789073+00:00
-- url     : https://prove2.me/submissions/e1209d0f-9f1a-457c-b35b-8f2f13282013

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOne
import Theorems.hex_ae.hex_fe.Thm_Formalism_IndefR_Fin_U1_conj_mkE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSplitGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeckeSplitGen
theorem _root_.solution (σ : E →ₐ[F] E) (δ : E) (hδ : σ δ = -δ) (a b : AF F) :
    cAF σ (mkE (F := F) δ (AF F) a b) = mkE (F := F) δ (AF F) a (-b) :=
  conj_mkE σ δ hδ (AF F) a b
end GlobalTheory.HeckeSplitGen
