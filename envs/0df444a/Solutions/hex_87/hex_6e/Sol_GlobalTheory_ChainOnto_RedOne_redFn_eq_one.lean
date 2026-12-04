-- Prove2me | solution 1 for GlobalTheory.ChainOnto.RedOne.redFn_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:38:17.878+00:00
-- url     : https://prove2.me/submissions/090283c8-b990-4e8f-9ae3-01c4abb952bb

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_dd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DatumLevelHyperspecialOffFinitePlaces
import Definitions.hex_84.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeReductionEqOneOfLocalComponentOne
import Theorems.hex_f0.hex_68.Thm_GlobalTheory_FinZeta_LevelOff_redFn_eq_one_of_proj
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.RedOne
namespace GlobalTheory.ChainOnto.RedOne
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (g : GA D V) (PP : Pl D.host.E), Lev.finE V g ∈ Formalism.L2.DIV.St β → GlobalTheory.AdelicU.proj D.sp.cm.sig V.gram (PP.under (𝓞 D.host.F)) g = 1 → Formalism.L2.DIV.redFn β PP (Lev.finE V g) = 1 := by
  intro D V β g PP hS h1
  classical
  exact GlobalTheory.FinZeta.LevelOff.redFn_eq_one_of_proj β {PP.under (𝓞 D.host.F)} hS
    (fun v hv => by rw [Finset.mem_singleton] at hv; subst hv; exact h1) (Finset.mem_singleton_self _)
end GlobalTheory.ChainOnto.RedOne
