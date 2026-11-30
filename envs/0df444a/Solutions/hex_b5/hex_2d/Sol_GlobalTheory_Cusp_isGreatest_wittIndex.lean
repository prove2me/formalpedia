-- Prove2me | solution 1 for GlobalTheory.Cusp.isGreatest_wittIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:19:08.000721+00:00
-- url     : https://prove2.me/submissions/467a15d6-482e-4501-b412-59bc2b8618ca

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (V : HSpace E)
namespace GlobalTheory.Cusp
theorem _root_.solution :
    IsGreatest {d | ∃ W : Submodule E V.V, W ≤ perp V W ∧ Module.finrank E W = d} (wittIndex V) :=
  have h : BddAbove {d | ∃ W : Submodule E V.V, W ≤ perp V W ∧ Module.finrank E W = d} :=
    ⟨Module.finrank E V.V, by rintro _ ⟨W, -, rfl⟩; exact W.finrank_le⟩
  ⟨Nat.sSup_mem ⟨_, ⊥, bot_le, rfl⟩ h, fun _ hd => le_csSup h hd⟩
end GlobalTheory.Cusp
