-- Prove2me | solution 1 for GlobalTheory.Mem.DfGen.subsingleton_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:46:58.817004+00:00
-- url     : https://prove2.me/submissions/11da0ff4-e386-4e57-b357-2664abf20a36

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_56.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandIns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DfGen
attribute [local instance] GlobalTheory.Mem.Col2.starE
namespace GlobalTheory.Mem.DfGen
theorem _root_.solution {k : ℕ} (h : k = 0) : Subsingleton (EuclideanSpace ℂ (Fin k)) := by
  subst h
  exact ⟨fun x y => by ext i; exact i.elim0⟩
end GlobalTheory.Mem.DfGen
