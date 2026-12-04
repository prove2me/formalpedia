-- Prove2me | solution 1 for GlobalTheory.CentCpt.isCompact_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:33:08.02306+00:00
-- url     : https://prove2.me/submissions/b117145a-fa66-4f28-9fbd-39e98bbba3db

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfSubsetCpt
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_05.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEntriesIsCompact
import Definitions.hex_ac.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetTwistedCentralizerElliptic
import Theorems.hex_6b.hex_2c.Thm_GlobalTheory_BoundedUnitsCompact_isCompact_bounded_units
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct Pointwise
open GlobalTheory GlobalTheory.CentCpt
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] {n : ℕ}
namespace GlobalTheory.CentCpt
theorem _root_.solution [ProperSpace F] (M : ℝ) :
    IsCompact {g : GL (Fin n) F | (∀ i j, ‖(g : Matrix (Fin n) (Fin n) F) i j‖ ≤ M) ∧
      ∀ i j, ‖((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j‖ ≤ M} := by
  first
  | exact @_root_.GlobalTheory.BoundedUnitsCompact.isCompact_bounded_units
  | exact _root_.GlobalTheory.BoundedUnitsCompact.isCompact_bounded_units
  | (apply _root_.GlobalTheory.BoundedUnitsCompact.isCompact_bounded_units <;> assumption)
  | (intros; apply _root_.GlobalTheory.BoundedUnitsCompact.isCompact_bounded_units <;> assumption)
  | (intros; apply @_root_.GlobalTheory.BoundedUnitsCompact.isCompact_bounded_units <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.BoundedUnitsCompact.isCompact_bounded_units ..)
end GlobalTheory.CentCpt
