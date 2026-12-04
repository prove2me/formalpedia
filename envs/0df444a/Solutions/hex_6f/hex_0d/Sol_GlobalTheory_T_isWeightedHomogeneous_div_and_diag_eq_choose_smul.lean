-- Prove2me | solution 1 for GlobalTheory.T.isWeightedHomogeneous_div_and_diag_eq_choose_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:06:31.581831+00:00
-- url     : https://prove2.me/submissions/2ec8ac49-255a-495b-8486-f53c4c8cb309

import Mathlib
import Definitions.hex_5c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowDivRowWeight
import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_6d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosOkId
import Definitions.hex_ee.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowDivRowWeightStatement
import Theorems.hex_44.hex_0a.Thm_GlobalTheory_ValCmp_rowDiv_rowWeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO GlobalTheory.ValCmp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (r n : ℕ) (μ : Fin r → ℕ) (f : MvPolynomial (Fin r × Fin n) R), IsWeightedHomogeneous (rowW r n) f μ → (∀ (a b : Fin r) (k : ℕ), ∃ μ' : Fin r → ℕ, IsWeightedHomogeneous (rowW r n) (rowDiv R a b k f) μ') ∧ ∀ (a : Fin r) (k : ℕ), rowDiv R a a k f = ((μ a).choose k) • f := by
  first | exact @GlobalTheory.ValCmp.rowDiv_rowWeight | exact GlobalTheory.ValCmp.rowDiv_rowWeight | (intros; apply GlobalTheory.ValCmp.rowDiv_rowWeight <;> assumption)
end _root_.GlobalTheory.T
