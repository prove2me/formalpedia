-- Prove2me | solution 1 for GlobalTheory.PMon.Model.ks_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:31:59.544915+00:00
-- url     : https://prove2.me/submissions/a048d7da-b35b-440b-a9df-56b52ff4adbb

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PotentiallySemistableCyclotomicSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Model
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.PMon.Model
theorem _root_.solution (x : ℚ_[l]) : ks P (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) x) = Polynomial.C (algebraMap ℚ_[l] P.R.B x) := by
  change Polynomial.C (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) x)) = _
  rw [← IsScalarTower.algebraMap_apply]
end GlobalTheory.PMon.Model
