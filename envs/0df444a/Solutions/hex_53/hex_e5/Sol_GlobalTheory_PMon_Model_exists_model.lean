-- Prove2me | solution 1 for GlobalTheory.PMon.Model.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:15:54.619954+00:00
-- url     : https://prove2.me/submissions/f7b40b47-5336-49ce-b69c-b63b86cc3b96

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PotentiallySemistableCyclotomicSum
import Theorems.hex_ea.hex_4e.Thm_GlobalTheory_PMon_Model_isRat_cycSum
import Theorems.hex_e6.hex_8e.Thm_GlobalTheory_PMon_Model_framed_cycSum
import Theorems.hex_3c.hex_a8.Thm_GlobalTheory_PMon_Model_deRham_cyclotomicSum
import Theorems.hex_70.hex_a1.Thm_GlobalTheory_PMon_Model_potentiallySemistable_cyclotomicSum
import Theorems.hex_cd.hex_29.Thm_GlobalTheory_PMon_Model_not_splits_one
import Theorems.hex_0a.hex_ad.Thm_GlobalTheory_PMon_Model_cyc_ne_one
import Theorems.hex_08.hex_59.Thm_GlobalTheory_PMon_Model_exists_ext
import Theorems.hex_9f.hex_dc.Thm_GlobalTheory_MemLoc_FrobLaws_exists_ext
import Theorems.hex_95.hex_95.Thm_GlobalTheory_MemLoc_exists_locPrime_tied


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
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.PMon.Model
theorem _root_.solution (l : ℕ) [Fact l.Prime] {r : ℕ} (hr : 0 < r) :
    ∃ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) ∧
    ∃ (K : FinExt l) (ρ : ↥(GK K) →* GL (Fin 1) ↥(MaximalUnramifiedExtension l)), ρ ≠ 1 ∧ IsRat r ρ ∧ AdmDR P ρ ∧ AdmSt P ρ ∧
      Framed P ρ (fun (_ : Fin r) _ => 1) ∧ ¬ Splits r ρ := by
  obtain ⟨P, AI, hT⟩ := GlobalTheory.MemLoc.exists_locPrime_tied l
  obtain ⟨K, hK⟩ := exists_ext (l := l) hr
  exact ⟨P, AI, hT, K, _, cyc_ne_one P K, isRat_cycSum P hr hK _, deRham_cyclotomicSum P K _, potentiallySemistable_cyclotomicSum P K _,
    framed_cycSum P K _ r, not_splits_one r _⟩
end GlobalTheory.PMon.Model
