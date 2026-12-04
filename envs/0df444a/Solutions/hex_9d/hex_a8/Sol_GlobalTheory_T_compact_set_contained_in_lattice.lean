-- Prove2me | solution 1 for GlobalTheory.T.compact_set_contained_in_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:00:17.628331+00:00
-- url     : https://prove2.me/submissions/0893b39c-6ca0-4edb-a22f-a7cfb140bc89

import Mathlib
import Definitions.hex_54.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSetContainedInLattice
import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_50.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSetContainedInLatticeStatement
import Theorems.hex_c6.hex_f5.Thm_GlobalTheory_CompanionTheory_AvgFree_exists_lattice_tupIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (O : Subring (Fv F v ⊗[F] E)), IsCompact (O : Set (Fv F v ⊗[F] E)) → IsOpen (O : Set (Fv F v ⊗[F] E)) → ∀ (n M : ℕ) (A : Set (Fin n → Fin M → (Fv F v ⊗[F] E))), IsCompact A → ∃ L : Submodule O (Fv F v ⊗[F] E), IsCompact (L : Set (Fv F v ⊗[F] E)) ∧ IsOpen (L : Set (Fv F v ⊗[F] E)) ∧ A ⊆ tupIn (Fv F v) (L : Set (Fv F v ⊗[F] E)) := by
  first | exact @GlobalTheory.CompanionTheory.AvgFree.exists_lattice_tupIn | exact GlobalTheory.CompanionTheory.AvgFree.exists_lattice_tupIn | (intros; apply GlobalTheory.CompanionTheory.AvgFree.exists_lattice_tupIn <;> assumption)
end _root_.GlobalTheory.T
