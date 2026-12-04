-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AvgFree.goodT_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:58:20.325468+00:00
-- url     : https://prove2.me/submissions/bb2df7c0-bfeb-402c-b268-413aaabc5bab

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_74.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeVolumeOrderData
import Theorems.hex_0e.hex_87.Thm_GlobalTheory_CompanionTheory_AvgFree_isOpen_tupIn_of_isOpen
import Theorems.hex_87.hex_0a.Thm_GlobalTheory_CompanionTheory_AvgFree_isOpen_nearNF
import Theorems.hex_02.hex_2c.Thm_GlobalTheory_CompanionTheory_AvgFree_isClosed_nearNF
import Theorems.hex_9f.hex_a6.Thm_GlobalTheory_CompanionTheory_AvgFree_isCompact_tupIn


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace (R ⊗[F] E)] [IsTopologicalRing (R ⊗[F] E)]
namespace GlobalTheory.CompanionTheory.AvgFree
theorem _root_.solution [T2Space (R ⊗[F] E)] {M n : ℕ} {O L : Set (R ⊗[F] E)} (hO : IsCompact O)
    (hLc : IsCompact L) (hLo : IsOpen L) (S : Finset ((R ⊗[F] E)ˣ × (R ⊗[F] E))) (j : ℕ) :
    IsCompact (goodT (M := M) (n := n) R O L S j) ∧ IsOpen (goodT (M := M) (n := n) R O L S j) := by
  constructor
  · refine (isCompact_tupIn R hLc).diff ?_
    exact isOpen_biUnion fun p _ => isOpen_nearNF R O hLo p.1 j
  · refine (isOpen_tupIn_of_isOpen R hLo).sdiff ?_
    exact S.finite_toSet.isClosed_biUnion fun p _ => isClosed_nearNF R hO hLc _ j
end GlobalTheory.CompanionTheory.AvgFree
