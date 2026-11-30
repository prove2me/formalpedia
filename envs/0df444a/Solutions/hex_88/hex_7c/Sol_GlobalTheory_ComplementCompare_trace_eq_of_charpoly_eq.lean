-- Prove2me | solution 1 for GlobalTheory.ComplementCompare.trace_eq_of_charpoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:09:51.436133+00:00
-- url     : https://prove2.me/submissions/d646a551-2049-4238-9805-82809d04004c

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_e6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLinearEquivOfCharpolyEq
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceCoefficientRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ComplementCompare
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke
variable {k Γ : Type} [Field k] [Group Γ]
variable {O : Type} [CommRing O] [IsDomain O]
omit [IsDomain O]
namespace GlobalTheory.ComplementCompare
theorem _root_.solution [Nontrivial O] {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m O) (B : Matrix n n O) (h : A.charpoly = B.charpoly) :
    A.trace = B.trace := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, h]
end GlobalTheory.ComplementCompare
