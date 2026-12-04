-- Prove2me | solution 1 for GlobalTheory.T.squareNu_inv_unramified_over_inert_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:39:26.108071+00:00
-- url     : https://prove2.me/submissions/7a15ddff-e5bc-4225-8452-d902ae84b592

import Mathlib
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuInvUnramifiedOverInertPrime
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuInvUnramifiedOverInertPrimeStatement
import Theorems.hex_d4.hex_e5.Thm_GlobalTheory_FunObj_SqNum_nuH_inv_unrAt_of_inertQ
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}, L.Is μ₀ → ∀ (G : GridData L sc) (i j : Fin D.R.m) (P : HeightOneSpectrum (𝓞 D.host.E)), (∃ q : ℕ, q.Prime ∧ InertQ D q ∧ ((q : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) → (nuH G μ₀ i j)⁻¹.UnrAt P := by
  first | exact @GlobalTheory.FunObj.SqNum.nuH_inv_unrAt_of_inertQ | exact GlobalTheory.FunObj.SqNum.nuH_inv_unrAt_of_inertQ | (intros; apply GlobalTheory.FunObj.SqNum.nuH_inv_unrAt_of_inertQ <;> assumption)
end _root_.GlobalTheory.T
