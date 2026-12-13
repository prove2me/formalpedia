-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.XX_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:31:00.84591+00:00
-- url     : https://prove2.me/submissions/c5f3542f-7dc1-4a56-b213-536f6a33f436

import Mathlib
import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
variable [NeZero J] [NeZero r]
theorem solution (Dt : SignedChainData p O r J) (F : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) :
    Dt.XX F ↔ XXg Dt Dt.d Dt.th Dt.thL F := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Dt.XX; try unfold XXg; try unfold Dt.d; first | tauto | simp_all | grind | aesop)
