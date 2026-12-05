-- Prove2me | solution 1 for GlobalTheory.T.relatively_ample_twist_difference
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:52:28.821981+00:00
-- url     : https://prove2.me/submissions/2ed64e65-9ce8-4952-a5bc-6cc2a7c8f7ee

import Mathlib
import Definitions.hex_c1.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativelyAmpleTwistDifference
import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_4f.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativelyAmpleTwistDifferenceStatement
import Theorems.hex_a4.hex_00.Thm_GlobalTheory_CompanionTheory_FormalAlg_relAmple_tw_of_roots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option maxHeartbeats 1000000
theorem solution : ∀ (R : Type) [CommRing R] (X : Over (Spec (CommRingCat.of R))) (Q : LB X.left) (m : ℕ) (ζ : Fin (m + 1) → LB.Sec Q), Q.IsLB → VeryAmpleBy X.hom Q ζ → ∀ (A C : LB X.left) (n : ℕ), 1 ≤ n → A.IsLB → C.IsLB → LBIso (pw A ((n + 1 : ℕ) : ℤ)) Q → LBIso (pw C (n : ℤ)) Q → RelAmple X (tw C A (-1)) := by
  first | exact @GlobalTheory.CompanionTheory.FormalAlg.relAmple_tw_of_roots | exact GlobalTheory.CompanionTheory.FormalAlg.relAmple_tw_of_roots | (intros; apply GlobalTheory.CompanionTheory.FormalAlg.relAmple_tw_of_roots <;> assumption)
