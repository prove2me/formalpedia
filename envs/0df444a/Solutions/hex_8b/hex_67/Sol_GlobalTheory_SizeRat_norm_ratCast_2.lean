-- Prove2me | solution 2 for GlobalTheory.SizeRat.norm_ratCast
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:46:49.01149+00:00
-- url     : https://prove2.me/submissions/9339ce8b-e8df-4307-b57e-613be8ac069f

import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_1a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastRatCastAndExpRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
noncomputable section
open GlobalTheory GlobalTheory.SizeRat
theorem _root_.solution (l : ℕ) [Fact l.Prime] (q : ℚ) : ‖(q : ℂ_[l])‖ = (padicNorm l q : ℝ) := by
  have h : ((q : ℚ_[l]) : ℂ_[l]) = (q : ℂ_[l]) := by
    first
    | exact map_ratCast (algebraMap ℚ_[l] ℂ_[l]) q
    | exact (map_ratCast (algebraMap ℚ_[l] (PadicAlgCl l)) q ▸ map_ratCast (algebraMap (PadicAlgCl l) ℂ_[l]) q)
    | rfl
    | simp [Rat.cast_def]
  rw [← h, PadicComplex.norm_extends', Padic.eq_padicNorm]
