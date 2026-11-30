-- Prove2me | solution 1 for hasPolychromColouring_mBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:50:38.180038+00:00
-- url     : https://prove2.me/submissions/7b4f2bab-87f3-41d4-9809-c00fdaef8607

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.NNRat.Floor
import Mathlib.Tactic.Rify
import Definitions.hex_6b.hex_30.Def_Polychromatic_Colouring
import Definitions.hex_e3.hex_11.Def_Polychromatic_Compactness
import Definitions.hex_77.hex_49.Def_Polychromatic_LocalLemma
import Definitions.hex_ec.hex_cf.Def_Polychromatic_Existence
import Theorems.hex_5a.hex_3b.Thm_exists_of_le
import Theorems.hex_ff.hex_a4.Thm_polychromColouringBound_mono
import Theorems.hex_78.hex_5f.Thm_linear_le_mBound
import Theorems.hex_9e.hex_b2.Thm_polychromColouringBound_mBound

set_option autoImplicit true
open Finset
open Pointwise
variable {G : Type*} [AddCommGroup G]
open MeasureTheory ProbabilityTheory
open Real
open Asymptotics Filter Topology
theorem _root_.solution {S : Finset G} {k : ℕ} (hk : 4 ≤ k) (hS : mBound k ≤ #S) :
    HasPolychromColouring (Fin k) S := by
  have h2S : 2 ≤ #S := by
    grw [← hS, ← linear_le_mBound, ← hk]
    norm_num
  apply exists_of_le rfl (mod_cast h2S) (by grind)
  apply polychromColouringBound_mono (by lia) _ hS (polychromColouringBound_mBound hk)
  · linear_combination linear_le_mBound (k := k)
