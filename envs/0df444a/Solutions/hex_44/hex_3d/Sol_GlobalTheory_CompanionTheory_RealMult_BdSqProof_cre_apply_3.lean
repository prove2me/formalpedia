-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.RealMult.BdSqProof.cre_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:17.554285+00:00
-- url     : https://prove2.me/submissions/7dc30f52-f0db-4f64-baa5-7093ece1b059

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Theorems.hex_36.hex_90.Thm_CompanionTheory_D_LK_Car_cre_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.BdSqProof
open GlobalTheory.CompanionTheory.RealMult
open CompanionTheory.D.LK (Pos key tc)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (i : Ix n) (x : Cr n V) (A : Finset (Ix n)) :
    creR i x A = if i ∈ A then sgR i A • x (A.erase i) else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold creR; try unfold sgR; try unfold A.erase; first | rfl | simp_all | ring | omega | grind | aesop)
