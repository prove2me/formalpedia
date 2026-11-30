-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.BdSqProof.sg_erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:38:37.952654+00:00
-- url     : https://prove2.me/submissions/a3923ab5-303a-4aa9-8f19-6ea5f8b97a85

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Theorems.hex_61.hex_24.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_tw_mul_self
import Theorems.hex_c5.hex_e6.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sg_insert
import Theorems.hex_63.hex_7d.Thm_CompanionTheory_D_LK_Car_sg_insert
import Theorems.hex_4c.hex_6e.Thm_CompanionTheory_D_LK_Car_tw_mul_self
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
namespace GlobalTheory.CompanionTheory.RealMult.BdSqProof
theorem _root_.solution (i : Ix n) {j : Ix n} {A : Finset (Ix n)} (h : j ∈ A) :
    sgR i (A.erase j) = tw i j * sgR i A := by
  have h1 := sg_insert i (Finset.notMem_erase j A)
  rw [Finset.insert_erase h] at h1
  rw [h1, ← mul_assoc, tw_mul_self, one_mul]
end GlobalTheory.CompanionTheory.RealMult.BdSqProof
