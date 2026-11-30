-- Prove2me | solution 1 for GlobalTheory.T.commute_of_commute_cyclic_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:25:10.093305+00:00
-- url     : https://prove2.me/submissions/345856cb-fa64-4efd-819a-b9cf039696a4

import Mathlib
import Definitions.hex_7a.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteOfCommuteCyclicMatrix
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_d3.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteOfCommuteCyclicMatrixStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_28.Thm_GlobalTheory_CompanionTheory_TorusCh_commute_of_commute_cyclic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (R : Type) [CommRing R] [Algebra K R] (n : ℕ) (γ : Matrix (Fin n) (Fin n) K) (v : Fin n → K), (∀ y : Fin n → K, ∃ h : K[X], y = aeval γ h *ᵥ v) → ∀ X Y : Matrix (Fin n) (Fin n) R, X * γ.map (algebraMap K R) = γ.map (algebraMap K R) * X → Y * γ.map (algebraMap K R) = γ.map (algebraMap K R) * Y → X * Y = Y * X := by
  first | exact @GlobalTheory.CompanionTheory.TorusCh.commute_of_commute_cyclic | exact GlobalTheory.CompanionTheory.TorusCh.commute_of_commute_cyclic | (intros; apply GlobalTheory.CompanionTheory.TorusCh.commute_of_commute_cyclic <;> assumption)
end _root_.GlobalTheory.T
