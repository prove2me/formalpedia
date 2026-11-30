-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.partialCoeff_succ_diagonal_blockGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:55:41.941893+00:00
-- url     : https://prove2.me/submissions/802d403b-bc12-4d37-8e94-800db89fdce2

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_42.hex_31.Thm_GroundTheory_Automorphic_FourierWhittaker_isLastRowUnit_blockMat
import Theorems.hex_4f.hex_9c.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_diagonal_blockGL
import Theorems.hex_ad.hex_9a.Thm_GroundTheory_Automorphic_FourierWhittaker_blockGL_blockGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}
open AutomorphicForm
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ}
    (hϕ : IsLeftInvariant ϕ) {k : ℕ} (hk : k < n) (γ : GL (Fin k) K) (g : AdelicGLn.AdelicGL K n) :
    partialCoeff ϕ (k + 1) (AdelicGLn.diagonal K n (blockGL hk.le γ) * g) =
      partialCoeff ϕ (k + 1) g := by
  rw [← blockGL_blockGL (Nat.le_succ k) hk]
  exact partialCoeff_diagonal_blockGL hϕ _ (k + 1) rfl hk _ (Or.inl (isLastRowUnit_blockMat _)) g
end GroundTheory.Automorphic.FourierWhittaker
