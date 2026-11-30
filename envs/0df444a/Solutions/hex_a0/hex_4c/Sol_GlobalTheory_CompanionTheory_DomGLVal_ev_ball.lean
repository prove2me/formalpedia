-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.ev_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:33:52.746735+00:00
-- url     : https://prove2.me/submissions/6e0e2c46-0037-446f-97ce-1915bcfcf1bb

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Theorems.hex_bd.hex_2b.Thm_GlobalTheory_CompanionTheory_DomGLVal_cc_lt_one
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
open Filter Topology
namespace GlobalTheory.CompanionTheory.DomGLVal
theorem _root_.solution (x : L) (A : Set L) (hA : A ∈ 𝓝 x) :
    ∀ᶠ m : ℕ in atTop, {y : L | Valued.v (y - x) ≤ cc ^ m} ⊆ A := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hA
  obtain ⟨m₀, hm⟩ := exists_pow_lt₀ cc_lt_one
    (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := .ofClass (Valued.v : Valuation L (WithZero (Multiplicative ℤ))))) γ)
  filter_upwards [eventually_ge_atTop m₀] with m hm' y hy
  refine hγ ?_
  have h2 : Valued.v (y - x) < _ := lt_of_le_of_lt (le_trans hy (pow_le_pow_right_of_le_one' cc_lt_one.le hm')) hm
  exact (Valuation.restrict_lt_iff_lt_embedding _).2 h2
end GlobalTheory.CompanionTheory.DomGLVal
