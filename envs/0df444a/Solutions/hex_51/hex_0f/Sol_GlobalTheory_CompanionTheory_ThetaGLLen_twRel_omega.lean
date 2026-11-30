-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaGLLen.twRel_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:02:33.829916+00:00
-- url     : https://prove2.me/submissions/83d95a4b-fa36-47b7-9b80-1b086a8bdf6b

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_8a.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsExactStatement
import Definitions.hex_f0.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedRankQuotientStatement
import Definitions.hex_fb.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaEquivInducedFibreStatement
import Definitions.hex_25.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantsFiniteOfSmoothLeviStatement
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreRepresentationSmoothStatement
import Definitions.hex_3d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwapStatement
import Definitions.hex_6f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasFiniteLengthOfSubsingleton
import Theorems.hex_3e.hex_de.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OpenClosedSequences_omega_eq_om
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaGLLen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {a b}
namespace GlobalTheory.CompanionTheory.ThetaGLLen
theorem _root_.solution (μ χ : kˣ →* ℂˣ) :
    twRel ((omega a b μ⁻¹).comp (MonoidHom.inl _ _)) (detChar a χ) =
      Submodule.span ℂ {w : SB (Matrix b a k) | ∃ (g : GL a k) (Φ : SB (Matrix b a k)),
        w.1 = om μ g 1 Φ.1 - (χ (GeneralLinearGroup.det g) : ℂ) • Φ.1} := by
  unfold twRel
  refine congrArg (Submodule.span ℂ) (Set.ext fun w => ?_)
  constructor
  · rintro ⟨g, Φ, rfl⟩
    refine ⟨g, Φ, ?_⟩
    have := omega_eq_om μ⁻¹ g (1 : GL b k) Φ
    rw [inv_inv] at this
    exact congrArg₂ (· - ·) this rfl
  · rintro ⟨g, Φ, h⟩
    refine ⟨g, Φ, Subtype.ext ?_⟩
    have := omega_eq_om μ⁻¹ g (1 : GL b k) Φ
    rw [inv_inv] at this
    exact h.trans (congrArg₂ (· - ·) this.symm rfl)
end GlobalTheory.CompanionTheory.ThetaGLLen
