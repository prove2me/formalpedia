-- Prove2me | solution 1 for GlobalTheory.T.tilt_invariant_mem_reduction_of_frobenius_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:45.024688+00:00
-- url     : https://prove2.me/submissions/dae1433b-ab6b-469b-ab83-8b875f8db219

import Mathlib
import Definitions.hex_83.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantMemReductionOfFrobeniusEquation
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_98.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantMemReductionOfFrobeniusEquationStatement
import Theorems.hex_21.hex_7c.Thm_GlobalTheory_BSP_TwoCopy_mem_reduction_of_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (κ : Type) [Fintype κ] (x : κ → Cb l), (∀ g : ↥(GK K), bk.FixFlat g → ∀ j, autCb l (galTilt l (g : GQ l)) (x j) = x j) → (∀ (T : Type) [CommRing T] (i₁ i₂ : Cb l →+* T), (∀ y ∈ bk.OE.map (WittVector.constantCoeff (p := l) (R := Cb l)), i₁ y = i₂ y) → ∃ c : κ → κ → T, ∀ j, i₁ (x j) - i₂ (x j) = ∑ i, (i₁ (x i) - i₂ (x i)) ^ l * c i j) → ∀ j, x j ∈ bk.OE.map (WittVector.constantCoeff (p := l) (R := Cb l)) := by
  first | exact @GlobalTheory.BSP.TwoCopy.mem_reduction_of_invariant | exact GlobalTheory.BSP.TwoCopy.mem_reduction_of_invariant | (intros; apply GlobalTheory.BSP.TwoCopy.mem_reduction_of_invariant <;> assumption)
end _root_.GlobalTheory.T
