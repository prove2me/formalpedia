-- Prove2me | solution 1 for GlobalTheory.T.differentiable_boundary_zeta_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:11:25.638618+00:00
-- url     : https://prove2.me/submissions/1608a2ce-f77b-48de-8ab6-116a67c6166a

import Mathlib
import Definitions.hex_04.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableBoundaryZetaTerm
import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_45.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableBoundaryZetaTermStatement
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_CompanionTheory_RSZeta_Bd_differentiable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (μ : Measure G2) (𝓕 : Set G2) (mK : Measure KA) (𝓓 : Set Jd) (H : G2 → ℂ) (c : HeckeCharacter ℚ),
  Set0 μ 𝓕 mK 𝓓 → Aut H → Differentiable ℂ (GlobalTheory.CompanionTheory.RSZeta.Bd μ 𝓕 H c) := by
  first | exact @GlobalTheory.CompanionTheory.RSZeta.Bd_differentiable | exact GlobalTheory.CompanionTheory.RSZeta.Bd_differentiable | (intros; apply GlobalTheory.CompanionTheory.RSZeta.Bd_differentiable <;> assumption)
end _root_.GlobalTheory.T
