-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:51:29.984681+00:00
-- url     : https://prove2.me/submissions/4cc6929c-e42b-4e8a-80c0-2d1accc1b6b4

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
theorem solution {n : ℕ} (γ : GL (Fin n) ℚ) :
    ti (AdelicGLn.diagonal ℚ n γ) = AdelicGLn.diagonal ℚ n (ti γ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
