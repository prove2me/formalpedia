-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.supSum_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:40.54509+00:00
-- url     : https://prove2.me/submissions/f9db8d30-1ec2-4238-83f4-cb52b573b132

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
open GroundTheory.Automorphic.FourierWhittaker
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
theorem _root_.solution (X : Pos 3 → 𝔸[ℚ]) : supSum 0 X = X pa + X pc := by
  have h : Finset.univ.filter (fun p : Pos 3 => p.1.2.val = p.1.1.val + 1 ∧ 0 ≤ p.1.2.val) =
      {pa, pc} := by decide
  rw [supSum, h, Finset.sum_pair (by decide)]
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
