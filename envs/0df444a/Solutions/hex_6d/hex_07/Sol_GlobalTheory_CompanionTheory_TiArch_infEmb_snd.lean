-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiArch.infEmb_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:05.855235+00:00
-- url     : https://prove2.me/submissions/795f2d55-c7ba-4716-a5f7-d7dfd20b763c

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_65.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv
import Theorems.hex_51.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_infEmb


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
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiArch
open scoped ContDiff
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TiArch
theorem _root_.solution (y : archGroup K n) (a b : Fin n) :
    ((infEmb K n y) a b).2 = (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)) a b :=
  congrArg (fun p => (p.2 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)) a b) (prodEquiv_infEmb y)
end GlobalTheory.CompanionTheory.TiArch
