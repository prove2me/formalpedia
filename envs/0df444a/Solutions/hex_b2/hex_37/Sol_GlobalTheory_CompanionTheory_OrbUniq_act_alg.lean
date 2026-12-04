-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbUniq.act_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:30:55.775145+00:00
-- url     : https://prove2.me/submissions/77fd3db2-b4a1-414e-9079-1962322a7916

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEqSmulOfInvariant
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbUniq
variable {D : D7} {r t : ℕ}
namespace GlobalTheory.CompanionTheory.OrbUniq
theorem _root_.solution {R : Type*} [CommRing R] {n r t : ℕ} (e : R) (A B : Matrix (Fin n) (Fin n) R)
    (a b : Matrix (Fin r) (Fin t) R) (x : Matrix (Fin n) (Fin r) R) (v : Matrix (Fin n) (Fin t) R) :
    A * (B * (v + x * (e • b)) + (B * x) * (e • a)) = (A * B) * (v + x * (e • (a + b))) := by
  rw [smul_add, Matrix.mul_add x, Matrix.mul_assoc A B, Matrix.mul_assoc B x, ← Matrix.mul_add B]
  congr 2
  rw [add_assoc, add_comm (x * (e • b))]
end GlobalTheory.CompanionTheory.OrbUniq
