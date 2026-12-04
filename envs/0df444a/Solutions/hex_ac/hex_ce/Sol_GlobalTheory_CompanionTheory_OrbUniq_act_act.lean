-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbUniq.act_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:04:52.671508+00:00
-- url     : https://prove2.me/submissions/8a108217-784c-4400-b88e-f0efc0544082

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEqSmulOfInvariant
import Theorems.hex_b2.hex_37.Thm_GlobalTheory_CompanionTheory_OrbUniq_act_alg
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul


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
theorem _root_.solution (V : HSp D) (e : AE D) (g h : GA D V) (a b : Mx D r t) (z : Mx D V.rank r × Mx D V.rank t) :
    act V e g a (act V e h b z) = act V e (g * h) (a + b) z := by
  refine Prod.ext ?_ ?_
  · change mm (Formalism.L2.Theta.mt V g) (mm (Formalism.L2.Theta.mt V h) z.1) = mm (Formalism.L2.Theta.mt V (g * h)) z.1
    rw [mt_mul]
    exact (Matrix.mul_assoc _ _ _).symm
  · change mm (Formalism.L2.Theta.mt V g) (mm (Formalism.L2.Theta.mt V h) (z.2 + mm z.1 (e • b)) +
        mm (mm (Formalism.L2.Theta.mt V h) z.1) (e • a)) = mm (Formalism.L2.Theta.mt V (g * h)) (z.2 + mm z.1 (e • (a + b)))
    rw [mt_mul]
    exact act_alg e _ _ a b z.1 z.2
end GlobalTheory.CompanionTheory.OrbUniq
