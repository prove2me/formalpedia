-- Prove2me | solution 1 for GlobalTheory.SplitCharTrivial.eq_one_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:11:43.308166+00:00
-- url     : https://prove2.me/submissions/f0bdd14e-111c-4c3f-b096-2b25332823c8

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_10.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NormOneApproximationAtLevelPrimes
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_SplitCharTrivial_eq_one_of_finset
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_SplitReps_idem_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {ν : GA D V →* Circle}
namespace GlobalTheory.SplitCharTrivial
theorem _root_.solution (hs : ∀ e, IsSplitIdem D e → ∀ g, SuppAt e V g → ν g = 1) (e : Af D.host.F)
    (h1 : e * e = e) (h2 : {v | e v ≠ 0}.Finite) (h3 : ∀ v, e v ≠ 0 → SplitPl (cF D) v) (g : GA D V)
    (hg : fj D e • (Formalism.L2.Theta.mt V g - 1) = Formalism.L2.Theta.mt V g - 1) : ν g = 1 := by
  refine eq_one_of_finset hs h2.toFinset (fun v hv => h3 v (h2.mem_toFinset.1 hv)) g ?_
  rw [← map_sum, ← GlobalTheory.SplitReps.idem_eq_sum e h1 h2.toFinset (fun v => h2.mem_toFinset), hg]
end GlobalTheory.SplitCharTrivial
