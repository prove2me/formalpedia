-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SPartTensor.sS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:05:16.633488+00:00
-- url     : https://prove2.me/submissions/c366d040-a91c-406e-baa2-ecb05fc6f81f

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Theorems.hex_fd.hex_13.Thm_GlobalTheory_CompanionTheory_SPartTensor_evalV_finOf
import Theorems.hex_2f.hex_6f.Thm_GlobalTheory_CompanionTheory_SPartTensor_evalV_finOf_not
import Theorems.hex_c2.hex_db.Thm_GlobalTheory_CompanionTheory_SPartTensor_af_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SPartTensor
variable {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
variable {S}
variable (S)
variable {S}
namespace GlobalTheory.CompanionTheory.SPartTensor
theorem _root_.solution (r r' : RS S) : sS S (r * r') = sS S r * sS S r' := by
  refine Prod.ext rfl (af_ext fun u => ?_)
  change evalV F u (finOf S (r.2 * r'.2)) = evalV F u (finOf S r.2 * finOf S r'.2)
  rw [map_mul]
  by_cases h : u ∈ S
  · rw [evalV_finOf _ u h, evalV_finOf _ u h, evalV_finOf _ u h]; rfl
  · rw [evalV_finOf_not _ u h, evalV_finOf_not _ u h, zero_mul]
end GlobalTheory.CompanionTheory.SPartTensor
