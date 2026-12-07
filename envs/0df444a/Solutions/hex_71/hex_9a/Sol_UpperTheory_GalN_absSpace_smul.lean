-- Prove2me | solution 1 for UpperTheory.GalN.absSpace_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:27:39.324729+00:00
-- url     : https://prove2.me/submissions/64bfebe8-6397-4e87-af89-8277a09688e0

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.GalN
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace UpperTheory.GalN
theorem _root_.solution {f : End ℂ V} {c : ℂ} (hc : c ≠ 0) {r : ℝ} {v : V} (hv : v ∈ absSpace (c • f) r) :
    v ∈ absSpace f (r / ‖c‖) := by
  refine (iSup₂_le fun α hα u hu => ?_ : absSpace (c • f) r ≤ absSpace f (r / ‖c‖)) hv
  refine Submodule.mem_iSup_of_mem (α / c) (Submodule.mem_iSup_of_mem (by rw [norm_div, hα]) ?_)
  rw [End.mem_eigenspace_iff] at hu ⊢
  rw [LinearMap.smul_apply] at hu
  rw [div_eq_inv_mul, mul_smul, ← hu, smul_smul, inv_mul_cancel₀ hc, one_smul]
end UpperTheory.GalN
