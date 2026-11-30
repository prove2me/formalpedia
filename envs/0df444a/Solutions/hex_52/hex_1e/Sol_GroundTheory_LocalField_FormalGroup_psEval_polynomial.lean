-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.psEval_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:58.223131+00:00
-- url     : https://prove2.me/submissions/9b3044f7-fdaa-44dd-b538-37219c5492c6

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution {M : Type*} [CommRing M] [Algebra K M] [TopologicalSpace M]
    [T2Space M] (p : 𝒪[K][X]) (x : M) :
    psEval (p : PowerSeries 𝒪[K]) (fun _ => x) = aeval x (p.map (algebraMap 𝒪[K] K)) := by
  classical
  let e : (Unit →₀ ℕ) ≃ ℕ := Finsupp.equivFunOnFinite.trans (Equiv.funUnique Unit ℕ)
  have hterm : ∀ d : Unit →₀ ℕ, psTerm (p : PowerSeries 𝒪[K]) (fun _ => x) d =
      algebraMap K M (p.coeff (e d)) * x ^ (e d) := by
    intro d
    have hd : d = Finsupp.single () (e d) := by
      ext
      simp [e]
    rw [psTerm, hd]
    simp only [Finsupp.prod_single_index, pow_zero, e]
    congr 2
    simp [Finsupp.equivFunOnFinite, Equiv.funUnique]
  rw [psEval, ← e.symm.tsum_eq]
  simp only [hterm, Equiv.apply_symm_apply]
  rw [tsum_eq_sum (s := p.support) fun n hn => by simp [Polynomial.notMem_support_iff.mp hn]]
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def,
    support_map_of_injective _ (FaithfulSMul.algebraMap_injective 𝒪[K] K)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_map, ← IsScalarTower.algebraMap_apply]
  rfl
end GroundTheory.LocalField.FormalGroup
