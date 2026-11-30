-- Prove2me | solution 1 for GroundTheory.PAdicHodge.mem_filTensor_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:43.256937+00:00
-- url     : https://prove2.me/submissions/d335ae33-6787-48ca-a2d8-e52bad3f2aac

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing TensorProduct Module
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (V : Type*) [AddCommGroup V]
  [Module ℚ_[p] V]
variable {K V}
namespace GroundTheory.PAdicHodge
theorem _root_.solution {ι : Type*} [Fintype ι] (v : Basis ι ℚ_[p] V) {i : ℤ}
    {x : 𝔹dR ⊗[ℚ_[p]] V} :
    x ∈ filTensor K V i ↔ ∀ j, (Algebra.TensorProduct.basis 𝔹dR v).repr x j ∈ Fil i := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, w, rfl⟩ := hx
      intro j
      rw [Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul, mul_comm, algebraMap_padic_bDeRham, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hb
    | zero => simp
    | add x y _ _ hx hy =>
      intro j
      rw [map_add, Finsupp.add_apply]
      exact add_mem (hx j) (hy j)
    | smul k x _ hx =>
      intro j
      rw [← algebraMap_smul 𝔹dR k x, map_smul, Finsupp.smul_apply, smul_eq_mul,
        algebraMap_intermediateField_bDeRham, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hx j)
  · intro h
    rw [← (Algebra.TensorProduct.basis 𝔹dR v).sum_repr x]
    refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h j, v j, ?_⟩
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end GroundTheory.PAdicHodge
