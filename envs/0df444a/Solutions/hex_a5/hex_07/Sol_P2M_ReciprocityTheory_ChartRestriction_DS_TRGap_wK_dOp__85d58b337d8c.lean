-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_dOp__85d58b337d8c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:55.996128+00:00
-- url     : https://prove2.me/submissions/62d440eb-c3b8-4649-981f-eeddf14410a1

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
import Theorems.hex_45.hex_dc.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_coef_d__29605fbc2b5a
import Theorems.hex_07.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sum_comm_2_3
import Theorems.hex_10.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sigD_E
import Theorems.hex_28.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_cmFock_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {k : Matrix (Fin n) (Fin n) ℂ}
    (hk : k ∈ Kset ε) :
    wK hD hk * dOp' ε (eT E) cmT = dOp' ε (eT E) cmT * wK hD hk := by
  apply TensorProduct.ext'
  intro v f
  simp only [Module.End.mul_apply, dOp', LinearMap.neg_apply, map_neg, LinearMap.sum_apply, map_sum, eT, cmT,
    TensorProduct.map_tmul, LinearMap.id_apply, wK, AlgHom.toLinearMap_apply]
  congr 1
  have key : ∀ i a, sigD hD hk (E i a v) ⊗ₜ[ℂ] ff ε k (cmFock i a f) =
      ∑ c, ∑ d, ∑ x : Fin n × Fin n,
        ((k * Matrix.single i a (1 : ℂ) * kᴴ : Matrix (Fin n) (Fin n) ℂ) c d * star (adMat ε k x (i, a))) •
          (E c d (sigD hD hk v) ⊗ₜ[ℂ] cmFock x.1 x.2 (ff ε k f)) := by
    intro i a
    rw [sigD_E hσ hD hk, ff_cmFock_apply hk, actM, LinearMap.sum_apply, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [LinearMap.sum_apply, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [LinearMap.smul_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  simp only [key]
  rw [sum_comm_2_3]
  have hcoef : ∀ c d (x : Fin n × Fin n),
      ∑ i ∈ plusIdx ε, ∑ a ∈ minusIdx ε,
        ((k * Matrix.single i a (1 : ℂ) * kᴴ : Matrix (Fin n) (Fin n) ℂ) c d * star (adMat ε k x (i, a))) •
          (E c d (sigD hD hk v) ⊗ₜ[ℂ] cmFock x.1 x.2 (ff ε k f)) =
        (if x = (c, d) ∧ ε c = true ∧ ε d = false then (1 : ℂ) else 0) •
          (E c d (sigD hD hk v) ⊗ₜ[ℂ] cmFock x.1 x.2 (ff ε k f)) := by
    intro c d x
    rw [← coef_d' hk c d x, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_smul ..).symm
  simp only [hcoef]
  simp only [ite_smul, one_smul, zero_smul, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [plusIdx, minusIdx, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ε c = true <;> simp [hc]
end ReciprocityTheory.ChartRestriction.DS.TRGap
