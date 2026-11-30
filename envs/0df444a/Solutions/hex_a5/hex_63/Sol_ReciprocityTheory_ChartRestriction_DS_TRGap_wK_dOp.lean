-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.wK_dOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:01:15.520222+00:00
-- url     : https://prove2.me/submissions/6cb6a0c5-beda-4bb4-b71a-426057b6f17c

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
import Theorems.hex_33.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_coef_d
import Theorems.hex_07.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sum_comm_2_3
import Theorems.hex_10.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sigD_E
import Theorems.hex_57.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_cpFock_apply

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
    wK hD hk * dOp ε (eT E) cpT = dOp ε (eT E) cpT * wK hD hk := by
  apply TensorProduct.ext'
  intro v f
  simp only [Module.End.mul_apply, dOp, LinearMap.sum_apply, map_sum, eT, cpT, TensorProduct.map_tmul,
    LinearMap.id_apply, wK, AlgHom.toLinearMap_apply]
  have key : ∀ i a, sigD hD hk (E a i v) ⊗ₜ[ℂ] ff ε k (cpFock i a f) =
      ∑ c, ∑ d, ∑ x : Fin n × Fin n,
        ((k * Matrix.single a i (1 : ℂ) * kᴴ : Matrix (Fin n) (Fin n) ℂ) c d * adMat ε k x (i, a)) •
          (E c d (sigD hD hk v) ⊗ₜ[ℂ] cpFock x.1 x.2 (ff ε k f)) := by
    intro i a
    rw [sigD_E hσ hD hk, ff_cpFock_apply, actM, LinearMap.sum_apply, TensorProduct.sum_tmul]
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
        ((k * Matrix.single a i (1 : ℂ) * kᴴ : Matrix (Fin n) (Fin n) ℂ) c d * adMat ε k x (i, a)) •
          (E c d (sigD hD hk v) ⊗ₜ[ℂ] cpFock x.1 x.2 (ff ε k f)) =
        (if x = (d, c) ∧ ε d = true ∧ ε c = false then (1 : ℂ) else 0) •
          (E c d (sigD hD hk v) ⊗ₜ[ℂ] cpFock x.1 x.2 (ff ε k f)) := by
    intro c d x
    rw [← coef_d hk c d x, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_smul ..).symm
  simp only [hcoef]
  simp only [ite_smul, one_smul, zero_smul, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [plusIdx, minusIdx, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : ε d = true <;> simp [hd]
end ReciprocityTheory.ChartRestriction.DS.TRGap
