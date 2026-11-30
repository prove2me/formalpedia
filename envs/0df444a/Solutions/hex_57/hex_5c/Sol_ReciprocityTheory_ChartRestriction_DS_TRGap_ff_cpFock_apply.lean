-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ff_cpFock_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:53.20739+00:00
-- url     : https://prove2.me/submissions/f82d40c7-6abc-426c-8b88-15c6da8a0097

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
import Theorems.hex_df.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adPhys_apply_single
import Theorems.hex_95.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cpFock_eq_cpV
import Theorems.hex_bc.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cpV_eq_sum
import Theorems.hex_82.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_cpV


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
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) (i a : Fin n) (f : Fock n) :
    ff ε k (cpFock i a f) = ∑ x, adMat ε k x (i, a) • cpFock x.1 x.2 (ff ε k f) := by
  have h := LinearMap.congr_fun (ff_cpV (ε := ε) k (Pi.single (i, a) 1)) f
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply] at h
  rw [cpFock_eq_cpV i a, h, cpV_eq_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.smul_apply, adPhys_apply_single]
end ReciprocityTheory.ChartRestriction.DS.TRGap
