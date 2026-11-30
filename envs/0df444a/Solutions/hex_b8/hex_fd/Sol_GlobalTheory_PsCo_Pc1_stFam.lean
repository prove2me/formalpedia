-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc1.stFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:17:58.440731+00:00
-- url     : https://prove2.me/submissions/3c2c9dd4-b257-4b26-b9f6-316a5217bf03

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_b0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCutFnIteratedDerivScale
import Theorems.hex_ce.hex_c7.Thm_GlobalTheory_PsCo_Pc1_iteratedDeriv_scale_eq_zero
import Theorems.hex_ca.hex_89.Thm_GlobalTheory_PsCo_Pc1_isCutFn_iteratedDeriv_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1
namespace GlobalTheory.PsCo.Pc1
theorem _root_.solution : StFam := by
  intro n ε G p hG
  refine ⟨(Finset.range (nMode ε + 1)).sup fun k => (p k).totalDegree, fun k hk =>
    Finset.le_sup (f := fun k => (p k).totalDegree) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)), fun t ht => ⟨?_, ?_⟩⟩
  · have : famF ε G p t = ∑ k ∈ Finset.range (nMode ε + 1), bas ε (iteratedDeriv k fun x => G (t * x)) (p k) := by
      funext g; simp [famF, Finset.sum_apply]
    rw [this]
    refine Submodule.sum_mem _ fun k hk => Submodule.subset_span ⟨_, p k, isCutFn_iteratedDeriv_scale hG.1 hG.2.1 ht k,
      Finset.le_sup (f := fun k => (p k).totalDegree) hk, rfl⟩
  · intro g hg
    simp only [famF, bas]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [iteratedDeriv_scale_eq_zero hG.2.1 ht k hg]
    simp
end GlobalTheory.PsCo.Pc1
