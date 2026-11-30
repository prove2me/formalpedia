-- Prove2me | solution 1 for GlobalTheory.HWL.Letters.sigma_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:09:12.015038+00:00
-- url     : https://prove2.me/submissions/9403ae2c-6bb6-4b22-b158-f8974c592c90

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Letters
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HWL.Letters
theorem _root_.solution (P : LocPrime l) (K : FinExt l) (x : ↥(K0 K)) (hx : (P.PD K).σ x = x) :
    ∃ c : ℚ_[l], algebraMap ℚ_[l] ↥(K0 K) c = x := by
  haveI : Nontrivial P.R.B := by
    refine ⟨⟨(P.PD K).t, 0, fun h => (P.PD K).not_mem_filtration_two ?_⟩⟩
    rw [h, map_zero]
    exact zero_mem _
  obtain ⟨c, hc⟩ := (P.PD K).fund (algebraMap ↥(K0 K) P.R.B x) (by rw [(P.PD K).φ_K₀, hx]) (by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ↥(K0 K) ↥K.1 P.R.BdR,
      Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (P.PD K).one_mem)
  refine ⟨c, (algebraMap ↥(K0 K) P.R.B).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply, hc]
end GlobalTheory.HWL.Letters
