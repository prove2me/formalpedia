-- Prove2me | solution 1 for GlobalTheory.T.eigenvalue_integral_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:42:56.849294+00:00
-- url     : https://prove2.me/submissions/33e56257-b9fc-42da-870a-2b9fd427c319

import Mathlib
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorMapEigenvalueNormBound
import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_46.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtP
import Definitions.hex_94.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueIntegralNormBound
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b9.hex_27.Thm_GlobalTheory_StabFin_norm_eigen_le_one_of_conj_Kres


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Kw : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r : ℕ) (N : Matrix (Fin n) (Fin n) Kw) (H k : GL (Fin n) (KQ p Kw r)), k ∈ Kres p Kw n r → N.map (inclK p Kw r) = ((H * k * H⁻¹ : GL (Fin n) (KQ p Kw r)) : Matrix (Fin n) (Fin n) (KQ p Kw r)) → ∀ (v : Fin n → PadicAlgCl p) (c : PadicAlgCl p), v ≠ 0 → N.map (fun x => (x : PadicAlgCl p)) *ᵥ v = c • v → ‖c‖ ≤ 1 := by
  first | (exact @GlobalTheory.StabFin.norm_eigen_le_one_of_conj_Kres) | (exact GlobalTheory.StabFin.norm_eigen_le_one_of_conj_Kres) | (intros; apply GlobalTheory.StabFin.norm_eigen_le_one_of_conj_Kres  <;> assumption)
end _root_.GlobalTheory.T
