-- Prove2me | solution 1 for GlobalTheory.PolyTensor.phi_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:51:44.917127+00:00
-- url     : https://prove2.me/submissions/9b7f42a0-2088-411f-a83b-24ab137df677

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Theorems.hex_e5.hex_df.Thm_GlobalTheory_PolyTensor_phi_tmul
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.PolyTensor
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ)
  (γ : Matrix (Fin n) (Fin n) K)
variable (r : ℕ)
namespace GlobalTheory.PolyTensor
theorem _root_.solution (y : Matrix (Fin n) (Fin n) K) (hy : Commute y γ) (x : PolyAlg p K n γ ⊗[ℚ_[p]] Qr p r) :
    Commute (y.map (inclK p K r)) (phi p K n γ r x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_right _
  | tmul b q =>
    rw [phi_tmul]
    refine Commute.mul_right ?_ (Algebra.commutes _ _).symm
    have h : Commute y (val p K n γ b) :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute ((mem_polySub p K n γ).1 b.2) hy
    exact h.map (inclK p K r).mapMatrix
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
end GlobalTheory.PolyTensor
