-- Prove2me | solution 1 for GlobalTheory.RingChain.MatFrob.semi_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:27:25.487392+00:00
-- url     : https://prove2.me/submissions/d7d7ff5d-d55a-408b-99f6-6bba202377aa

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.RingChain.FrobLin Matrix
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MatFrob
variable {A : Type} [CommRing A] {p : ℕ} {m r m₂ r₂ : ℕ}
namespace GlobalTheory.RingChain.MatFrob
theorem _root_.solution {q : ℕ} {P : Type} [AddCommGroup P] [Module A P] (S : Submodule A (Fin m → A))
    (τ : ((Fin m → A) ⧸ S) →+ P) (hτ : ∀ (a : A) x, τ (a • x) = a ^ q • τ x) (x : Fin m → A) :
    τ (Submodule.Quotient.mk x) = ∑ i, x i ^ q • τ (Submodule.Quotient.mk (Pi.single i 1)) := by
  have : (Submodule.Quotient.mk x : (Fin m → A) ⧸ S) = ∑ i, x i • Submodule.Quotient.mk (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    change S.mkQ _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ => hτ _ _
end GlobalTheory.RingChain.MatFrob
