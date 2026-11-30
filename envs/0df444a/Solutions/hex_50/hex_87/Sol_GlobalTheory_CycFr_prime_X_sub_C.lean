-- Prove2me | solution 1 for GlobalTheory.CycFr.prime_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:54.00146+00:00
-- url     : https://prove2.me/submissions/c86331c1-cd62-4729-bbdf-4180356a407d

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfDvdXPowMul
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicCompletionExtension
import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAlgebraMapInjectiveOfCharZero
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
import Definitions.hex_e5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LvlPolyDistinguished
import Definitions.hex_bd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstOfLvlInvariant
import Definitions.hex_a6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootMulPowApprox
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedRootSubOnePow
import Theorems.hex_57.hex_67.Thm_GlobalTheory_CycFr_algHom_C
import Theorems.hex_cf.hex_8a.Thm_GlobalTheory_NB_LT_exists_algEquiv_X_add_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB
open GlobalTheory GlobalTheory.CycFr
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[l] O]
open PowerSeries
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[l] O]
omit [Algebra ℤ_[l] O] [CharZero O] [Fact l.Prime]
namespace GlobalTheory.CycFr
namespace _root_.GlobalTheory.CycFr
theorem _root_.solution [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (x : O) (hx : x ∈ IsLocalRing.maximalIdeal O) :
    Prime (X - C x : O⟦X⟧) ∧ ∀ d : O, (X - C x : O⟦X⟧) ∣ C d → d = 0 := by
  obtain ⟨σ, hσ⟩ := _root_.GlobalTheory.NB.LT.exists_algEquiv_X_add_C (IsLocalRing.maximalIdeal O) x hx
  have hσC : ∀ d : O, σ (C d) = C d := fun d => by
    simpa using _root_.GlobalTheory.CycFr.algHom_C σ.toAlgHom d
  have hXσ : σ (X - C x) = X := by rw [map_sub, hσ, hσC]; ring
  refine ⟨?_, fun d hd => ?_⟩
  · have : Prime (σ (X - C x)) := by rw [hXσ]; exact X_prime
    exact (MulEquiv.prime_iff σ.toMulEquiv).mp this
  · have h := map_dvd σ hd
    rw [hXσ, hσC, X_dvd_iff, constantCoeff_C] at h
    exact h
end _root_.GlobalTheory.CycFr
end GlobalTheory.CycFr
