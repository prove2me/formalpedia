-- Prove2me | solution 1 for PI.DvRows.GramDeterminantPositive.det_gmat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:14:02.27701+00:00
-- url     : https://prove2.me/submissions/1163606a-bcfd-409c-be22-6fd4cf0fa2a1

import Mathlib
import Definitions.hex_3a.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_Pieces
import Definitions.hex_38.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_MulVecInjectiveOfKer
import Theorems.hex_9b.hex_ab.Thm_PI_DvRows_GramDeterminantPositive_psd_det_real
import Theorems.hex_a3.hex_49.Thm_PI_DvRows_GramDeterminantPositive_gmat_place
import Theorems.hex_e8.hex_ee.Thm_PI_DvRows_GramDeterminantPositive_gmat_conj
import Theorems.hex_ba.hex_80.Thm_PI_DvRows_GramDeterminantPositive_gramPl_psd
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.DvRows
open PI.DvRows.GramDeterminantPositive
open Matrix
open scoped ComplexOrder
open NumberField Formalism.BasicNotions PI.Dv
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable (A : HLat K) (h : A.V →ₗ⋆[K] A.V →ₗ[K] K)
variable (hC1 : ∀ i j, IsCM (h (A.b i) (A.b j)))
  (hC3 : ∀ (v : InfinitePlace K) i j,
    Formalism.HermitianLatticesTheory.majAt A.b A.X v (A.b i) (A.b j) = v.embedding (h (A.b i) (A.b j)))
include hC3
namespace PI.DvRows.GramDeterminantPositive
theorem _root_.solution (φ : K →+* ℂ) {m : ℕ} (f : Fin m → A.V) :
    (gmat A h φ f).det = (Formalism.HN.gramPl A.b A.X (InfinitePlace.mk φ) f).det := by
  have hreal := (psd_det_real (gramPl_psd A (InfinitePlace.mk φ) f)).1
  rcases InfinitePlace.embedding_mk_eq φ with h1 | h1
  · rw [← gmat_place A h hC3, h1]
  · have hφ : φ = ComplexEmbedding.conjugate (InfinitePlace.mk φ).embedding := by
      rw [h1]; ext x; simp
    conv_lhs => rw [hφ]
    rw [gmat_conj, ← RingHom.mapMatrix_apply, ← RingHom.map_det, gmat_place A h hC3, hreal]
    simp
end PI.DvRows.GramDeterminantPositive
