-- Prove2me | solution 1 for PI.DvRows.GramDeterminantPositive.rhoGram_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:24:21.445318+00:00
-- url     : https://prove2.me/submissions/0a1153da-53ff-4d2d-aa54-a3d70186dccf

import Mathlib
import Definitions.hex_3a.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_Pieces
import Definitions.hex_38.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_MulVecInjectiveOfKer
import Theorems.hex_f9.hex_24.Thm_PI_DvRows_GramDeterminantPositive_rho_apply
import Theorems.hex_d8.hex_4d.Thm_PI_DvRows_GramDeterminantPositive_frame_hmat
import Theorems.hex_5b.hex_d5.Thm_PI_DvRows_GramDeterminantPositive_det_gmat
import Theorems.hex_fa.hex_bb.Thm_PI_DvRows_GramDeterminantPositive_hmat_rho
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_cf.hex_44.Thm_Formalism_HN_HeightGram_det_gmat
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
include hC1
namespace PI.DvRows.GramDeterminantPositive
theorem _root_.solution (v : InfinitePlace K) {m : ℕ} (f : Fin m → A.V) :
    (((A.X v)⁻¹ * cmat A (rho v.embedding) f)ᴴ * ((A.X v)⁻¹ * cmat A (rho v.embedding) f)).det =
      (Formalism.HN.gramPl A.b A.X (InfinitePlace.mk (v.embedding.comp (starRingEnd K))) f).det := by
  have e1 : ((A.X v)⁻¹ * cmat A (rho v.embedding) f)ᴴ * ((A.X v)⁻¹ * cmat A (rho v.embedding) f) =
      gmat A h (rho v.embedding) f := by
    rw [gmat, hmat_rho A h hC1, ← frame_hmat A h hC3, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have e2 : rho v.embedding = ComplexEmbedding.conjugate (v.embedding.comp (starRingEnd K)) := by
    ext x
    simp only [rho_apply, ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply,
      starRingEnd_apply]
  rw [e1, det_gmat A h hC3, e2, InfinitePlace.mk_conjugate_eq]
end PI.DvRows.GramDeterminantPositive
