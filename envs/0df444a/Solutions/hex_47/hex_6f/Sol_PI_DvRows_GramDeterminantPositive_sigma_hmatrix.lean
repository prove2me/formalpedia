-- Prove2me | solution 1 for PI.DvRows.GramDeterminantPositive.sigma_hmatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:55:56.764033+00:00
-- url     : https://prove2.me/submissions/94ef359a-7462-4c16-9736-6a0193b23ddf

import Mathlib
import Definitions.hex_3a.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_Pieces
import Definitions.hex_38.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_MulVecInjectiveOfKer
import Theorems.hex_fd.hex_b6.Thm_PI_DvRows_GramDeterminantPositive_hmatrix_eq
import Theorems.hex_d8.hex_4d.Thm_PI_DvRows_GramDeterminantPositive_frame_hmat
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
theorem _root_.solution (v : InfinitePlace K) {m m' : ℕ} (f : Fin m → A.V) (g : Fin m' → A.V) :
    (Matrix.of fun i j => v.embedding (h (f i) (g j))) =
      ((A.X v)⁻¹ * cmat A (rho v.embedding) f)ᴴ * ((A.X v)⁻¹ * cmat A v.embedding g) := by
  rw [hmatrix_eq, ← frame_hmat A h hC3, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
end PI.DvRows.GramDeterminantPositive
