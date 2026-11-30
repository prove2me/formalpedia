-- Prove2me | solution 1 for GlobalTheory.OmTwist.tmap_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:51.387369+00:00
-- url     : https://prove2.me/submissions/7e50edfb-0570-4f05-8b2f-af1276836b2d

import Mathlib
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_b0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.OmTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.OmTwist
theorem _root_.solution {r n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (GL (Fin r) k) V) (τ : Representation ℂ (GL (Fin n) k) W) (χ : kˣ →* ℂˣ)
    (g : GL (Fin r) k) (h : GL (Fin n) k) :
    TensorProduct.map (twist σ (detChar (Fin r) χ) g) (twist τ (detChar (Fin n) χ⁻¹) h) =
      (((χ (Matrix.GeneralLinearGroup.det g)) * (χ (Matrix.GeneralLinearGroup.det h))⁻¹ : ℂˣ) : ℂ) •
        TensorProduct.map (σ g) (τ h) := by
  apply TensorProduct.ext'
  intro v w
  simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
end GlobalTheory.OmTwist
