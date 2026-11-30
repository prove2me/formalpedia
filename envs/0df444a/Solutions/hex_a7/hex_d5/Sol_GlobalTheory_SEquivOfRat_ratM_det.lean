-- Prove2me | solution 1 for GlobalTheory.SEquivOfRat.ratM_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:38:55.547166+00:00
-- url     : https://prove2.me/submissions/3d2e8acf-0b8d-4603-9d9c-9ea436254b65

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_39.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryKottwitzEquivalence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.SEquivOfRat
open Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol IsDedekindDomain
namespace GlobalTheory.SEquivOfRat
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (γ : Matrix (Fin r) (Fin r) E) :
    (ratM (maximalRealSubfield E) γ).det = (1 : FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) ⊗ₜ γ.det := by
  have h : ratM (maximalRealSubfield E) γ = (Algebra.TensorProduct.includeRight :
      E →ₐ[maximalRealSubfield E] RA (maximalRealSubfield E) E).toRingHom.mapMatrix γ := rfl
  rw [h, ← RingHom.map_det]; rfl
end GlobalTheory.SEquivOfRat
