-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.fderiv_zeta_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:07:22.535107+00:00
-- url     : https://prove2.me/submissions/7aa130db-e807-4874-a216-2cb77f117f0a

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution {f₁ f₂ : MA.Qp r TT → ℂ} (hf₁ : f₁ ∈ MA.smSub r TT) (hf₂ : f₂ ∈ MA.smSub r TT)
    (c : Fin r → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hag : ∀ q : MA.Qp r TT, q.1.1 = c → q.1.2 ∈ V → f₁ q = f₂ q)
    (q : MA.Qp r TT) (hq : q.1.1 = c) (hqV : q.1.2 ∈ V) (w : ℂ) :
    fderiv ℝ (MA.ext f₁) q.1 ((0 : Fin r → ℂ), w) = fderiv ℝ (MA.ext f₂) q.1 ((0 : Fin r → ℂ), w) := by
  set γ : ℝ → MA.E r := fun t => q.1 + t • ((0 : Fin r → ℂ), w) with hγ
  have hγd : HasDerivAt γ ((0 : Fin r → ℂ), w) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Fin r → ℂ), w)).const_add q.1
    rw [one_smul] at h
    exact h
  have hγ0 : γ 0 = q.1 := by simp [hγ]
  have hq0 : γ 0 ∈ MA.Qset r TT := by rw [hγ0]; exact q.2
  have h1 : HasDerivAt (MA.ext f₁ ∘ γ) (fderiv ℝ (MA.ext f₁) (γ 0) ((0 : Fin r → ℂ), w)) 0 :=
    (MA.ext_smooth_diff hf₁ (γ 0) hq0).hasFDerivAt.comp_hasDerivAt 0 hγd
  have h2 : HasDerivAt (MA.ext f₂ ∘ γ) (fderiv ℝ (MA.ext f₂) (γ 0) ((0 : Fin r → ℂ), w)) 0 :=
    (MA.ext_smooth_diff hf₂ (γ 0) hq0).hasFDerivAt.comp_hasDerivAt 0 hγd

  have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hQ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ MA.Qset r TT :=
    hγc.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact (MA.Qset_open r TT).mem_nhds q.2)
  have hV' : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).2 ∈ V :=
    (continuous_snd.comp hγc).continuousAt.preimage_mem_nhds (by
      show V ∈ 𝓝 ((γ 0).2)
      rw [hγ0]; exact hV.mem_nhds hqV)
  have heq : MA.ext f₁ ∘ γ =ᶠ[𝓝 0] MA.ext f₂ ∘ γ := by
    filter_upwards [hQ, hV'] with t ht htV
    simp only [Function.comp_apply, MA.ext, dif_pos ht]
    refine hag ⟨γ t, ht⟩ ?_ htV
    show (q.1 + t • ((0 : Fin r → ℂ), w)).1 = c
    simp [hq]
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  rwa [hγ0] at this
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
