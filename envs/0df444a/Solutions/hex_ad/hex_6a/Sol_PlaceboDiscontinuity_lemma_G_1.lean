-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_G_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:16:06.854484+00:00
-- url     : https://prove2.me/submissions/7c9e5320-0b3e-4f71-aa85-778990d5408d

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PDDG1
open PlaceboDiscontinuity

variable {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha)

/-- the kernel `u ↦ P((Z, η) | D = d, U = u)` -/
noncomputable def kDU (d : ℝ) : Kernel 𝒰 (𝒵 × (Hy × Hw × Ha)) :=
  (M.zGivenDU.comap (fun u => (d, u)) (measurable_const.prodMk measurable_id)) ⊗ₖ
    (M.noise.comap (fun p : 𝒰 × 𝒵 => (d, p.2, p.1)) (by fun_prop))

instance kDU_markov (d : ℝ) : IsMarkovKernel (kDU M d) := by unfold kDU; infer_instance

lemma aemeas_noise_pair (d : ℝ) (u : 𝒰) (m : Measure 𝒵) :
    AEMeasurable (fun z => (M.noise (d, z, u)).map (fun η => (z, η))) m := by
  have : (fun z => (M.noise (d, z, u)).map (fun η => (z, η))) =
      ⇑(Kernel.id ×ₖ M.noise.comap (fun z : 𝒵 => (d, z, u)) (by fun_prop)) := by
    funext z
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Kernel.comap_apply]
  rw [this]
  exact (Kernel.measurable _).aemeasurable

lemma kDU_apply (d : ℝ) (u : 𝒰) : kDU M d u = M.lawDU d u := by
  ext s hs
  rw [kDU, Kernel.compProd_apply hs, Model.lawDU, Measure.bind_apply hs (aemeas_noise_pair M d u _)]
  simp only [Kernel.comap_apply]
  refine lintegral_congr fun z => ?_
  rw [Measure.map_apply (by fun_prop) hs]

/-- integrals against `P((Z, η) | D = d, U = u)` iterate. -/
lemma integral_lawDU (d : ℝ) (u : 𝒰) (F : 𝒵 × (Hy × Hw × Ha) → ℝ)
    (hF : Integrable F (M.lawDU d u)) :
    ∫ p, F p ∂(M.lawDU d u) = ∫ z, ∫ η, F (z, η) ∂(M.noise (d, z, u)) ∂(M.zGivenDU (d, u)) := by
  rw [← kDU_apply] at hF ⊢
  rw [kDU, ProbabilityTheory.integral_compProd hF]
  simp only [Kernel.comap_apply]

end PDDG1

open PlaceboDiscontinuity

theorem solution {𝒵 Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace Ha]
    (M : Model 𝒵 ℝ ℝ ℝ ℝ Ha) (f : ℝ → ℝ) (βu α0 αu δ : ℝ) (hδ : 0 < δ)
    (hfb : ∃ C, ∀ d, |f d| ≤ C) (hfc : ContinuousOn f (Dnbhd M.dstar δ))
    (hY : ∀ a d z u ηy, M.Y a d z u ηy = f d + βu * u + ηy)
    (hηy : ∀ d z u, Integrable (fun η : ℝ × ℝ × Ha => η.1) (M.noise (d, z, u)) ∧
      ∫ η, η.1 ∂(M.noise (d, z, u)) = 0)
    (hW : ∀ a d z u ηw, M.W a d z u ηw = α0 + αu * u + ηw)
    (hηw : ∀ d z u, Integrable (fun η : ℝ × ℝ × Ha => η.2.1) (M.noise (d, z, u)) ∧
      ∫ η, η.2.1 ∂(M.noise (d, z, u)) = 0)
    (hαu : αu ≠ 0)
    (hintY : ∀ d u, Integrable (fun p : 𝒵 × (ℝ × ℝ × Ha) => p.2.1) (M.lawDU d u))
    (hintW : ∀ d u, Integrable (fun p : 𝒵 × (ℝ × ℝ × Ha) => p.2.2.1) (M.lawDU d u)) :
    (ContinuousOn (fun t => f (t + M.dstar) - βu / αu * α0) (Ioo 0 δ) ∧
      ContinuousOn (fun t => f (t + M.dstar) - βu / αu * α0) (Ioo (-δ) 0)) ∧
    ∀ d ∈ Dnbhd M.dstar δ, ∀ u : ℝ,
      M.EY_DU d u = ∫ w, ((f (d - M.dstar + M.dstar) - βu / αu * α0) + w * (βu / αu))
        ∂(M.lawW_DU d u) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (hfc.comp (continuous_id.add continuous_const).continuousOn ?_).sub continuousOn_const
    intro t ht
    right
    exact ⟨by (simp only [Pi.add_apply, id_eq]); linarith [ht.1], by (simp only [Pi.add_apply, id_eq]); linarith [ht.2]⟩
  · refine (hfc.comp (continuous_id.add continuous_const).continuousOn ?_).sub continuousOn_const
    intro t ht
    left
    exact ⟨by (simp only [Pi.add_apply, id_eq]); linarith [ht.1], by (simp only [Pi.add_apply, id_eq]); linarith [ht.2]⟩
  · intro d _ u
    have hY0 : ∫ p, p.2.1 ∂(M.lawDU d u) = 0 := by
      rw [PDDG1.integral_lawDU M d u _ (hintY d u)]
      simp [(hηy _ _ _).2]
    have hW0 : ∫ p, p.2.2.1 ∂(M.lawDU d u) = 0 := by
      rw [PDDG1.integral_lawDU M d u _ (hintW d u)]
      simp [(hηw _ _ _).2]
    have hprob : IsProbabilityMeasure (M.lawDU d u) := by
      rw [← PDDG1.kDU_apply]; infer_instance
    have eY : M.EY_DU d u = f d + βu * u := by
      unfold Model.EY_DU Model.Yof
      simp_rw [hY]
      rw [integral_add (integrable_const _) (hintY d u), hY0]
      simp
    have eW : M.lawW_DU d u = (M.lawDU d u).map (fun p => α0 + αu * u + p.2.2.1) := by
      unfold Model.lawW_DU Model.Wof
      simp_rw [hW]
    have hmeas : Measurable (fun p : 𝒵 × (ℝ × ℝ × Ha) => α0 + αu * u + p.2.2.1) := by fun_prop
    rw [eY, eW, integral_map hmeas.aemeasurable (by fun_prop)]
    have : ∀ p : 𝒵 × (ℝ × ℝ × Ha),
        (f (d - M.dstar + M.dstar) - βu / αu * α0) + (α0 + αu * u + p.2.2.1) * (βu / αu) =
          (f d + βu * u) + (βu / αu) * p.2.2.1 := by
      intro p
      rw [sub_add_cancel]
      field_simp
      ring
    simp_rw [this]
    rw [integral_add (integrable_const _) ((hintW d u).const_mul _), integral_const_mul, hW0]
    simp
