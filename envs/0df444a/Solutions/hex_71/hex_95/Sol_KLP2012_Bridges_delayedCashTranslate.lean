-- Prove2me | solution 1 for KLP2012.Bridges.delayedCashTranslate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:50:52.351984+00:00
-- url     : https://prove2.me/submissions/03b3af78-c928-45fd-a387-15dfd57dd037

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (s : ℝ≥0) (q δ : ℝ) (κ : ℝ≥0∞) :
    (∫ t in {t : ℝ | (s:ℝ)<t ∧ ENNReal.ofReal t < (s:ℝ≥0∞)+κ},
        Real.exp (-q*t)*δ) =
      Real.exp (-q*(s:ℝ))*(∫ t in {t : ℝ | 0≤t ∧ ENNReal.ofReal t<κ},Real.exp (-q*t)*δ) := by
  let A := {t : ℝ | (s:ℝ)<t ∧ ENNReal.ofReal t<(s:ℝ≥0∞)+κ}
  let B := {t : ℝ | 0<t ∧ ENNReal.ofReal t<κ}
  let C := {t : ℝ | 0≤t ∧ ENNReal.ofReal t<κ}
  let g (t : ℝ) := Real.exp (-q*t)*δ
  let F (t : ℝ) := (s:ℝ)+t
  have hF := measurePreserving_add_left volume (s:ℝ)
  have hFe : MeasurableEmbedding F := (Homeomorph.addLeft (s:ℝ)).measurableEmbedding
  have he : F⁻¹' A=B := by
    ext t
    change ((s:ℝ)<(s:ℝ)+t ∧ ENNReal.ofReal ((s:ℝ)+t)<(s:ℝ≥0∞)+κ) ↔ 0<t ∧ ENNReal.ofReal t<κ
    have hr : ((s:ℝ)<(s:ℝ)+t) ↔ 0<t := by constructor <;> intro h <;> linarith
    rw [hr]
    apply and_congr_right
    intro ht
    rw [ENNReal.ofReal_add (show 0 ≤ (s:ℝ) from s.2) ht.le,ENNReal.ofReal_coe_nnreal]
    exact ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top
  have hB (t : ℝ) : g (F t)=Real.exp (-q*(s:ℝ))*g t := by
    dsimp [g,F]
    rw [show -q*((s:ℝ)+t)=-q*(s:ℝ)+(-q*t) by ring,Real.exp_add,mul_assoc]
  have hInt := hF.setIntegral_preimage_emb hFe g (s:=A)
  rw [he] at hInt
  change (∫ t in B,g (F t)) = (∫ t in A,g t) at hInt
  simp_rw [hB,integral_const_mul] at hInt
  change (∫ t in A,g t)=Real.exp (-q*(s:ℝ))*(∫ t in C,g t)
  rw [←hInt]
  congr 1
  have heq : B =ᵐ[volume] C := by
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    exact propext ⟨fun h=>⟨h.1.le,h.2⟩,fun h=>⟨lt_of_le_of_ne h.1 ht.symm,h.2⟩⟩
  exact setIntegral_congr_set heq
