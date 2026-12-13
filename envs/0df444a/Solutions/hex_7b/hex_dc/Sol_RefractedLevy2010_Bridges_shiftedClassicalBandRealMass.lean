-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedClassicalBandRealMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:19:40.933598+00:00
-- url     : https://prove2.me/submissions/d1c1eed9-7a20-4f92-a22c-3f19872c357b

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_b9.hex_8a.Thm_RefractedLevy2010_Bridges_classicalBandRealMass

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (V : ℝ → ℝ) (hV : IsScaleFunction X q V)
    (a b x : ℝ) (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (B : Set ℝ) (hB : MeasurableSet B) :
    let E := B ∩ Ioc b a
    let β := V (x-b)/V (a-b)
    (∫⁻ y in B, ENNReal.ofReal (baseDensity V (a-b) (x-b) (y-b))) =
      ENNReal.ofReal (β*(∫ y in E,V (a-y)) - ∫ y in E,V (x-y)) ∧
    0 ≤ β*(∫ y in E,V (a-y)) - ∫ y in E,V (x-y) := by
  intro E β
  let F (s : ℝ) := b+s
  let C := F ⁻¹' B
  have hm : MeasurePreserving F volume volume := measurePreserving_add_left volume b
  have he : MeasurableEmbedding F := (Homeomorph.addLeft b).measurableEmbedding
  have hC : MeasurableSet C := hB.preimage he.measurable
  have hP : F ⁻¹' (B ∩ Icc b a) = C ∩ Icc 0 (a-b) := by
    ext s
    simp only [C,mem_inter_iff,mem_preimage,mem_Icc]
    constructor
    · rintro ⟨H,hi,hj⟩
      exact ⟨H,by dsimp [F] at hi; linarith,by dsimp [F] at hj; linarith⟩
    · rintro ⟨H,hi,hj⟩
      exact ⟨H,by dsimp [F]; linarith,by dsimp [F]; linarith⟩
  have hQ : (E : Set ℝ) =ᵐ[volume] (B ∩ Icc b a : Set ℝ) :=
    ae_eq_set_inter (ae_eq_refl B) Ioc_ae_eq_Icc
  have hTrans (d : ℝ) : (∫ s in C ∩ Icc 0 (a-b),V (d-b-s)) = ∫ y in E,V (d-y) := by
    rw [setIntegral_congr_set hQ,← hm.setIntegral_preimage_emb he (fun y => V (d-y)) (B ∩ Icc b a),hP]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by dsimp [F]; congr 1; ring
  have hL : (∫⁻ y in B, ENNReal.ofReal (baseDensity V (a-b) (x-b) (y-b))) =
      ∫⁻ s in C, ENNReal.ofReal (baseDensity V (a-b) (x-b) s) := by
    rw [← hm.setLIntegral_comp_preimage_emb he _ B]
    apply lintegral_congr
    intro s
    dsimp [F]
    rw [add_sub_cancel_left]
  obtain ⟨hR,hS⟩ := Bridges.classicalBandRealMass X hX q hq V hV (a-b) (x-b)
    (sub_pos.mpr hba) ⟨sub_nonneg.mpr hbx,sub_le_sub_right hxa b⟩ C hC
  rw [hL,hR,hTrans a,hTrans x]
  rw [hTrans a,hTrans x] at hS
  exact ⟨rfl,hS⟩
