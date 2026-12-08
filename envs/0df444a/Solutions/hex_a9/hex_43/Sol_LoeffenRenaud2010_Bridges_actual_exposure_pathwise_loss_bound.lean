-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_exposure_pathwise_loss_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:55:57.166757+00:00
-- url     : https://prove2.me/submissions/bca63a25-5938-4891-a445-31580fe97f6b

import Theorems.hex_17.hex_72.Thm_LoeffenRenaud2010_Bridges_actual_large_jump_forces_discounted_deficit
import Theorems.hex_fd.hex_ab.Thm_LoeffenRenaud2010_Bridges_actual_predictable_pre_reserve_geometry
import Theorems.hex_9d.hex_68.Thm_AvramDividend_Classical_avram_wave4_04a_actual_levy_jumpmark_joint_measurable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q S K M : ℝ) (hq : 0 ≤ q) (hK : 0 < K) (hM : 0 ≤ M)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D) (w : Ω) :
    let Z := fun p : ℝ≥0 × Ω => Function.leftLim (fun u => x+X.X u p.2-rightLimit D u p.2) p.1
    let E := {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧ 0 ≤ Z p ∧ Z p ≤ M}
    let R := 2*(M+max (S/K) 0)+1
    let c := Real.exp (-q)*(K/2)
    let g := (Iic (-R)).indicator (fun y => ENNReal.ofReal (c*(-y)))
    let f := E.indicator (fun _ => (1 : ℝ≥0∞))
    let j := fun t => X.X t w-Function.leftLim (fun u => X.X u w) t
    let NX := (Measure.count.restrict {t | 0 < t ∧ j t ≠ 0}).map (fun t => (t,j t))
    (∫⁻ p in Iic (1 : ℝ≥0) ×ˢ (univ : Set ℝ), f (p.1,w)*g p.2 ∂NX) ≤
      ENNReal.ofReal (-LoeffenRenaud2010.discountedTerminal X q x S K D w) := by
  let Z := fun p : ℝ≥0 × Ω => Function.leftLim (fun u => x+X.X u p.2-rightLimit D u p.2) p.1
  let E := {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧ 0 ≤ Z p ∧ Z p ≤ M}
  let R := 2*(M+max (S/K) 0)+1
  let c := Real.exp (-q)*(K/2)
  let g := (Iic (-R)).indicator (fun y => ENNReal.ofReal (c*(-y)))
  let f := E.indicator (fun _ => (1 : ℝ≥0∞))
  let j := fun t => X.X t w-Function.leftLim (fun u => X.X u w) t
  let ν := (Measure.count : Measure ℝ≥0).restrict {t | 0 < t ∧ j t ≠ 0}
  let NX := ν.map (fun t => (t,j t))
  let L := ENNReal.ofReal (-LoeffenRenaud2010.discountedTerminal X q x S K D w)
  let τ := (ruinTime X x D w).toNNReal
  let B := ({τ} : Set ℝ≥0) ×ˢ (univ : Set ℝ)
  have hj : Measurable j :=
    (AvramDividend.Classical.avram_wave4_04a_actual_levy_jumpmark_joint_measurable X).comp
      (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun t => (t,j t)) := measurable_id.prodMk hj
  have hB : MeasurableSet B := (measurableSet_singleton _).prod MeasurableSet.univ
  have hmass : NX B ≤ 1 := by
    change (ν.map (fun t => (t,j t))) B ≤ 1
    rw [Measure.map_apply hm hB]
    have hset : (fun t => (t,j t)) ⁻¹' B = {τ} := by ext t; simp [B]
    rw [hset]
    exact (Measure.restrict_le_self _).trans_eq (by simp)
  have hgraph : ∀ᵐ p ∂NX, p.2=j p.1 := by
    change ∀ᵐ p ∂(ν.map (fun t => (t,j t))), p.2=(j ∘ Prod.fst) p
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_snd (hj.comp measurable_fst))]
    exact Eventually.of_forall (fun _ => rfl)
  have hb : ∀ᵐ p ∂NX, f (p.1,w)*g p.2 ≤ B.indicator (fun _ => L) p := by
    filter_upwards [hgraph] with p hp
    by_cases hE : (p.1,w) ∈ E
    · by_cases hg : p.2 ∈ Iic (-R)
      · have ht := hE.1
        have hT := hE.2.1
        have htR := hE.2.2.1
        have hcap := hE.2.2.2.2
        have hgeom := LoeffenRenaud2010.Bridges.actual_predictable_pre_reserve_geometry X x D hD.1.1 w p.1 ht htR
        change Z (p.1,w) = _ ∧ _ at hgeom
        rw [hgeom.1] at hcap
        have hmark : j p.1 ≤ -R := hp ▸ hg
        have H := LoeffenRenaud2010.Bridges.actual_large_jump_forces_discounted_deficit X x q S K M
          hq hK hM D hD w 1 p.1 ht hT htR hcap hmark
        have hmem : p ∈ B := by
          refine ⟨?_,mem_univ _⟩
          rw [mem_singleton_iff,show τ = p.1 by simp [τ,← H.1]]
        simp only [f,g,indicator_of_mem hE,indicator_of_mem hg,one_mul,indicator_of_mem hmem]
        apply ENNReal.ofReal_le_ofReal
        simpa [c,hp,j] using H.2
      · simp [g,hg]
    · simp [f,hE]
  change (∫⁻ p in Iic (1 : ℝ≥0) ×ˢ (univ : Set ℝ), f (p.1,w)*g p.2 ∂NX) ≤ L
  calc
    _ ≤ ∫⁻ p, f (p.1,w)*g p.2 ∂NX := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ p, B.indicator (fun _ => L) p ∂NX := lintegral_mono_ae hb
    _ = L * NX B := lintegral_indicator_const hB L
    _ ≤ L := (mul_le_mul_of_nonneg_left hmass (show 0 ≤ L from zero_le)).trans_eq (mul_one _)
