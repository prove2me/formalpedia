-- Prove2me | solution 1 for RefractedLevy2010.Bridges.aeMonotoneClocksAtMeanContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:38:28.362501+00:00
-- url     : https://prove2.me/submissions/ee957fe0-2f73-4174-a122-7e55b6a9c382

import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : ℝ → Ω → ℝ≥0∞) (hC : ∀ t,AEMeasurable (C t) P)
    (hm : ∀ ω, Monotone (fun t => C t ω)) :
    let G (x : ℝ≥0∞) := (x⁻¹+1)⁻¹
    let E (t : ℝ) := ∫⁻ ω,G (C t ω) ∂P
    Countable {t | ¬ContinuousAt E t} ∧
    ∀ (t : ℝ) (l r : ℕ → ℝ), ContinuousAt E t →
      Monotone l → Antitone r →
      (∀ n,l n ≤ t) → (∀ n,t ≤ r n) →
      Tendsto l atTop (𝓝 t) → Tendsto r atTop (𝓝 t) →
      ∀ᵐ ω ∂P, Tendsto (fun n => C (l n) ω) atTop (𝓝 (C t ω)) ∧
        Tendsto (fun n => C (r n) ω) atTop (𝓝 (C t ω)) := by
  intro G E
  have hS : StrictMono G := by
    intro a b hab
    exact ENNReal.inv_lt_inv.mpr (ENNReal.add_lt_add_right (by simp) (ENNReal.inv_lt_inv.mpr hab))
  have hG (a : ℝ≥0∞) : G a ≤ 1 := by
    change (a⁻¹+1)⁻¹ ≤ 1
    calc
      (a⁻¹+1)⁻¹ ≤ (1:ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr le_add_self
      _ = 1 := inv_one
  have hM (t : ℝ) : AEMeasurable (fun ω => G (C t ω)) P :=
    (((hC t).inv.add_const 1).inv)
  have hB (f : Ω → ℝ≥0∞) (hf : ∀ ω,f ω ≤ 1) : ∫⁻ ω,f ω ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞) ≠ ⊤) ((lintegral_mono hf).trans_eq (by simp))
  have hE : Monotone E := fun s t h => lintegral_mono fun ω => hS.monotone (hm ω h)
  refine ⟨hE.countable_not_continuousAt,?_⟩
  intro t l r hEt hl hr hlt hrt hl' hr'
  let L (n : ℕ) (ω : Ω) := G (C (l n) ω)
  let R (n : ℕ) (ω : Ω) := G (C (r n) ω)
  have hLm (ω : Ω) : Monotone (fun n => L n ω) := fun i j hij => hS.monotone (hm ω (hl hij))
  have hRm (ω : Ω) : Antitone (fun n => R n ω) := fun i j hij => hS.monotone (hm ω (hr hij))
  have hLi : ∫⁻ ω, (⨆ n,L n ω) ∂P = E t := by
    rw [lintegral_iSup' (fun n => hM (l n)) (.of_forall hLm)]
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hE.comp hl)) ((hEt.tendsto.comp hl'))
  have hRi : ∫⁻ ω, (⨅ n,R n ω) ∂P = E t := by
    rw [lintegral_iInf' (fun n => hM (r n)) (.of_forall hRm)
      (hB (R 0) (fun ω => hG _))]
    exact tendsto_nhds_unique (tendsto_atTop_iInf (hE.comp_antitone hr)) ((hEt.tendsto.comp hr'))
  have hLe : (fun ω => ⨆ n,L n ω) =ᵐ[P] fun ω => G (C t ω) := by
    apply ae_eq_of_ae_le_of_lintegral_le
    · exact .of_forall fun ω => iSup_le fun n => hS.monotone (hm ω (hlt n))
    · exact hB _ fun ω => iSup_le fun n => hG _
    · exact hM t
    · exact hLi.ge
  have hRe : (fun ω => G (C t ω)) =ᵐ[P] fun ω => ⨅ n,R n ω := by
    apply ae_eq_of_ae_le_of_lintegral_le
    · exact .of_forall fun ω => le_iInf fun n => hS.monotone (hm ω (hrt n))
    · exact hB _ fun ω => hG _
    · exact AEMeasurable.iInf fun n => hM (r n)
    · exact hRi.le
  have lift {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
      (hf : Tendsto (G ∘ f) atTop (𝓝 (G a))) : Tendsto f atTop (𝓝 a) := by
    rw [tendsto_order] at hf ⊢
    exact ⟨fun x hx => (hf.1 _ (hS hx)).mono fun n h => hS.lt_iff_lt.mp h,
      fun x hx => (hf.2 _ (hS hx)).mono fun n h => hS.lt_iff_lt.mp h⟩
  filter_upwards [hLe,hRe] with ω heL heR
  constructor
  · apply lift
    rw [← heL]
    exact tendsto_atTop_iSup (hLm ω)
  · apply lift
    rw [heR]
    exact tendsto_atTop_iInf (hRm ω)
