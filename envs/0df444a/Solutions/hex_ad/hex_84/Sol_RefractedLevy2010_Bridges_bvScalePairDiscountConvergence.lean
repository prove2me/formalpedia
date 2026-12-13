-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvScalePairDiscountConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:10:16.82515+00:00
-- url     : https://prove2.me/submissions/6c3fb034-b977-4f2b-a18a-d148ded2a517

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_ce.hex_4e.Thm_RefractedLevy2010_Bridges_scalePointwiseDiscountLimit
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_70.hex_d8.Thm_RefractedLevy2010_Bridges_spatialMonotoneScaleLocalUniform

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q Q : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (qn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q) (hLim : Tendsto qn atTop (𝓝 q))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ x, Tendsto (fun n => Wn n x) atTop (𝓝 (W x))) ∧
    (∀ x, Tendsto (fun n => Vn n x) atTop (𝓝 (V x))) ∧
    ∀ K : Set ℝ, K ⊆ Ici 0 → IsCompact K →
      TendstoUniformlyOn Wn W atTop K ∧ TendstoUniformlyOn Vn V atTop K := by
  obtain ⟨s,hs,hTail⟩ := Bridges.shiftedExponentCommonTail X δ Q hδ (hq.trans hQ)
  have hs0 := zero_le_one.trans hs
  have toScale (u : ℝ) (F : ℝ → ℝ) (hF : IsScaleFunction X u F) : IsScale X.ψ u F :=
    ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1,fun θ hθ H => by simpa only [neg_mul] using hF.2.2.2.2 θ hθ H⟩
  have hWp := Bridges.scalePointwiseDiscountLimit X.ψ q qn hLim W Wn (toScale q W hW)
    (fun n => toScale (qn n) (Wn n) (hWn n)) s hs0
    (fun θ H => hQ.trans_lt (hTail θ H).2) (fun n θ H => (hqn n).2.trans_lt (hTail θ H).2)
  have hVp := Bridges.scalePointwiseDiscountLimit (fun θ => X.ψ θ-δ*θ) q qn hLim V Vn hV hVn s hs0
    (fun θ H => hQ.trans_lt (hTail θ H).1) (fun n θ H => (hqn n).2.trans_lt (hTail θ H).1)
  have hd := hδ.1.trans (hδ.2 hBV)
  have hW0 : ∀ n, Wn n 0 = W 0 := fun n =>
    (Bridges.bvScaleOriginExact X (qn n) (hqn n).1 hBV hd _ (hWn n)).trans
      (Bridges.bvScaleOriginExact X q hq hBV hd _ hW).symm
  obtain ⟨Y,_,hσ,hν,hψ,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hYbv : Y.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using hBV
  have hYd : 0 < Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hBV)
  have shifted (u : ℝ) (F : ℝ → ℝ) (hF : IsScale (fun θ => X.ψ θ-δ*θ) u F) :
      IsScaleFunction Y u F := by
    refine ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hF.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  have hV0 : ∀ n, Vn n 0 = V 0 := fun n =>
    (Bridges.bvScaleOriginExact Y (qn n) (hqn n).1 hYbv hYd _ (shifted _ _ (hVn n))).trans
      (Bridges.bvScaleOriginExact Y q hq hYbv hYd _ (shifted _ _ hV)).symm
  have hWa (x : ℝ) : Tendsto (fun n => Wn n x) atTop (𝓝 (W x)) := by
    rcases lt_trichotomy x 0 with h|rfl|h
    · simp only [hW.1 x h,(hWn _).1 x h,tendsto_const_nhds]
    · simp only [hW0,tendsto_const_nhds]
    · exact hWp x h
  have hVa (x : ℝ) : Tendsto (fun n => Vn n x) atTop (𝓝 (V x)) := by
    rcases lt_trichotomy x 0 with h|rfl|h
    · simp only [hV.1 x h,(hVn _).1 x h,tendsto_const_nhds]
    · simp only [hV0,tendsto_const_nhds]
    · exact hVp x h
  exact ⟨hWa,hVa,fun K hK hKC => ⟨
    Bridges.spatialMonotoneScaleLocalUniform Wn W hW.2.2.1 (fun n => (hWn n).2.2.2.1)
      (fun x _ => hWa x) K hK hKC,
    Bridges.spatialMonotoneScaleLocalUniform Vn V hV.2.2.1 (fun n => (hVn n).2.2.2.1)
      (fun x _ => hVa x) K hK hKC⟩⟩
