-- Prove2me | solution 1 for RefractedLevy2010.scalePair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:31:35.203369+00:00
-- url     : https://prove2.me/submissions/70f98c62-1387-49f6-87dd-aa1aecd4442c

import Theorems.hex_3e.hex_69.Thm_RefractedLevy2010_Bridges_avramScaleExists
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Kyprianou.Ch08
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 ≤ q) :
    ∃ (W V : ℝ → ℝ) (p r : ℝ), IsScaleFunction X q W ∧
      IsScale (fun θ => X.ψ θ - δ*θ) q V ∧
      IsRoot X.ψ q p ∧ IsRoot (fun θ => X.ψ θ - δ*θ) q r ∧
      (0 < q → 0 < p ∧ p < r) := by
  obtain ⟨β,hβ,htail⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X δ q hδ hq
  obtain ⟨hy,hx⟩ := htail β le_rfl
  have hβ' : 0 ≤ β := zero_le_one.trans hβ
  obtain ⟨W,hW⟩ := RefractedLevy2010.Bridges.avramScaleExists X β q hβ' (hq.trans_lt hx) hq
  obtain ⟨Y,_,_,_,hY,_⟩ := RefractedLevy2010.Bridges.subtractDeterministicDrift X δ
  obtain ⟨V,hV⟩ := RefractedLevy2010.Bridges.avramScaleExists Y β q hβ'
    (by rw [hY]; exact hq.trans_lt hy) hq
  have hV' : IsScale (fun θ => X.ψ θ - δ*θ) q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ hqθ
    have hh := hV.2.2.2.2 θ hθ (by rwa [hY])
    simpa only [hY,neg_mul] using hh
  obtain ⟨hd,hd',hor⟩ := RefractedLevy2010.Bridges.scalePairRootDomains X δ q hδ hq
  exact ⟨W,V,Phi X.ψ q,Phi (fun θ => X.ψ θ - δ*θ) q,hW,hV',
    ⟨hd.1.2.1,hd.1.2.2⟩,⟨hd'.1.2.1,hd'.1.2.2⟩,hor⟩
