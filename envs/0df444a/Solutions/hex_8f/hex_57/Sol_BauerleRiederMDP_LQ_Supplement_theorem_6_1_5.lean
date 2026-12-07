-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_6_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:03:47.250121+00:00
-- url     : https://prove2.me/submissions/e6d08589-92ae-4847-8f2a-e6f0f078eece

import Mathlib
import Definitions.hex_de.hex_e5.Def_BauerleRiederMDP_LQ_Supplement_BinomBayes
import Definitions.hex_ae.hex_a7.Def_BauerleRiederMDP_LQ_Supplement_BinomBayes_Phi
import Definitions.hex_48.hex_af.Def_BauerleRiederMDP_LQ_Supplement_BinomBayes_obj
import Definitions.hex_37.hex_50.Def_BauerleRiederMDP_LQ_Supplement_BinomBayes_dSeq
import Definitions.hex_12.hex_79.Def_BauerleRiederMDP_LQ_Supplement_BinomBayes_posterior

open MeasureTheory

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 6.1.5** (corrected index range) (Bäuerle & Rieder, *Markov Decision Processes with
Applications to Finance* (2011), Theorem 6.1.5, p.180, PDF 193, binomial model of pp.178–179,
PDF 191–192). For all `n` and `ρ ∈ D_{Q_0}` it holds: `α*_n(ρ) ≥ α*_n(ρ̄)` if `0 < γ < 1` and
`α*_n(ρ) ≤ α*_n(ρ̄)` if `γ < 0`. Here `α*_n(ρ)` is the optimal fraction invested in the stock, the
maximum point of (6.4), and `α*_n(ρ̄)` is the complete-observation case `ρ = δ_{ρ̄}`,
`ρ̄ = ∫ θ ρ(dθ)`.

**Formalization Note.** `α*_n` is a maximum point over `[0, 1]` of `α ↦ obj(d_{n−1}, ρ, α)`, the
objective of (6.4) with the continuation values `d_{n−1}` of (6.4); it exists for `n ≥ 1` stages to
go, correcting the book's index slip "`n ∈ ℕ_0`" (for `n = 0` there is no decision). The statement
is made for every maximum point (the maximum point is unique since `d < 1 + i < u`). `ρ` ranges
over the posteriors `μ̂(·|m, k)`, `m ≤ k`, of an arbitrary prior `Q_0` on `(0, 1)`. -/
theorem solution (B : BinomBayes) (n : ℕ) (hn : 1 ≤ n) (m k : ℕ) (hmk : m ≤ k)
    (α α' : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα' : α' ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      B.obj (B.dSeq (n - 1)) (B.posterior m k) a ≤ B.obj (B.dSeq (n - 1)) (B.posterior m k) α)
    (hmax' : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      B.obj (B.dSeq (n - 1)) (Measure.dirac (∫ θ, θ ∂B.posterior m k)) a ≤
        B.obj (B.dSeq (n - 1)) (Measure.dirac (∫ θ, θ ∂B.posterior m k)) α') :
    (0 < B.γ → α' ≤ α) ∧ (B.γ < 0 → α ≤ α') := by
      classical
      -- generic density lemma
      have hG : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → ρ (Set.Ioo (0:ℝ) 1)ᶜ = 0 →
          ∀ g : ℝ → ℝ, Continuous g → (∀ θ ∈ Set.Ioo (0:ℝ) 1, 0 < g θ ∧ g θ ≤ 1) →
          (IsProbabilityMeasure ((∫⁻ θ, ENNReal.ofReal (g θ) ∂ρ)⁻¹ •
              ρ.withDensity (fun θ => ENNReal.ofReal (g θ))) ∧
            ((∫⁻ θ, ENNReal.ofReal (g θ) ∂ρ)⁻¹ •
              ρ.withDensity (fun θ => ENNReal.ofReal (g θ))) (Set.Ioo (0:ℝ) 1)ᶜ = 0) ∧
          (∀ f : ℝ → ℝ, ∫ θ, f θ ∂((∫⁻ θ, ENNReal.ofReal (g θ) ∂ρ)⁻¹ •
              ρ.withDensity (fun θ => ENNReal.ofReal (g θ))) = (∫ θ, g θ ∂ρ)⁻¹ * ∫ θ, g θ * f θ ∂ρ) ∧
          0 < ∫ θ, g θ ∂ρ := by
        intro ρ hρ hρ0 g hg hgb
        have hae : ∀ᵐ θ ∂ρ, θ ∈ Set.Ioo (0:ℝ) 1 := mem_ae_iff.2 hρ0
        have hint : Integrable g ρ := by
          refine Integrable.of_bound hg.aestronglyMeasurable 1 ?_
          filter_upwards [hae] with θ hθ
          rw [Real.norm_eq_abs, abs_of_pos (hgb θ hθ).1]; exact (hgb θ hθ).2
        have hgnn : 0 ≤ᵐ[ρ] g := by
          filter_upwards [hae] with θ hθ
          exact (hgb θ hθ).1.le
        have hcE : ∫⁻ θ, ENNReal.ofReal (g θ) ∂ρ = ENNReal.ofReal (∫ θ, g θ ∂ρ) :=
          (ofReal_integral_eq_lintegral_ofReal hint hgnn).symm
        have hIoo : ρ (Set.Ioo (0:ℝ) 1) = 1 := by
          have := measure_add_measure_compl (μ := ρ) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
          rw [hρ0, add_zero, measure_univ] at this
          exact this
        have hpos : 0 < ∫ θ, g θ ∂ρ := by
          rw [integral_pos_iff_support_of_nonneg_ae hgnn hint]
          calc (0:ENNReal) < ρ (Set.Ioo (0:ℝ) 1) := by rw [hIoo]; exact one_pos
            _ ≤ ρ (Function.support g) := by
              apply measure_mono
              intro θ hθ
              exact (hgb θ hθ).1.ne'
        have hc0 : ∫⁻ θ, ENNReal.ofReal (g θ) ∂ρ ≠ 0 := by
          rw [hcE]; exact (ENNReal.ofReal_pos.2 hpos).ne'
        have hctop : ∫⁻ θ, ENNReal.ofReal (g θ) ∂ρ ≠ ⊤ := by
          rw [hcE]; exact ENNReal.ofReal_ne_top
        have hGm : Measurable fun θ => ENNReal.ofReal (g θ) :=
          ENNReal.measurable_ofReal.comp hg.measurable
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_, hpos⟩
        · rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            smul_eq_mul, ENNReal.inv_mul_cancel hc0 hctop]
        · rw [Measure.smul_apply, withDensity_apply _ measurableSet_Ioo.compl,
            Measure.restrict_eq_zero.2 hρ0, lintegral_zero_measure, smul_eq_mul, mul_zero]
        · intro f
          rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hGm
            (Filter.Eventually.of_forall fun θ => ENNReal.ofReal_lt_top), hcE,
            ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
          congr 1
          apply integral_congr_ae
          filter_upwards [hae] with θ hθ
          simp only [smul_eq_mul]
          rw [ENNReal.toReal_ofReal (hgb θ hθ).1.le]
      have hInt : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → ρ (Set.Ioo (0:ℝ) 1)ᶜ = 0 →
          ∀ f : ℝ → ℝ, Continuous f → (∀ θ ∈ Set.Ioo (0:ℝ) 1, |f θ| ≤ 1) → Integrable f ρ := by
        intro ρ hρ hρ0 f hf hfb
        have hae : ∀ᵐ θ ∂ρ, θ ∈ Set.Ioo (0:ℝ) 1 := mem_ae_iff.2 hρ0
        refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
        filter_upwards [hae] with θ hθ
        rw [Real.norm_eq_abs]; exact hfb θ hθ
      have hPhiT : ∀ ρ : Measure ℝ, BinomBayes.Phi ρ true =
          (∫⁻ θ, ENNReal.ofReal θ ∂ρ)⁻¹ • ρ.withDensity fun θ => ENNReal.ofReal θ := fun ρ => rfl
      have hPhiF : ∀ ρ : Measure ℝ, BinomBayes.Phi ρ false =
          (∫⁻ θ, ENNReal.ofReal (1 - θ) ∂ρ)⁻¹ • ρ.withDensity fun θ => ENNReal.ofReal (1 - θ) :=
        fun ρ => rfl
      have hgT : ∀ θ ∈ Set.Ioo (0:ℝ) 1, 0 < θ ∧ θ ≤ 1 := fun θ h => ⟨h.1, h.2.le⟩
      have hgF : ∀ θ ∈ Set.Ioo (0:ℝ) 1, 0 < 1 - θ ∧ 1 - θ ≤ 1 :=
        fun θ h => ⟨by linarith [h.2], by linarith [h.1]⟩
      have hS1 : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → ρ (Set.Ioo (0:ℝ) 1)ᶜ = 0 →
          ∀ b : Bool, IsProbabilityMeasure (BinomBayes.Phi ρ b) ∧
            BinomBayes.Phi ρ b (Set.Ioo (0:ℝ) 1)ᶜ = 0 := by
        intro ρ hρ hρ0 b
        cases b
        · rw [hPhiF]; exact (hG ρ hρ hρ0 (fun θ => 1 - θ) (by fun_prop) hgF).1
        · rw [hPhiT]; exact (hG ρ hρ hρ0 (fun θ => θ) (by fun_prop) hgT).1
      have hmean : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → ρ (Set.Ioo (0:ℝ) 1)ᶜ = 0 →
          0 < ∫ θ, θ ∂ρ ∧ ∫ θ, θ ∂ρ < 1 := by
        intro ρ hρ hρ0
        have h1 := (hG ρ hρ hρ0 (fun θ => θ) (by fun_prop) hgT).2.2
        have h2 := (hG ρ hρ hρ0 (fun θ => 1 - θ) (by fun_prop) hgF).2.2
        have hi : Integrable (fun θ : ℝ => θ) ρ :=
          hInt ρ hρ hρ0 _ (by fun_prop) (fun θ h => by rw [abs_of_pos h.1]; exact h.2.le)
        rw [integral_sub (integrable_const 1) hi] at h2
        simp only [integral_const, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
          probReal_univ, one_smul] at h2
        exact ⟨h1, by linarith⟩
      have hscal : ∀ (ν : Measure ℝ) (a b : ENNReal), IsProbabilityMeasure (a • ν) →
          IsProbabilityMeasure (b • ν) → a • ν = b • ν := by
        intro ν a b ha hb
        have h1 := ha.measure_univ
        have h2 := hb.measure_univ
        rw [Measure.smul_apply, smul_eq_mul] at h1 h2
        rw [ENNReal.eq_inv_of_mul_eq_one_left h1, ENNReal.eq_inv_of_mul_eq_one_left h2]
      have hcomm : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → ρ (Set.Ioo (0:ℝ) 1)ᶜ = 0 →
          BinomBayes.Phi (BinomBayes.Phi ρ true) false = BinomBayes.Phi (BinomBayes.Phi ρ false) true := by
        intro ρ hρ hρ0
        have hT := hS1 ρ hρ hρ0 true
        have hF := hS1 ρ hρ hρ0 false
        have hTF := (hS1 _ hT.1 hT.2 false).1
        have hFT := (hS1 _ hF.1 hF.2 true).1
        have hm1 : Measurable fun θ : ℝ => ENNReal.ofReal θ := ENNReal.measurable_ofReal.comp measurable_id
        have hm2 : Measurable fun θ : ℝ => ENNReal.ofReal (1 - θ) :=
          ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)
        have e1 : BinomBayes.Phi (BinomBayes.Phi ρ true) false =
            ((∫⁻ θ, ENNReal.ofReal (1 - θ) ∂(BinomBayes.Phi ρ true))⁻¹ *
              (∫⁻ θ, ENNReal.ofReal θ ∂ρ)⁻¹) •
              ρ.withDensity ((fun θ : ℝ => ENNReal.ofReal θ) * fun θ => ENNReal.ofReal (1 - θ)) := by
          rw [hPhiF (BinomBayes.Phi ρ true), hPhiT ρ, withDensity_smul_measure,
            ← withDensity_mul ρ hm1 hm2, smul_smul]
        have e2 : BinomBayes.Phi (BinomBayes.Phi ρ false) true =
            ((∫⁻ θ, ENNReal.ofReal θ ∂(BinomBayes.Phi ρ false))⁻¹ *
              (∫⁻ θ, ENNReal.ofReal (1 - θ) ∂ρ)⁻¹) •
              ρ.withDensity ((fun θ : ℝ => ENNReal.ofReal θ) * fun θ => ENNReal.ofReal (1 - θ)) := by
          rw [hPhiT (BinomBayes.Phi ρ false), hPhiF ρ, withDensity_smul_measure,
            mul_comm (fun θ : ℝ => ENNReal.ofReal θ), ← withDensity_mul ρ hm2 hm1, smul_smul]
        rw [e1, e2]
        rw [e1] at hTF
        rw [e2] at hFT
        exact hscal _ _ _ hTF hFT
      have hmono : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → ρ (Set.Ioo (0:ℝ) 1)ᶜ = 0 →
          ∫ θ, θ ∂(BinomBayes.Phi ρ false) ≤ ∫ θ, θ ∂(BinomBayes.Phi ρ true) := by
        intro ρ hρ hρ0
        have hT := hG ρ hρ hρ0 (fun θ => θ) (by fun_prop) hgT
        have hF := hG ρ hρ hρ0 (fun θ => 1 - θ) (by fun_prop) hgF
        rw [hPhiT, hPhiF, hT.2.1, hF.2.1]
        have hi : Integrable (fun θ : ℝ => θ) ρ :=
          hInt ρ hρ hρ0 _ (by fun_prop) (fun θ h => by rw [abs_of_pos h.1]; exact h.2.le)
        have hi2 : Integrable (fun θ : ℝ => θ * θ) ρ :=
          hInt ρ hρ hρ0 _ (by fun_prop) (fun θ h => by
            rw [abs_of_pos (mul_pos h.1 h.1)]; nlinarith [h.1, h.2])
        have hi3 : Integrable (fun θ : ℝ => 2 * (∫ θ, θ ∂ρ) * θ - (∫ θ, θ ∂ρ) ^ 2) ρ :=
          (hi.const_mul _).sub (integrable_const _)
        have hi4 : Integrable (fun θ : ℝ => 2 * (∫ θ, θ ∂ρ) * θ) ρ := hi.const_mul _
        have h1E : ∫ θ, (1 - θ) ∂ρ = 1 - ∫ θ, θ ∂ρ := by
          rw [integral_sub (integrable_const 1) hi]; simp
        have h2E : ∫ θ, (1 - θ) * θ ∂ρ = (∫ θ, θ ∂ρ) - ∫ θ, θ * θ ∂ρ := by
          have : (fun θ : ℝ => (1 - θ) * θ) = fun θ => θ - θ * θ := by ext θ; ring
          rw [this, integral_sub hi hi2]
        have hvar : (∫ θ, θ ∂ρ) ^ 2 ≤ ∫ θ, θ * θ ∂ρ := by
          have h0 : 0 ≤ ∫ θ, (θ - ∫ θ, θ ∂ρ) ^ 2 ∂ρ := integral_nonneg fun θ => sq_nonneg _
          have : (fun θ : ℝ => (θ - ∫ θ, θ ∂ρ) ^ 2) =
              fun θ => θ * θ - (2 * (∫ θ, θ ∂ρ) * θ - (∫ θ, θ ∂ρ) ^ 2) := by
            ext θ; ring
          rw [this, integral_sub hi2 hi3, integral_sub hi4 (integrable_const _),
            integral_const_mul] at h0
          simp at h0
          nlinarith
        rw [h1E, h2E]
        have hm := hmean ρ hρ hρ0
        rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (by linarith [hm.2]) hm.1]
        nlinarith
      have hδ : ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ b : Bool, BinomBayes.Phi (Measure.dirac p) b = Measure.dirac p := by
        intro p hp b
        cases b
        · rw [hPhiF, lintegral_dirac, dirac_withDensity, smul_smul,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by linarith [hp.2])).ne' ENNReal.ofReal_ne_top,
            one_smul]
        · rw [hPhiT, lintegral_dirac, dirac_withDensity, smul_smul,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hp.1).ne' ENNReal.ofReal_ne_top, one_smul]
      have hδS : ∀ p ∈ Set.Ioo (0:ℝ) 1, (Measure.dirac p) (Set.Ioo (0:ℝ) 1)ᶜ = 0 := by
        intro p hp
        rw [Measure.dirac_apply' _ measurableSet_Ioo.compl]
        simp [hp]
      have hi1 : 0 < 1 + B.i := by linarith [B.i_nonneg]
      have hc : 0 < (1 + B.i) ^ (-B.γ) := Real.rpow_pos_of_pos hi1 _
      have hxp : ∀ a ∈ Set.Icc (0:ℝ) 1, 0 < 1 + B.i + a * (B.u - 1 - B.i) := by
        intro a ha; nlinarith [ha.1, ha.2, B.lt_u, B.i_nonneg]
      have hyp : ∀ a ∈ Set.Icc (0:ℝ) 1, 0 < 1 + B.i + a * (B.dd - 1 - B.i) := by
        intro a ha; nlinarith [ha.1, ha.2, B.dd_lt, B.dd_pos]
      have hxy : ∀ a ∈ Set.Icc (0:ℝ) 1,
          1 + B.i + a * (B.dd - 1 - B.i) ≤ 1 + B.i + a * (B.u - 1 - B.i) := by
        intro a ha; nlinarith [ha.1, ha.2, B.dd_lt, B.lt_u]
      haveI : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
      have hatt : ∀ (v : Measure ℝ → ℝ) (ρ : Measure ℝ),
          BddAbove (Set.range fun a : Set.Icc (0:ℝ) 1 => B.obj v ρ a) ∧
          ∃ a : Set.Icc (0:ℝ) 1, B.obj v ρ a = ⨆ a : Set.Icc (0:ℝ) 1, B.obj v ρ a := by
        intro v ρ
        have h1 : Continuous fun a : Set.Icc (0:ℝ) 1 => (1 + B.i + (a:ℝ) * (B.u - 1 - B.i)) ^ B.γ :=
          Continuous.rpow_const (by fun_prop) (fun a => Or.inl (hxp a a.2).ne')
        have h2 : Continuous fun a : Set.Icc (0:ℝ) 1 => (1 + B.i + (a:ℝ) * (B.dd - 1 - B.i)) ^ B.γ :=
          Continuous.rpow_const (by fun_prop) (fun a => Or.inl (hyp a a.2).ne')
        have hcont : Continuous fun a : Set.Icc (0:ℝ) 1 => B.obj v ρ a :=
          ((continuous_const.mul h1).add (continuous_const.mul h2)).mul continuous_const
        have hK := isCompact_range hcont
        refine ⟨hK.bddAbove, ?_⟩
        obtain ⟨a, ha⟩ := hK.sSup_mem (Set.range_nonempty _)
        exact ⟨a, ha⟩
      obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, ∀ a, X a = (1 + B.i + a * (B.u - 1 - B.i)) ^ B.γ :=
        ⟨_, fun _ => rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, ∀ a, Y a = (1 + B.i + a * (B.dd - 1 - B.i)) ^ B.γ :=
        ⟨_, fun _ => rfl⟩
      obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = (1 + B.i) ^ (-B.γ) := ⟨_, rfl⟩
      rw [← hcd] at hc
      have hobj : ∀ (v : Measure ℝ → ℝ) (ρ : Measure ℝ) (a : ℝ), B.obj v ρ a =
          (v (BinomBayes.Phi ρ true) * (∫ θ, θ ∂ρ) * X a +
            v (BinomBayes.Phi ρ false) * (1 - ∫ θ, θ ∂ρ) * Y a) * c := by
        intro v ρ a; rw [hX, hY, hcd]; rfl
      have hXp : ∀ a ∈ Set.Icc (0:ℝ) 1, 0 < X a := fun a ha => by
        rw [hX]; exact Real.rpow_pos_of_pos (hxp a ha) _
      have hYp : ∀ a ∈ Set.Icc (0:ℝ) 1, 0 < Y a := fun a ha => by
        rw [hY]; exact Real.rpow_pos_of_pos (hyp a ha) _
      have hXY : ∀ a ∈ Set.Icc (0:ℝ) 1, (0 < B.γ → Y a ≤ X a) ∧ (B.γ < 0 → X a ≤ Y a) := by
        intro a ha
        rw [hX, hY]
        exact ⟨fun hg => Real.rpow_le_rpow (hyp a ha).le (hxy a ha) hg.le,
          fun hg => Real.rpow_le_rpow_of_nonpos (hyp a ha) (hxy a ha) hg.le⟩
      have hd0 : ∀ ρ, B.dSeq 0 ρ = 1 / B.γ := fun ρ => by rw [BinomBayes.dSeq]
      have hdS : ∀ j ρ, B.dSeq (j+1) ρ = ⨆ α : Set.Icc (0:ℝ) 1, B.obj (B.dSeq j) ρ α :=
        fun j ρ => by rw [BinomBayes.dSeq]
      have hsign : ∀ j : ℕ, ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → ρ (Set.Ioo (0:ℝ) 1)ᶜ = 0 →
          0 < B.γ * B.dSeq j ρ := by
        intro j
        induction j with
        | zero =>
          intro ρ _ _
          rw [hd0, mul_one_div_cancel B.γ_ne]; exact one_pos
        | succ j ih =>
          intro ρ hρ hρ0
          obtain ⟨a, ha⟩ := (hatt (B.dSeq j) ρ).2
          rw [hdS, ← ha, hobj]
          have hA := ih _ (hS1 ρ hρ hρ0 true).1 (hS1 ρ hρ hρ0 true).2
          have hB := ih _ (hS1 ρ hρ hρ0 false).1 (hS1 ρ hρ hρ0 false).2
          have hm := hmean ρ hρ hρ0
          have hXa := hXp a a.2
          have hYa := hYp a a.2
          generalize B.dSeq j (BinomBayes.Phi ρ true) = A at hA ⊢
          generalize B.dSeq j (BinomBayes.Phi ρ false) = Bv at hB ⊢
          generalize ∫ θ, θ ∂ρ = p at hm ⊢
          have := mul_pos (add_pos (mul_pos (mul_pos hA hm.1) hXa)
            (mul_pos (mul_pos hB (sub_pos.2 hm.2)) hYa)) hc
          linarith
      have hmon : ∀ j : ℕ, ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → ρ (Set.Ioo (0:ℝ) 1)ᶜ = 0 →
          B.dSeq j (BinomBayes.Phi ρ false) ≤ B.dSeq j (BinomBayes.Phi ρ true) := by
        intro j
        induction j with
        | zero => intro ρ _ _; rw [hd0, hd0]
        | succ j ih =>
          intro ρ hρ hρ0
          have T := hS1 ρ hρ hρ0 true
          have F := hS1 ρ hρ hρ0 false
          obtain ⟨a, ha⟩ := (hatt (B.dSeq j) (BinomBayes.Phi ρ false)).2
          rw [hdS, hdS, ← ha]
          refine le_trans ?_ (le_ciSup (hatt (B.dSeq j) (BinomBayes.Phi ρ true)).1 a)
          rw [hobj, hobj, ← hcomm ρ hρ hρ0]
          have h1 := ih _ T.1 T.2
          have h2 := ih _ F.1 F.2
          rw [← hcomm ρ hρ hρ0] at h2
          have hb := hsign j _ (hS1 _ T.1 T.2 false).1 (hS1 _ T.1 T.2 false).2
          have hpu := hmean _ T.1 T.2
          have hpd := hmean _ F.1 F.2
          have hpp := hmono ρ hρ hρ0
          have hXY' := hXY a a.2
          have hXa := hXp a a.2
          have hYa := hYp a a.2
          generalize B.dSeq j (BinomBayes.Phi (BinomBayes.Phi ρ true) false) = b at *
          generalize B.dSeq j (BinomBayes.Phi (BinomBayes.Phi ρ true) true) = a' at *
          generalize B.dSeq j (BinomBayes.Phi (BinomBayes.Phi ρ false) false) = e at *
          generalize ∫ θ, θ ∂(BinomBayes.Phi ρ true) = pu at *
          generalize ∫ θ, θ ∂(BinomBayes.Phi ρ false) = pd at *
          generalize X a = Xa at *
          generalize Y a = Ya at *
          have hbXY : 0 ≤ b * (Xa - Ya) := by
            rcases lt_or_gt_of_ne B.γ_ne with hg | hg
            · have : b < 0 := neg_of_mul_pos_right hb hg.le
              exact mul_nonneg_of_nonpos_of_nonpos this.le (sub_nonpos.2 (hXY'.2 hg))
            · exact mul_nonneg (pos_of_mul_pos_right hb hg.le).le (sub_nonneg.2 (hXY'.1 hg))
          apply mul_le_mul_of_nonneg_right _ hc.le
          have t1 : 0 ≤ (a' - b) * pu * Xa :=
            mul_nonneg (mul_nonneg (sub_nonneg.2 h1) hpu.1.le) hXa.le
          have t2 : 0 ≤ (b - e) * (1 - pd) * Ya :=
            mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_pos.2 hpd.2).le) hYa.le
          have t3 : 0 ≤ (pu - pd) * (b * (Xa - Ya)) := mul_nonneg (sub_nonneg.2 hpp) hbXY
          linarith
      have hsc : ∀ s t : ℝ, 0 < s → 0 < t → s ≠ t →
          (0 < B.γ → (s ^ B.γ + t ^ B.γ) / 2 < ((s + t) / 2) ^ B.γ) ∧
          (B.γ < 0 → ((s + t) / 2) ^ B.γ < (s ^ B.γ + t ^ B.γ) / 2) := by
        intro s t hs ht hst
        constructor
        · intro hg
          have := (Real.strictConcaveOn_rpow hg B.γ_lt).2 (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 ht.le)
            hst (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
          simp only [smul_eq_mul] at this
          have e : 1/2*s + 1/2*t = (s+t)/2 := by ring
          rw [e] at this; linarith
        · intro hg
          have hM : 0 < (s + t) / 2 := by positivity
          have hsq : 0 < (s - t) ^ 2 := by have := sub_ne_zero.2 hst; positivity
          have hst2 : s * t < ((s + t) / 2) ^ 2 := by nlinarith
          have e1 : ((s + t) / 2) ^ B.γ = (((s + t) / 2) ^ 2) ^ (B.γ / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; congr 1; push_cast; ring
          have es : s ^ B.γ = (s ^ (B.γ / 2)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; push_cast; ring
          have et : t ^ B.γ = (t ^ (B.γ / 2)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
          have e3 : (s * t) ^ (B.γ / 2) = s ^ (B.γ / 2) * t ^ (B.γ / 2) := Real.mul_rpow hs.le ht.le
          have hlt : (((s + t) / 2) ^ 2) ^ (B.γ / 2) < (s * t) ^ (B.γ / 2) :=
            Real.rpow_lt_rpow_of_neg (mul_pos hs ht) hst2 (by linarith)
          rw [e1, es, et]; rw [e3] at hlt
          nlinarith [sq_nonneg (s ^ (B.γ / 2) - t ^ (B.γ / 2))]
      have hconv : ∀ p : ℝ, 0 < p → p < 1 → ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, a ≠ b →
          (0 < B.γ → ((p * X a + (1 - p) * Y a) + (p * X b + (1 - p) * Y b)) / 2 <
              p * X ((a + b) / 2) + (1 - p) * Y ((a + b) / 2)) ∧
          (B.γ < 0 → p * X ((a + b) / 2) + (1 - p) * Y ((a + b) / 2) <
              ((p * X a + (1 - p) * Y a) + (p * X b + (1 - p) * Y b)) / 2) := by
        intro p hp0 hp1 a ha b hb hab
        have hne : a - b ≠ 0 := sub_ne_zero.2 hab
        have hxne : 1 + B.i + a * (B.u - 1 - B.i) ≠ 1 + B.i + b * (B.u - 1 - B.i) := by
          intro h
          have : (a - b) * (B.u - 1 - B.i) = 0 := by linarith
          rcases mul_eq_zero.1 this with h' | h'
          · exact hne h'
          · linarith [B.lt_u]
        have hyne : 1 + B.i + a * (B.dd - 1 - B.i) ≠ 1 + B.i + b * (B.dd - 1 - B.i) := by
          intro h
          have : (a - b) * (B.dd - 1 - B.i) = 0 := by linarith
          rcases mul_eq_zero.1 this with h' | h'
          · exact hne h'
          · linarith [B.dd_lt]
        have hxm : 1 + B.i + (a + b) / 2 * (B.u - 1 - B.i) =
            ((1 + B.i + a * (B.u - 1 - B.i)) + (1 + B.i + b * (B.u - 1 - B.i))) / 2 := by ring
        have hym : 1 + B.i + (a + b) / 2 * (B.dd - 1 - B.i) =
            ((1 + B.i + a * (B.dd - 1 - B.i)) + (1 + B.i + b * (B.dd - 1 - B.i))) / 2 := by ring
        have hX' := hsc _ _ (hxp a ha) (hxp b hb) hxne
        have hY' := hsc _ _ (hyp a ha) (hyp b hb) hyne
        rw [hX, hX, hX, hY, hY, hY, hxm, hym]
        constructor
        · intro hg
          have h1 := hX'.1 hg
          have h2 := hY'.1 hg
          nlinarith
        · intro hg
          have h1 := hX'.2 hg
          have h2 := hY'.2 hg
          nlinarith
      -- main argument
      haveI := B.Q0_prob
      have hρS := (hG B.Q0 B.Q0_prob B.Q0_Ioo (fun θ => θ ^ m * (1 - θ) ^ (k - m)) (by fun_prop)
        (fun θ hθ => ⟨mul_pos (pow_pos hθ.1 _) (pow_pos (sub_pos.2 hθ.2) _),
          mul_le_one₀ (pow_le_one₀ hθ.1.le hθ.2.le) (pow_pos (sub_pos.2 hθ.2) _).le
            (pow_le_one₀ (sub_pos.2 hθ.2).le (by linarith [hθ.1]))⟩)).1
      have hpost : B.posterior m k = (∫⁻ θ, ENNReal.ofReal (θ ^ m * (1 - θ) ^ (k - m)) ∂B.Q0)⁻¹ •
          B.Q0.withDensity (fun θ => ENNReal.ofReal (θ ^ m * (1 - θ) ^ (k - m))) := rfl
      rw [← hpost] at hρS
      obtain ⟨hρP, hρ0⟩ := hρS
      generalize B.posterior m k = ρ at hρP hρ0 hmax hmax'
      have hp := hmean ρ hρP hρ0
      have hpI : ∫ θ, θ ∂ρ ∈ Set.Ioo (0:ℝ) 1 := hp
      simp only [hobj, hδ _ hpI, integral_dirac] at hmax hmax'
      have hV := hsign (n - 1) (Measure.dirac (∫ θ, θ ∂ρ)) inferInstance (hδS _ hpI)
      have hAB := hmon (n - 1) ρ hρP hρ0
      have hBs := hsign (n - 1) _ (hS1 ρ hρP hρ0 false).1 (hS1 ρ hρP hρ0 false).2
      generalize B.dSeq (n - 1) (Measure.dirac (∫ θ, θ ∂ρ)) = V at hV hmax'
      generalize B.dSeq (n - 1) (BinomBayes.Phi ρ true) = A at hAB hmax
      generalize B.dSeq (n - 1) (BinomBayes.Phi ρ false) = Bv at hAB hBs hmax
      generalize ∫ θ, θ ∂ρ = p at hp hpI hmax hmax'
      have hmid : (α + α') / 2 ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by linarith [hα.1, hα'.1], by linarith [hα.2, hα'.2]⟩
      have hmid' : (α' + α) / 2 ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by linarith [hα.1, hα'.1], by linarith [hα.2, hα'.2]⟩
      constructor
      · intro hg
        by_contra hlt
        push_neg at hlt
        have hV' : 0 < V := pos_of_mul_pos_right hV hg.le
        have hB' : 0 < Bv := pos_of_mul_pos_right hBs hg.le
        have hVc := mul_pos hV' hc
        have k1 : V * c * (p * X α + (1 - p) * Y α) ≤ V * c * (p * X α' + (1 - p) * Y α') := by
          have := hmax' α hα; linarith
        have k2 : V * c * (p * X ((α + α') / 2) + (1 - p) * Y ((α + α') / 2)) ≤
            V * c * (p * X α' + (1 - p) * Y α') := by
          have := hmax' _ hmid; linarith
        have k1' := le_of_mul_le_mul_left k1 hVc
        have k2' := le_of_mul_le_mul_left k2 hVc
        have k3 := (hconv p hp.1 hp.2 α hα α' hα' hlt.ne).1 hg
        have k4 : p * X α + (1 - p) * Y α < p * X α' + (1 - p) * Y α' := by linarith
        have k5 : X α ≤ X α' := by
          rw [hX, hX]
          exact Real.rpow_le_rpow (hxp α hα).le (by nlinarith [B.lt_u]) hg.le
        have k6 : 0 < c * (Bv * ((p * X α' + (1 - p) * Y α') - (p * X α + (1 - p) * Y α)) +
            (A - Bv) * p * (X α' - X α)) :=
          mul_pos hc (add_pos_of_pos_of_nonneg (mul_pos hB' (sub_pos.2 k4))
            (mul_nonneg (mul_nonneg (sub_nonneg.2 hAB) hp.1.le) (sub_nonneg.2 k5)))
        have := hmax α' hα'
        linarith
      · intro hg
        by_contra hlt
        push_neg at hlt
        have hV' : V < 0 := neg_of_mul_pos_right hV hg.le
        have hB' : Bv < 0 := neg_of_mul_pos_right hBs hg.le
        have hVc : V * c < 0 := mul_neg_of_neg_of_pos hV' hc
        have k1 : V * c * (p * X α + (1 - p) * Y α) ≤ V * c * (p * X α' + (1 - p) * Y α') := by
          have := hmax' α hα; linarith
        have k2 : V * c * (p * X ((α' + α) / 2) + (1 - p) * Y ((α' + α) / 2)) ≤
            V * c * (p * X α' + (1 - p) * Y α') := by
          have := hmax' _ hmid'; linarith
        have k1' : p * X α' + (1 - p) * Y α' ≤ p * X α + (1 - p) * Y α :=
          le_of_mul_le_mul_left (by linarith : (-(V * c)) * (p * X α' + (1 - p) * Y α') ≤
            (-(V * c)) * (p * X α + (1 - p) * Y α)) (neg_pos.2 hVc)
        have k2' : p * X α' + (1 - p) * Y α' ≤ p * X ((α' + α) / 2) + (1 - p) * Y ((α' + α) / 2) :=
          le_of_mul_le_mul_left (by linarith : (-(V * c)) * (p * X α' + (1 - p) * Y α') ≤
            (-(V * c)) * (p * X ((α' + α) / 2) + (1 - p) * Y ((α' + α) / 2))) (neg_pos.2 hVc)
        have k3 := (hconv p hp.1 hp.2 α' hα' α hα hlt.ne).2 hg
        have k4 : p * X α' + (1 - p) * Y α' < p * X α + (1 - p) * Y α := by linarith
        have k5 : X α ≤ X α' := by
          rw [hX, hX]
          exact Real.rpow_le_rpow_of_nonpos (hxp α' hα') (by nlinarith [B.lt_u]) hg.le
        have k6 : 0 < c * (Bv * ((p * X α' + (1 - p) * Y α') - (p * X α + (1 - p) * Y α)) +
            (A - Bv) * p * (X α' - X α)) :=
          mul_pos hc (add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg hB' (sub_neg.2 k4))
            (mul_nonneg (mul_nonneg (sub_nonneg.2 hAB) hp.1.le) (sub_nonneg.2 k5)))
        have := hmax α' hα'
        linarith
