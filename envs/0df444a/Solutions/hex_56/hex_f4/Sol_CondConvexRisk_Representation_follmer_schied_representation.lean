-- Prove2me | solution 1 for CondConvexRisk.Representation.follmer_schied_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:59.604724+00:00
-- url     : https://prove2.me/submissions/66f0d2c6-5ab2-4149-9f3d-702f53ded75e

import Mathlib
import Definitions.hex_cb.hex_8d.Def_CondConvexRisk_Representation_UncondConvexRisk
import Theorems.hex_76.hex_60.Thm_CondConvexRisk_Representation_FS_ks_separation
import Theorems.hex_63.hex_15.Thm_CondConvexRisk_Representation_FS_fatou_of_continuousFromAbove

open MeasureTheory Filter Topology

namespace CondConvexRisk.Representation.FS.AuxFSRED

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma bound_of_memLp_top {f : Ω → ℝ} (hf : MemLp f ⊤ P) :
    ∃ K : ℝ, ∀ᵐ ω ∂P, |f ω| ≤ K := by
  refine ⟨(eLpNormEssSup f P).toReal, ?_⟩
  have hlt : eLpNormEssSup f P ≠ ⊤ := by
    have := hf.2; rw [eLpNorm_exponent_top] at this; exact this.ne
  filter_upwards [ae_le_eLpNormEssSup (μ := P) (f := f)] with ω hω
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  exact ENNReal.toReal_mono hlt hω

lemma int_mul {z g : Ω → ℝ} (hz : Integrable z P) (hg : MemLp g ⊤ P) :
    Integrable (fun ω => z ω * g ω) P := hz.mul_of_top_left hg

lemma term_le (ρ₀ : (Ω → ℝ) → ℝ) (X : Ω → ℝ) (hX : MemLp X ⊤ P) (Q : Measure Ω) :
    ((-(∫ ω, X ω ∂Q) : ℝ) : EReal) - minPenalty₀ P ρ₀ Q ≤ (ρ₀ X : EReal) := by
  have h : ((-(∫ ω, X ω ∂Q) - ρ₀ X : ℝ) : EReal) ≤ minPenalty₀ P ρ₀ Q :=
    le_iSup (fun Y : {Y : Ω → ℝ // MemLp Y ⊤ P} => ((-(∫ ω, Y.1 ω ∂Q) - ρ₀ Y.1 : ℝ) : EReal))
      ⟨X, hX⟩
  calc _ ≤ ((-(∫ ω, X ω ∂Q) : ℝ) : EReal) - ((-(∫ ω, X ω ∂Q) - ρ₀ X : ℝ) : EReal) :=
        EReal.sub_le_sub le_rfl h
    _ = (ρ₀ X : EReal) := by rw [← EReal.coe_sub]; congr 1; ring

theorem hard [IsProbabilityMeasure P] (ρ₀ : (Ω → ℝ) → ℝ) (hρ₀ : IsConvexRiskMeasure P ρ₀)
    (hcont : IsContinuousFromAbove₀ P ρ₀) (X : Ω → ℝ) (hX : MemLp X ⊤ P) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧
      ((ρ₀ X - ε : ℝ) : EReal) ≤ ((-(∫ ω, X ω ∂Q) : ℝ) : EReal) - minPenalty₀ P ρ₀ Q := by
  set X0 : Ω → ℝ := fun ω => X ω + (ρ₀ X - ε) with hX0def
  have hX0 : MemLp X0 ⊤ P := hX.add (memLp_const _)
  have cash' : ∀ (Y : Ω → ℝ) (c : ℝ), MemLp Y ⊤ P → ρ₀ (fun ω => Y ω + c) = ρ₀ Y - c :=
    fun Y c hY => hρ₀.cash Y c hY
  have hρX0 : ρ₀ X0 = ε := by rw [hX0def, cash' X _ hX]; ring
  have hconst : ∀ c : ℝ, ρ₀ (fun _ => c) = ρ₀ 0 - c := by
    intro c
    have := cash' (0 : Ω → ℝ) c (memLp_const (0:ℝ))
    simpa using this
  obtain ⟨K, hK⟩ := bound_of_memLp_top hX0
  set C : Set (Lp ℝ 2 P) := {g | MemLp (g : Ω → ℝ) ⊤ P ∧ ρ₀ (fun ω => g ω + X0 ω) ≤ 0} with hCdef
  -- convexity
  have hconv : Convex ℝ C := by
    intro g hg h hh a b ha hb hab
    have hae : (fun ω => (a • g + b • h : Lp ℝ 2 P) ω) =ᵐ[P] fun ω => a * g ω + b * h ω := by
      filter_upwards [Lp.coeFn_add (a • g) (b • h), Lp.coeFn_smul a g, Lp.coeFn_smul b h]
        with ω h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]; rfl
    have hm1 : MemLp (fun ω => a * g ω + b * h ω) ⊤ P := (hg.1.const_mul a).add (hh.1.const_mul b)
    refine ⟨hm1.ae_eq hae.symm, ?_⟩
    have hgX : MemLp (fun ω => g ω + X0 ω) ⊤ P := hg.1.add hX0
    have hhX : MemLp (fun ω => h ω + X0 ω) ⊤ P := hh.1.add hX0
    have hb' : b = 1 - a := by linarith
    have e1 : ρ₀ (fun ω => (a • g + b • h : Lp ℝ 2 P) ω + X0 ω) =
        ρ₀ (a • (fun ω => g ω + X0 ω) + (1 - a) • (fun ω => h ω + X0 ω)) := by
      apply hρ₀.ae_congr
      · exact (hm1.ae_eq hae.symm).add hX0
      · exact (hgX.const_smul a).add (hhX.const_smul (1 - a))
      · filter_upwards [hae] with ω hω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hω, hb']; ring
    rw [e1]
    calc _ ≤ a * ρ₀ (fun ω => g ω + X0 ω) + (1 - a) * ρ₀ (fun ω => h ω + X0 ω) :=
          hρ₀.convex _ _ a hgX hhX ha (by linarith)
      _ ≤ 0 := by nlinarith [hg.2, hh.2]
  -- closedness of bounded parts
  have hcl : ∀ R : ℝ, IsClosed (C ∩ {g : Lp ℝ 2 P | ∀ᵐ ω ∂P, |g ω| ≤ R}) := by
    intro R
    refine IsSeqClosed.isClosed ?_
    intro u g hu hlim
    obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hbd_all : ∀ᵐ ω ∂P, ∀ n, |u n ω| ≤ R := ae_all_iff.2 (fun n => (hu n).2)
    have hgR : ∀ᵐ ω ∂P, |g ω| ≤ R := by
      filter_upwards [hbd_all, hns] with ω hb ht
      exact le_of_tendsto' ((continuous_abs.tendsto _).comp ht) (fun i => hb (ns i))
    have hF := fatou_of_continuousFromAbove P ρ₀ hρ₀ hcont (fun n ω => u (ns n) ω + X0 ω)
      (fun ω => g ω + X0 ω) (R + K) 0
      (fun n => (hu (ns n)).1.1.add hX0)
      (fun n => by
        filter_upwards [(hu (ns n)).2, hK] with ω h1 h2
        exact (abs_add_le _ _).trans (by linarith))
      ((Lp.aestronglyMeasurable g).add hX0.1)
      (by filter_upwards [hns] with ω ht; exact ht.add tendsto_const_nhds)
      (fun n => (hu (ns n)).1.2)
    refine ⟨⟨memLp_top_of_bound (Lp.aestronglyMeasurable g) R
      (by filter_upwards [hgR] with ω h; rwa [Real.norm_eq_abs]), hF.2⟩, hgR⟩
  have hbdd : ∀ g ∈ C, ∃ R : ℝ, ∀ᵐ ω ∂P, |g ω| ≤ R := fun g hg => bound_of_memLp_top hg.1
  have hdisj : ∀ g ∈ C, ¬ ∀ᵐ ω ∂P, |g ω| ≤ ε / 2 := by
    intro g hg hgb
    have hmono := hρ₀.monotone (fun ω => g ω + X0 ω) (fun ω => X0 ω + ε / 2) (hg.1.add hX0)
      (hX0.add (memLp_const _))
      (by filter_upwards [hgb] with ω h; have := (abs_le.1 h).2; linarith)
    rw [cash' X0 _ hX0, hρX0] at hmono
    linarith [hg.2]
  obtain ⟨z, hzi, hz⟩ := ks_separation P C hconv hcl hbdd (ε / 2) (half_pos hε) hdisj
  set z' := hzi.1.mk z with hz'def
  have hz'm : Measurable z' := hzi.1.stronglyMeasurable_mk.measurable
  have hzz' : z =ᵐ[P] z' := hzi.1.ae_eq_mk
  have hz'i : Integrable z' P := hzi.congr hzz'
  have KEY : ∀ Y : Ω → ℝ, MemLp Y ⊤ P → ρ₀ Y ≤ 0 → 1 ≤ ∫ ω, z' ω * (Y ω - X0 ω) ∂P := by
    intro Y hY hYρ
    have hYX : MemLp (fun ω => Y ω - X0 ω) ⊤ P := hY.sub hX0
    have h2 : MemLp (fun ω => Y ω - X0 ω) 2 P := hYX.mono_exponent le_top
    set g := MemLp.toLp _ h2 with hg
    have hgc : (g : Ω → ℝ) =ᵐ[P] fun ω => Y ω - X0 ω := h2.coeFn_toLp
    have hgC : g ∈ C := by
      refine ⟨hYX.ae_eq hgc.symm, ?_⟩
      have : ρ₀ (fun ω => g ω + X0 ω) = ρ₀ Y := hρ₀.ae_congr _ _ ((hYX.ae_eq hgc.symm).add hX0) hY
        (by filter_upwards [hgc] with ω h; rw [h]; ring)
      rw [this]; exact hYρ
    calc (1:ℝ) ≤ ∫ ω, z ω * g ω ∂P := hz g hgC
      _ = ∫ ω, z' ω * (Y ω - X0 ω) ∂P :=
        integral_congr_ae (by filter_upwards [hgc, hzz'] with ω h1 h2; rw [h1, h2])
  -- nonnegativity
  have hnn : ∀ᵐ ω ∂P, 0 ≤ z' ω := by
    set B := {ω | z' ω < 0} with hB
    have hBm : MeasurableSet B := measurableSet_lt hz'm measurable_const
    by_contra hcon
    have hPB : 0 < P B := by
      rw [pos_iff_ne_zero]; intro h0; apply hcon
      rw [ae_iff]; simpa [B, not_le] using h0
    have hI : 0 < ∫ ω in B, -z' ω ∂P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Function.support (fun ω => -z' ω) ∩ B = B := by
          ext ω; simp only [Set.mem_inter_iff, Function.mem_support, B, Set.mem_ofPred_eq]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨by linarith, h⟩
        rw [this]; exact hPB
      · exact (ae_restrict_mem hBm).mono fun ω h => by
          simp only [B, Set.mem_ofPred_eq] at h; simp only [Pi.zero_apply]; linarith
      · exact hz'i.neg.integrableOn
    set c0 := ρ₀ 0
    set K0 := ∫ ω, z' ω * (c0 - X0 ω) ∂P
    have htest : ∀ t : ℝ, 0 ≤ t → 1 ≤ t * (∫ ω in B, z' ω ∂P) + K0 := by
      intro t ht
      have hYm : MemLp (fun ω => B.indicator (fun _ => t) ω + c0) ⊤ P :=
        ((memLp_const t).indicator hBm).add (memLp_const c0)
      have hYρ : ρ₀ (fun ω => B.indicator (fun _ => t) ω + c0) ≤ 0 := by
        have := hρ₀.monotone (fun _ => c0) _ (memLp_const c0) hYm
          (Eventually.of_forall fun ω => by
            have : 0 ≤ B.indicator (fun _ => t) ω := Set.indicator_nonneg (fun _ _ => ht) ω
            linarith)
        rw [hconst] at this; simpa [c0] using this
      have h1 := KEY _ hYm hYρ
      have e : (fun ω => z' ω * (B.indicator (fun _ => t) ω + c0 - X0 ω)) =
          fun ω => B.indicator (fun ω => t * z' ω) ω + z' ω * (c0 - X0 ω) := by
        funext ω
        by_cases hω : ω ∈ B <;> simp [Set.indicator, hω] <;> ring
      have i1 : Integrable (fun ω => B.indicator (fun ω => t * z' ω) ω) P :=
        (hz'i.const_mul t).indicator hBm
      have i2 : Integrable (fun ω => z' ω * (c0 - X0 ω)) P :=
        int_mul hz'i ((memLp_const c0).sub hX0)
      rw [e, integral_add i1 i2, integral_indicator hBm, integral_const_mul] at h1
      exact h1
    have hneg : ∫ ω in B, z' ω ∂P < 0 := by
      have := integral_neg (μ := P.restrict B) z'
      linarith
    have := htest ((|K0| + 1) / (-(∫ ω in B, z' ω ∂P))) (by
      apply div_nonneg (by positivity); linarith)
    rw [div_mul_eq_mul_div, mul_div_assoc, div_neg_self hneg.ne] at this
    linarith [le_abs_self K0, neg_abs_le K0]
  -- normalization
  have hmpos : 0 < ∫ ω, z' ω ∂P := by
    rcases (integral_nonneg_of_ae hnn).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz0 : z' =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hz'i).1 h.symm
      have := KEY (fun _ => ρ₀ 0) (memLp_const _) (by rw [hconst]; simp)
      rw [integral_congr_ae (g := fun _ => (0:ℝ)) (by filter_upwards [hz0] with ω h; simp [h])]
        at this
      simp at this; linarith
  set m := ∫ ω, z' ω ∂P with hm
  let dens : Ω → NNReal := fun ω => (z' ω / m).toNNReal
  have hdm : Measurable dens := (hz'm.div_const m).real_toNNReal
  set Q := P.withDensity (fun ω => (dens ω : ENNReal)) with hQ
  have hQint : ∀ f : Ω → ℝ, ∫ ω, f ω ∂Q = (∫ ω, z' ω * f ω ∂P) / m := by
    intro f
    rw [hQ, integral_withDensity_eq_integral_smul hdm, ← integral_div]
    apply integral_congr_ae
    filter_upwards [hnn] with ω h
    simp only [dens, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (div_nonneg h hmpos.le)]
    ring
  have hQprob : IsProbabilityMeasure Q := by
    constructor
    rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have : ∫⁻ ω, (dens ω : ENNReal) ∂P = ENNReal.ofReal (∫ ω, z' ω / m ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hz'i.div_const m)
        (by filter_upwards [hnn] with ω h; exact div_nonneg h hmpos.le)]
      rfl
    rw [this, integral_div, div_self hmpos.ne', ENNReal.ofReal_one]
  have hQac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hpen : minPenalty₀ P ρ₀ Q ≤ ((-(∫ ω, X0 ω ∂Q) - 1 / m : ℝ) : EReal) := by
    unfold minPenalty₀
    refine iSup_le fun Y => ?_
    rw [EReal.coe_le_coe_iff]
    obtain ⟨Y, hY⟩ := Y
    have h1 := KEY (fun ω => Y ω + ρ₀ Y) (hY.add (memLp_const _)) (by rw [cash' Y _ hY]; simp)
    rw [hQint, hQint]
    have e : ∫ ω, z' ω * (Y ω + ρ₀ Y - X0 ω) ∂P =
        (∫ ω, z' ω * Y ω ∂P) + ρ₀ Y * m - ∫ ω, z' ω * X0 ω ∂P := by
      have : (fun ω => z' ω * (Y ω + ρ₀ Y - X0 ω)) =
          fun ω => (z' ω * Y ω + ρ₀ Y * z' ω) - z' ω * X0 ω := by funext ω; ring
      have i1 : Integrable (fun ω => z' ω * Y ω) P := int_mul hz'i hY
      have i2 : Integrable (fun ω => ρ₀ Y * z' ω) P := hz'i.const_mul _
      have i3 : Integrable (fun ω => z' ω * Y ω + ρ₀ Y * z' ω) P := i1.add i2
      have i4 : Integrable (fun ω => z' ω * X0 ω) P := int_mul hz'i hX0
      rw [this, integral_sub i3 i4, integral_add i1 i2, integral_const_mul]
    rw [e] at h1
    set A := ∫ ω, z' ω * Y ω ∂P
    set Bv := ∫ ω, z' ω * X0 ω ∂P
    have := (div_le_iff₀ hmpos).2 (show 1 ≤ ((A / m) + ρ₀ Y - (Bv / m)) * m by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hmpos.ne', div_mul_cancel₀ _ hmpos.ne']; linarith)
    simp only [Subtype.coe_mk]
    linarith
  refine ⟨Q, hQprob, hQac, ?_⟩
  have hX0Q : ∫ ω, X0 ω ∂Q = ∫ ω, X ω ∂Q + (ρ₀ X - ε) := by
    rw [hQint, hQint]
    have : ∫ ω, z' ω * X0 ω ∂P = ∫ ω, z' ω * X ω ∂P + (ρ₀ X - ε) * m := by
      have e : (fun ω => z' ω * X0 ω) = fun ω => z' ω * X ω + (ρ₀ X - ε) * z' ω := by
        funext ω; simp only [hX0def]; ring
      have i1 : Integrable (fun ω => z' ω * X ω) P := int_mul hz'i hX
      have i2 : Integrable (fun ω => (ρ₀ X - ε) * z' ω) P := hz'i.const_mul _
      rw [e, integral_add i1 i2, integral_const_mul]
    rw [this, add_div, mul_div_assoc, div_self hmpos.ne', mul_one]
  calc ((ρ₀ X - ε : ℝ) : EReal) ≤ ((-(∫ ω, X ω ∂Q) - (-(∫ ω, X0 ω ∂Q) - 1 / m) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, hX0Q]; have : 0 < 1 / m := by positivity
        linarith
    _ = ((-(∫ ω, X ω ∂Q) : ℝ) : EReal) - ((-(∫ ω, X0 ω ∂Q) - 1 / m : ℝ) : EReal) := by
        rw [EReal.coe_sub]
    _ ≤ _ := EReal.sub_le_sub le_rfl hpen

end CondConvexRisk.Representation.FS.AuxFSRED

open CondConvexRisk.Representation CondConvexRisk.Representation.FS.AuxFSRED

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ₀ : (Ω → ℝ) → ℝ) (hρ₀ : IsConvexRiskMeasure P ρ₀)
    (hcont : IsContinuousFromAbove₀ P ρ₀) (X : Ω → ℝ) (hX : MemLp X ⊤ P) :
    (ρ₀ X : EReal) =
      ⨆ Q : {Q : Measure Ω // IsProbabilityMeasure Q ∧ Q ≪ P},
        ((-(∫ ω, X ω ∂Q.1) : ℝ) : EReal) - minPenalty₀ P ρ₀ Q.1 := by
  apply le_antisymm
  · have hε : ∀ ε > 0, ((ρ₀ X - ε : ℝ) : EReal) ≤
        ⨆ Q : {Q : Measure Ω // IsProbabilityMeasure Q ∧ Q ≪ P},
          ((-(∫ ω, X ω ∂Q.1) : ℝ) : EReal) - minPenalty₀ P ρ₀ Q.1 := by
      intro ε hε
      obtain ⟨Q, h1, h2, h3⟩ := hard ρ₀ hρ₀ hcont X hX ε hε
      exact h3.trans (le_iSup (fun Q : {Q : Measure Ω // IsProbabilityMeasure Q ∧ Q ≪ P} =>
        ((-(∫ ω, X ω ∂Q.1) : ℝ) : EReal) - minPenalty₀ P ρ₀ Q.1) ⟨Q, h1, h2⟩)
    generalize (⨆ Q : {Q : Measure Ω // IsProbabilityMeasure Q ∧ Q ≪ P},
          ((-(∫ ω, X ω ∂Q.1) : ℝ) : EReal) - minPenalty₀ P ρ₀ Q.1) = S at hε ⊢
    induction S using EReal.rec with
    | bot => exact absurd (hε 1 one_pos) (by rw [le_bot_iff]; exact EReal.coe_ne_bot _)
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra h
      push Not at h
      have := hε ((ρ₀ X - s) / 2) (by linarith)
      rw [EReal.coe_le_coe_iff] at this
      linarith
    | top => exact le_top
  · exact iSup_le fun Q => term_le ρ₀ X hX Q.1
