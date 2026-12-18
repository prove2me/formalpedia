-- Prove2me | solution 1 for MoriSovereignty.proposition_5_subjective_mutual_independence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:31:06.641605+00:00
-- url     : https://prove2.me/submissions/735d54bc-6824-4a84-b268-1c233e794a9d

import Mathlib
import Definitions.hex_34.hex_f1.Def_MoriSovereignty_Sovereignty
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage
import Theorems.hex_07.hex_43.Thm_MoriSovereignty_sierpinski_nonatomic_intermediate_value
import Definitions.hex_d9.hex_29.Def_MoriSovereignty_Outcomes

namespace MoriSovereignty
namespace Savage

open MeasureTheory

theorem measurable_projOthers {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (i : ι) :
    Measurable (projOthers (X := X) i) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply j.1

theorem integral_piecewise_const {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] {F : Set S} [DecidablePred (· ∈ F)] (hF : MeasurableSet F) (c d : ℝ) :
    ∫ s, F.piecewise (fun _ => c) (fun _ => d) s ∂μ = μ.real F * c + μ.real Fᶜ * d := by
  rw [integral_piecewise hF (integrableOn_const) (integrableOn_const), setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul]

theorem agreed_univ {S : Type*} [MeasurableSpace S] {ι : Type*} (π : ι → Measure S)
    (hπ : ∀ i, IsProbabilityMeasure (π i)) : AgreedEvent π Set.univ :=
  ⟨MeasurableSet.univ, fun i j => by rw [measure_univ, measure_univ]⟩

theorem agreed_empty {S : Type*} [MeasurableSpace S] {ι : Type*} (π : ι → Measure S) :
    AgreedEvent π ∅ :=
  ⟨MeasurableSet.empty, fun i j => by simp⟩

theorem agreed_compl {S : Type*} [MeasurableSpace S] {ι : Type*} (π : ι → Measure S)
    (hπ : ∀ i, IsProbabilityMeasure (π i)) {F : Set S} (hF : AgreedEvent π F) :
    AgreedEvent π Fᶜ :=
  ⟨hF.1.compl, fun i j => by rw [prob_compl_eq_one_sub hF.1, prob_compl_eq_one_sub hF.1, hF.2 i j]⟩

theorem isLotteryAct_const {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (π : ι → Measure S) (hπ : ∀ i, IsProbabilityMeasure (π i))
    (a : ∀ j, X j) : IsLotteryAct π (fun _ : S => a) := by
  refine ⟨measurable_const, fun A _ => ?_⟩
  classical
  by_cases ha : a ∈ A
  · simp only [Set.preimage_const, ha, if_true]; exact agreed_univ π hπ
  · simp only [Set.preimage_const, ha, if_false]; exact agreed_empty π

theorem isLotteryAct_piecewise {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (π : ι → Measure S) (hπ : ∀ i, IsProbabilityMeasure (π i))
    {F : Set S} [DecidablePred (· ∈ F)] (hF : AgreedEvent π F) (a b : ∀ j, X j) :
    IsLotteryAct π (F.piecewise (fun _ => a) (fun _ => b)) := by
  refine ⟨Measurable.piecewise hF.1 measurable_const measurable_const, fun A _ => ?_⟩
  classical
  rw [Set.piecewise_preimage]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    simp only [Set.preimage_const, ha, hb, if_true, if_false, Set.ite_univ, Set.ite_empty,
      Set.ite_same]
  · exact agreed_univ π hπ
  · simpa [Set.ite] using hF
  · simpa [Set.ite, Set.compl_eq_univ_diff] using agreed_compl π hπ hF
  · exact agreed_empty π

theorem seu_const_iff {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {r : ActPref S X} {u : (∀ j, X j) → ℝ} {π : Measure S}
    (h : IsSEU r u π) (a b : ∀ j, X j) :
    r (fun _ => a) (fun _ => b) ↔ u b ≤ u a := by
  haveI := h.1
  rw [h.2.2.2.2.2 _ _ measurable_const measurable_const]
  simp

theorem seu_piecewise_iff {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {r : ActPref S X} {u : (∀ j, X j) → ℝ} {π : Measure S}
    (h : IsSEU r u π) {F G : Set S} [DecidablePred (· ∈ F)] [DecidablePred (· ∈ G)]
    (hF : MeasurableSet F) (hG : MeasurableSet G) (a b c d : ∀ j, X j) :
    r (F.piecewise (fun _ => a) (fun _ => b)) (G.piecewise (fun _ => c) (fun _ => d)) ↔
      π.real G * u c + π.real Gᶜ * u d ≤ π.real F * u a + π.real Fᶜ * u b := by
  haveI := h.1
  rw [h.2.2.2.2.2 _ _ (Measurable.piecewise hF measurable_const measurable_const)
    (Measurable.piecewise hG measurable_const measurable_const)]
  have e : ∀ (H : Set S) [DecidablePred (· ∈ H)], MeasurableSet H → ∀ p q : ∀ j, X j,
      ∫ s, u (H.piecewise (fun _ => p) (fun _ => q) s) ∂π = π.real H * u p + π.real Hᶜ * u q := by
    intro H _ hH p q
    rw [← integral_piecewise_const π hH (u p) (u q)]
    congr 1
    funext s
    by_cases hs : s ∈ H <;> simp [Set.piecewise, hs]
  rw [e F hF, e G hG]

theorem map_map_projOthers {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : Measure S) (i : ι) {f : S → ∀ j, X j} (hf : Measurable f) :
    (μ.map f).map (projOthers i) = μ.map (fun s => projOthers i (f s)) :=
  Measure.map_map (measurable_projOthers i) hf

end Savage
end MoriSovereignty

open MoriSovereignty MoriSovereignty.Savage MeasureTheory

namespace MoriSovereignty.P5

variable {ι : Type*} {X : ι → Type*}

theorem joinAt_self [DecidableEq ι] (i : ι) (xi : X i) (xo : Others X i) :
    joinAt i xi xo i = xi := by
  simp [joinAt]

theorem projOthers_joinAt [DecidableEq ι] (i : ι) (xi : X i) (xo : Others X i) :
    projOthers i (joinAt i xi xo) = xo := by
  funext j
  simp [projOthers, joinAt, j.2]

theorem joinAt_proj [DecidableEq ι] (i : ι) (x : ∀ j, X j) :
    joinAt i (x i) (projOthers i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [joinAt]
  · simp [joinAt, projOthers, h]

theorem measurable_joinAt_left [DecidableEq ι] [∀ i, MeasurableSpace (X i)] (i : ι)
    (xo : Others X i) : Measurable (fun xi : X i => joinAt i xi xo) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j = i
  · subst h; simp only [joinAt, dif_pos]; exact measurable_id'
  · simp only [joinAt, h, dif_neg, not_false_eq_true]
    exact measurable_const

theorem measurable_joinAt_right [DecidableEq ι] [∀ i, MeasurableSpace (X i)] (i : ι)
    (xi : X i) : Measurable (fun xo : Others X i => joinAt i xi xo) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j = i
  · subst h; simpa [joinAt] using measurable_const
  · simp only [joinAt, h, dif_neg, not_false_eq_true]
    exact measurable_pi_apply _

/-- the distribution of a two-valued act on an event of probability one half is symmetric -/
theorem map_piecewise_swap {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y] (π : Measure S)
    {E : Set S} [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (hEE : π E = π Eᶜ) (p q : Y) :
    π.map (E.piecewise (fun _ => p) (fun _ => q)) =
      π.map (E.piecewise (fun _ => q) (fun _ => p)) := by
  ext A hA
  rw [Measure.map_apply (Measurable.piecewise hE measurable_const measurable_const) hA,
    Measure.map_apply (Measurable.piecewise hE measurable_const measurable_const) hA,
    Set.piecewise_preimage, Set.piecewise_preimage]
  by_cases hp : p ∈ A <;> by_cases hq : q ∈ A <;>
    simp [Set.preimage_const, hp, hq, Set.ite, Set.compl_eq_univ_sdiff, hEE]

theorem bounded_integrable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {v : Y → ℝ} (hv : Measurable v) {M : ℝ} (hM : ∀ y, |v y| ≤ M) : Integrable v ν :=
  Integrable.mono' (integrable_const M) hv.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hM y)

end MoriSovereignty.P5

open MoriSovereignty.P5

theorem solution {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (ri : ActPref S X) (ui : (∀ j, X j) → ℝ) (πi : Measure S) (h : IsSEU ri ui πi) (i : ι) :
    (MutualIndepActs ri πi i ↔
        ∃ (uii : X i → ℝ) (uio : Others X i → ℝ), IsSubutilityDecomp ui i uii uio) ∧
      ∀ (uii : X i → ℝ) (uio : Others X i → ℝ), IsSubutilityDecomp ui i uii uio →
        ∀ (uii' : X i → ℝ) (uio' : Others X i → ℝ),
          (IsSubutilityDecomp ui i uii' uio' ↔
            ∃ c : ℝ, (∀ xi, uii' xi = uii xi + c) ∧ (∀ xo, uio' xo = uio xo - c)) := by
  classical
  haveI := h.1
  obtain ⟨xs⟩ : Nonempty (X i) := inferInstance
  obtain ⟨os⟩ : Nonempty (Others X i) := inferInstance
  obtain ⟨M, hM⟩ := h.2.2.2.1
  have hum : Measurable ui := h.2.2.1
  refine ⟨⟨fun hMI => ?_, fun ⟨uii, uio, hd⟩ => ?_⟩, ?_⟩
  · -- sufficiency of mutual independence: the paper's acts on an event of probability 1/2
    obtain ⟨E, -, hEm, hE⟩ := sierpinski_nonatomic_intermediate_value πi h.2.1 Set.univ
      MeasurableSet.univ (1 / 2) (by norm_num) (by simp; norm_num)
    have hEc : πi.real Eᶜ = 1 / 2 := by
      rw [measureReal_compl hEm, hE]; simp; norm_num
    have hEE : πi E = πi Eᶜ := by
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
      change πi.real E = πi.real Eᶜ
      rw [hE, hEc]
    have key : ∀ (xi : X i) (xo : Others X i),
        ui (joinAt i xi xo) + ui (joinAt i xs os) = ui (joinAt i xs xo) + ui (joinAt i xi os) := by
      intro xi xo
      let a := joinAt i xi xo
      let b := joinAt i xs os
      let c := joinAt i xs xo
      let d := joinAt i xi os
      let f : S → ∀ j, X j := E.piecewise (fun _ => a) (fun _ => b)
      let g : S → ∀ j, X j := E.piecewise (fun _ => c) (fun _ => d)
      have hf : Measurable f := Measurable.piecewise hEm measurable_const measurable_const
      have hg : Measurable g := Measurable.piecewise hEm measurable_const measurable_const
      have h1 : (πi.map f).map (fun x => x i) = (πi.map g).map (fun x => x i) := by
        rw [Measure.map_map (measurable_pi_apply i) hf, Measure.map_map (measurable_pi_apply i) hg]
        have ef : (fun x : ∀ j, X j => x i) ∘ f = E.piecewise (fun _ => xi) (fun _ => xs) := by
          funext s; by_cases hs : s ∈ E <;> simp [f, a, b, hs, joinAt_self]
        have eg : (fun x : ∀ j, X j => x i) ∘ g = E.piecewise (fun _ => xs) (fun _ => xi) := by
          funext s; by_cases hs : s ∈ E <;> simp [g, c, d, hs, joinAt_self]
        rw [ef, eg]
        exact map_piecewise_swap πi hEm hEE xi xs
      have h2 : (πi.map f).map (projOthers i) = (πi.map g).map (projOthers i) := by
        rw [map_map_projOthers πi i hf, map_map_projOthers πi i hg]
        congr 1
        funext s
        by_cases hs : s ∈ E <;> simp [f, g, a, b, c, d, hs, projOthers_joinAt]
      obtain ⟨hfg, hgf⟩ := hMI f g hf hg h1 h2
      rw [seu_piecewise_iff h hEm hEm] at hfg hgf
      rw [hE, hEc] at hfg hgf
      linarith
    refine ⟨fun xi => ui (joinAt i xi os) - ui (joinAt i xs os), fun xo => ui (joinAt i xs xo),
      fun x => ?_⟩
    have := key (x i) (projOthers i x)
    rw [joinAt_proj] at this
    simp only
    linarith
  · -- necessity: the integral splits into the two marginals
    have huii : uii = fun xi => ui (joinAt i xi os) - uio os := by
      funext xi; have := hd (joinAt i xi os); rw [joinAt_self, projOthers_joinAt] at this; linarith
    have huio : uio = fun xo => ui (joinAt i xs xo) - uii xs := by
      funext xo; have := hd (joinAt i xs xo); rw [joinAt_self, projOthers_joinAt] at this; linarith
    have hmii : Measurable uii := by
      rw [huii]; exact (hum.comp (measurable_joinAt_left i os)).sub measurable_const
    have hmio : Measurable uio := by
      rw [huio]; exact (hum.comp (measurable_joinAt_right i xs)).sub measurable_const
    have hbii : ∀ xi, |uii xi| ≤ M + |uio os| := by
      intro xi; rw [huii]; simp only
      exact (abs_sub _ _).trans (by linarith [hM (joinAt i xi os)])
    have hbio : ∀ xo, |uio xo| ≤ M + |uii xs| := by
      intro xo; rw [huio]; simp only
      exact (abs_sub _ _).trans (by linarith [hM (joinAt i xs xo)])
    have split : ∀ f : S → ∀ j, X j, Measurable f →
        ∫ s, ui (f s) ∂πi = ∫ y, uii y ∂((πi.map f).map (fun x => x i)) +
          ∫ y, uio y ∂((πi.map f).map (projOthers i)) := by
      intro f hf
      haveI : IsProbabilityMeasure (πi.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
      haveI : IsProbabilityMeasure ((πi.map f).map (fun x => x i)) :=
        Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
      haveI : IsProbabilityMeasure ((πi.map f).map (projOthers i)) :=
        Measure.isProbabilityMeasure_map (measurable_projOthers i).aemeasurable
      rw [← integral_map hf.aemeasurable hum.aestronglyMeasurable,
        integral_map (measurable_pi_apply i).aemeasurable hmii.aestronglyMeasurable,
        integral_map (measurable_projOthers i).aemeasurable hmio.aestronglyMeasurable,
        ← integral_add]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun x => hd x)
      · exact bounded_integrable _ (hmii.comp (measurable_pi_apply i)) (fun x => hbii (x i))
      · exact bounded_integrable _ (hmio.comp (measurable_projOthers i))
          (fun x => hbio (projOthers i x))
    intro f g hf hg h1 h2
    rw [h.2.2.2.2.2 f g hf hg, h.2.2.2.2.2 g f hg hf, split f hf, split g hg, h1, h2]
    exact ⟨le_rfl, le_rfl⟩
  · -- uniqueness up to simultaneous shifts
    intro uii uio hd uii' uio'
    constructor
    · intro hd'
      refine ⟨uii' xs - uii xs, fun xi => ?_, fun xo => ?_⟩
      · have e1 := hd (joinAt i xi os); have e2 := hd' (joinAt i xi os)
        have e3 := hd (joinAt i xs os); have e4 := hd' (joinAt i xs os)
        simp only [joinAt_self, projOthers_joinAt] at e1 e2 e3 e4
        linarith
      · have e1 := hd (joinAt i xs xo); have e2 := hd' (joinAt i xs xo)
        simp only [joinAt_self, projOthers_joinAt] at e1 e2
        linarith
    · rintro ⟨c, hc1, hc2⟩ x
      rw [hd x, hc1, hc2]; ring
