-- Prove2me | solution 1 for DynPrincipalAgent.HJB.proposition_4_2_concat_AA
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:06:40.688483+00:00
-- url     : https://prove2.me/submissions/564bb461-8d8d-4925-8757-876f0d5aef9a

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42i

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Conditional bounds survive an independent enlargement.** Let `𝒢` be independent of `ℋ`, let
`ℱ' ≤ ℋ`, and let `Y ≥ 0` be `ℋ`-measurable with `E[Y; A'] ≤ c P(A')` for every `A' ∈ ℱ'`. Then
`E[Y; A] ≤ c P(A)` for every `A ∈ 𝒢 ∨ ℱ'`. -/
theorem indep_bmo {G F' H : MeasurableSpace Ω} (hG : G ≤ mΩ) (hFH : F' ≤ H) (hH : H ≤ mΩ)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hind : Indep G H P) {Y : Ω → ℝ≥0∞}
    (hY : Measurable[H] Y) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbmo : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) :
    ∀ A, MeasurableSet[G ⊔ F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A := by
  have hF : F' ≤ mΩ := hFH.trans hH
  have hYfin : ∫⁻ ω, Y ω ∂P ≠ ∞ := by
    have := hbmo univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, mul_one] at this
    exact ne_top_of_le_ne_top hc this
  haveI : IsFiniteMeasure (P.withDensity Y) := isFiniteMeasure_withDensity hYfin
  -- the density of `Y P` on `ℱ'`
  set ρ := P.trim hF with hρ
  set ν := (P.withDensity Y).trim hF with hν
  have hνρ : ν ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [hρ, trim_measurableSet_eq hF hs] at hs0
    rw [hν, trim_measurableSet_eq hF hs]
    exact withDensity_absolutelyContinuous P Y hs0
  set Y' := ν.rnDeriv ρ with hY'
  have hY'm : Measurable[F'] Y' := Measure.measurable_rnDeriv ν ρ
  have hY'set : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y' ω ∂P = ∫⁻ ω in A, Y ω ∂P := by
    intro A hA
    rw [← setLIntegral_trim hF hY'm hA, Measure.setLIntegral_rnDeriv hνρ, hν,
      trim_measurableSet_eq hF hA, withDensity_apply _ (hF _ hA)]
  -- `Y' ≤ c` almost surely
  have hY'c : ∀ᵐ ω ∂P, Y' ω ≤ c := by
    have : ∀ᵐ ω ∂ρ, Y' ω ≤ (fun _ => c) ω := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hY'm fun s hs _ => ?_
      rw [setLIntegral_trim hF hY'm hs, hY'set s hs, setLIntegral_const, hρ,
        trim_measurableSet_eq hF hs]
      exact hbmo s hs
    exact ae_of_ae_trim hF this
  -- rectangles `g ∩ a`
  have hrect : ∀ g a, MeasurableSet[G] g → MeasurableSet[F'] a →
      ∫⁻ ω in g ∩ a, Y ω ∂P = ∫⁻ ω in g ∩ a, Y' ω ∂P := by
    intro g a hg ha
    have key : ∀ W : Ω → ℝ≥0∞, Measurable[H] W →
        ∫⁻ ω in g ∩ a, W ω ∂P = P g * ∫⁻ ω in a, W ω ∂P := by
      intro W hW
      rw [← lintegral_indicator ((hG _ hg).inter (hF _ ha)), ← lintegral_indicator (hF _ ha)]
      have : (g ∩ a).indicator W = fun ω => g.indicator (fun _ => (1 : ℝ≥0∞)) ω * a.indicator W ω := by
        funext ω
        by_cases h1 : ω ∈ g <;> by_cases h2 : ω ∈ a <;> simp [h1, h2, indicator]
      have hgm : Measurable[G] (g.indicator (fun _ => (1 : ℝ≥0∞))) :=
        Measurable.indicator measurable_const hg
      have ham : Measurable[H] (a.indicator W) := hW.indicator (hFH _ ha)
      rw [this, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hG hH hind
        hgm ham, lintegral_indicator_const (hG _ hg), one_mul]
    rw [key Y hY, key Y' (hY'm.mono hFH le_rfl), hY'set a ha]
  -- extension to `𝒢 ∨ ℱ'`
  have hGF : G ⊔ F' ≤ mΩ := sup_le hG hF
  set C : Set (Set Ω) := {s | ∃ g a, MeasurableSet[G] g ∧ MeasurableSet[F'] a ∧ s = g ∩ a} with hC
  have hgen : G ⊔ F' = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le (fun g hg => ?_) (fun a ha => ?_)) ?_
    · exact MeasurableSpace.measurableSet_generateFrom ⟨g, univ, hg, MeasurableSet.univ,
        (inter_univ g).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, a, MeasurableSet.univ, ha,
        (univ_inter a).symm⟩
    · refine MeasurableSpace.generateFrom_le fun s hs => ?_
      obtain ⟨g, a, hg, ha, rfl⟩ := hs
      exact MeasurableSet.inter ((le_sup_left : G ≤ G ⊔ F') _ hg) ((le_sup_right : F' ≤ G ⊔ F') _ ha)
  have hpi : IsPiSystem C := by
    rintro s ⟨g1, a1, hg1, ha1, rfl⟩ t ⟨g2, a2, hg2, ha2, rfl⟩ _
    refine ⟨g1 ∩ g2, a1 ∩ a2, hg1.inter hg2, ha1.inter ha2, ?_⟩
    ext ω; simp only [mem_inter_iff]; tauto
  have hY'fin : ∫⁻ ω, Y' ω ∂P ≠ ∞ := by
    have := hY'set univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [this]; exact hYfin
  haveI : IsFiniteMeasure (P.withDensity Y') := isFiniteMeasure_withDensity hY'fin
  have hext : (P.withDensity Y).trim hGF = (P.withDensity Y').trim hGF := by
    refine ext_of_generate_finite C hgen hpi (fun s hs => ?_) ?_
    · obtain ⟨g, a, hg, ha, rfl⟩ := hs
      have hm : MeasurableSet[G ⊔ F'] (g ∩ a) :=
        MeasurableSet.inter ((le_sup_left : G ≤ G ⊔ F') _ hg) ((le_sup_right : F' ≤ G ⊔ F') _ ha)
      rw [trim_measurableSet_eq hGF hm, trim_measurableSet_eq hGF hm,
        withDensity_apply _ (hGF _ hm), withDensity_apply _ (hGF _ hm), hrect g a hg ha]
    · rw [trim_measurableSet_eq hGF MeasurableSet.univ, trim_measurableSet_eq hGF MeasurableSet.univ,
        withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
        ← inter_univ univ, hrect univ univ MeasurableSet.univ MeasurableSet.univ]
  intro A hA
  have h1 : ∫⁻ ω in A, Y ω ∂P = ∫⁻ ω in A, Y' ω ∂P := by
    rw [← withDensity_apply _ (hGF _ hA), ← withDensity_apply _ (hGF _ hA),
      ← trim_measurableSet_eq hGF hA, ← trim_measurableSet_eq hGF hA, hext]
  rw [h1]
  calc ∫⁻ ω in A, Y' ω ∂P ≤ ∫⁻ _ in A, c ∂P := lintegral_mono_ae (ae_restrict_of_ae hY'c)
    _ = c * P A := setLIntegral_const _ _

end Q42i
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Q23

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `B^t_k` is `𝓕^t_i`-measurable for `k ≤ i`. -/
lemma shiftB_meas (S : Setting Ω) (t : ℝ≥0) {k i : ℝ≥0} (hki : k ≤ i) :
    Measurable[S.filt t i] (S.shiftB t k) := by
  have h := (Filtration.stronglyAdapted_natural
    (u := S.shiftB t) (fun _ => ((S.meas _).sub (S.meas _)).stronglyMeasurable) k)
  exact (h.mono ((S.filt t).mono hki)).measurable

/-- **Nested shifted filtrations.** For `t ≤ t'`, `𝓕^{t'}_s ⊆ 𝓕^t_s` for every `s`. -/
theorem filt_anti (S : Setting Ω) {t t' : ℝ≥0} (htt' : t ≤ t') (s : ℝ≥0) :
    S.filt t' s ≤ S.filt t s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t' j) _) ≤ S.filt t s
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t' ≤ s
  · have heq : S.shiftB t' j = fun ω => S.shiftB t (max j t') ω - S.shiftB t t' ω := by
      funext ω
      simp only [Setting.shiftB, max_eq_left (le_max_of_le_right htt' : t ≤ max j t'),
        max_eq_left htt']
      ring
    rw [heq]
    exact (shiftB_meas S t (max_le hj hts)).sub (shiftB_meas S t hts)
  · have heq : S.shiftB t' j = fun _ => 0 := by
      funext ω
      simp only [Setting.shiftB]
      rw [max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))]
      ring
    rw [heq]; exact measurable_const

/-- **Itô integrals and larger filtrations.** If `J` is the Itô integral of `H` for a filtration `𝓕`,
it is also the Itô integral of `H` for every larger filtration `𝓖 ≥ 𝓕`. -/
theorem ito_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h𝓕𝓖 : ∀ s, 𝓕 s ≤ 𝓖 s) {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) :
    IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hprog, hsq⟩, hadapt, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨⟨fun i => (hprog i).mono ?_, hsq⟩, fun i => (hadapt i).mono (h𝓕𝓖 i), ?_⟩
  · exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h𝓕𝓖 i))
  · let Gs : ℕ → SimpleIntegrand 𝓖 P T := fun m =>
      { r := (Hs m).r, t := (Hs m).t, mono := (Hs m).mono, start := (Hs m).start,
        finish := (Hs m).finish, ξ := (Hs m).ξ,
        meas := fun i => ((Hs m).meas i).mono (h𝓕𝓖 _), sq := (Hs m).sq }
    exact ⟨Gs, hconv, hconvJ⟩

end Q23
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42j

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `σ(B_r : r ≤ t₁)`. -/
abbrev pastσ (S : Setting Ω) (t₁ : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (q : Iic t₁) => S.B q ω) MeasurableSpace.pi

/-- `σ(B_{t₁+u} − B_{t₁} : u ≥ 0)`. -/
abbrev futσ (S : Setting Ω) (t₁ : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (u : ℝ≥0) => S.B (t₁ + u) ω - S.B t₁ ω) MeasurableSpace.pi

lemma past_le (S : Setting Ω) (t₁ : ℝ≥0) : pastσ S t₁ ≤ mΩ := by
  have h : Measurable (fun ω (q : Iic t₁) => S.B q ω) := measurable_pi_lambda _ fun q => S.meas q
  exact h.comap_le

lemma fut_le (S : Setting Ω) (t₁ : ℝ≥0) : futσ S t₁ ≤ mΩ :=
  (measurable_pi_lambda _ fun _ => (S.meas _).sub (S.meas _)).comap_le

lemma indep_past_fut (S : Setting Ω) (t₁ : ℝ≥0) : Indep (pastσ S t₁) (futσ S t₁) S.P := by
  have h := S.brownian.toIsPreBrownianReal.indepFun_shift t₁
  rw [IndepFun_iff_Indep] at h
  exact h.symm

lemma B_past (S : Setting Ω) {t₁ r : ℝ≥0} (hr : r ≤ t₁) : Measurable[pastσ S t₁] (S.B r) := by
  have h : Measurable[pastσ S t₁] (fun ω (q : Iic t₁) => S.B q ω) := comap_measurable _
  exact (measurable_pi_apply (⟨r, hr⟩ : Iic t₁)).comp h

lemma shift_fut (S : Setting Ω) (t₁ j : ℝ≥0) : Measurable[futσ S t₁] (S.shiftB t₁ j) := by
  have : S.shiftB t₁ j = (fun f : ℝ≥0 → ℝ => f (max j t₁ - t₁)) ∘
      (fun ω (u : ℝ≥0) => S.B (t₁ + u) ω - S.B t₁ ω) := by
    funext ω
    simp only [Setting.shiftB, Function.comp_apply, add_tsub_cancel_of_le (le_max_right j t₁)]
  rw [this]
  exact (measurable_pi_apply _).comp (comap_measurable _)

lemma filt_fut (S : Setting Ω) (t₁ s : ℝ≥0) : S.filt t₁ s ≤ futσ S t₁ := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t₁ j) _) ≤ _
  exact iSup₂_le fun j _ => (shift_fut S t₁ j).comap_le

lemma filt_split (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁) {s s' : ℝ≥0} (hss' : s ≤ s') :
    S.filt t s ≤ pastσ S t₁ ⊔ S.filt t₁ s' := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t j) _) ≤ _
  refine iSup₂_le fun j hj => Measurable.comap_le ?_
  by_cases hj1 : j ≤ t₁
  · have : Measurable[pastσ S t₁] (S.shiftB t j) :=
      (B_past S (max_le hj1 htt₁)).sub (B_past S htt₁)
    exact this.mono le_sup_left le_rfl
  · have hj1' : t₁ ≤ j := (not_le.1 hj1).le
    have heq : S.shiftB t j = fun ω => S.shiftB t₁ j ω + (S.B t₁ ω - S.B t ω) := by
      funext ω
      simp only [Setting.shiftB, max_eq_left hj1', max_eq_left (htt₁.trans hj1')]
      ring
    rw [heq]
    exact ((Q23.shiftB_meas S t₁ (hj.trans hss')).mono le_sup_right le_rfl).add
      (((B_past S le_rfl).sub (B_past S htt₁)).mono le_sup_left le_rfl)

lemma lint_meas {α : Type} (m : MeasurableSpace α) {g : ℝ × α → ℝ≥0∞}
    (hg : Measurable[(borel ℝ).prod m] g) (a b : ℝ) :
    Measurable[m] (fun x => ∫⁻ r in Icc a b, g (r, x)) := by
  letI : MeasurableSpace α := m
  have hg' : Measurable g := hg
  have h := (hg'.indicator (measurableSet_Icc.prod MeasurableSet.univ :
    MeasurableSet (Icc a b ×ˢ (univ : Set α)))).lintegral_prod_left' (μ := volume)
  have heq : (fun x => ∫⁻ r in Icc a b, g (r, x)) =
      fun x => ∫⁻ r, (Icc a b ×ˢ (univ : Set α)).indicator g (r, x) := by
    funext x
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    funext r
    by_cases hr : r ∈ Icc a b <;> simp [indicator, hr, mem_prod]
  rw [heq]; exact h

lemma joint_sq {α : Type} (m : MeasurableSpace α) {f : ℝ × α → ℝ}
    (hf : StronglyMeasurable[(borel ℝ).prod m] f) :
    Measurable[(borel ℝ).prod m] (fun p => ‖f p‖ₑ ^ 2) := by
  letI : MeasurableSpace α := m
  have h : StronglyMeasurable f := hf
  exact h.measurable.enorm.pow_const 2

/-- The remaining energy `∫_s^T |Z_r|² dr` of an `𝔽`-progressive `Z` is `𝓕_T`-measurable. -/
lemma energy_meas {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyProgressive 𝓕 Z)
    (s : ℝ) (T : ℝ≥0) :
    Measurable[𝓕 T] (fun ω => ∫⁻ r in Icc s (T : ℝ), ‖Z r.toNNReal ω‖ₑ ^ 2) := by
  have he : Measurable[(borel ℝ).prod (𝓕 T), Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : Measurable[(borel ℝ).prod (𝓕 T)]
      (fun p : ℝ × Ω => ‖Z (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
    joint_sq (𝓕 T) ((hZ T).comp_measurable he)
  have h := lint_meas (𝓕 T) hj s T
  have heq : (fun ω => ∫⁻ r in Icc s (T : ℝ), ‖Z r.toNNReal ω‖ₑ ^ 2) =
      fun ω => ∫⁻ r in Icc s (T : ℝ), ‖Z (min r.toNNReal T) ω‖ₑ ^ 2 := by
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc (fun r hr => ?_)
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  rw [heq]; exact h

/-- **Concatenated sensitivity is admissible** (proof of Proposition 4.2 (ii), Step 1). If
`Z ∈ 𝒜^A_{t₁}` and `t ≤ t₁ ≤ T`, then `Z^δ = 0` on `[t, t₁)`, `Z` on `[t₁, T]` is in `𝒜^A_t`. -/
theorem concat_AA {Θ : Type} (M : Model Θ) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) {Z : ℝ≥0 → Ω → ℝ} (hZ : M.IsAA S t₁ Z) :
    M.IsAA S t (fun r ω => if r < t₁ then 0 else Z r ω) := by
  have := S.isProb
  obtain ⟨hprog, K, hK⟩ := hZ
  refine ⟨fun i => ?_, K, fun s hts hsT A hA => ?_⟩
  · have hZi : StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => Z p.1 p.2) :=
      (hprog i).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Q23.filt_anti S htt₁ i)))
    have hf : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => (p.1 : ℝ≥0)) :=
      measurable_subtype_coe.comp (@measurable_fst (Iic i) Ω _ (S.filt t i))
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (S.filt t i)]
        {p : Iic i × Ω | (p.1 : ℝ≥0) < t₁} :=
      measurableSet_lt (f := fun p : Iic i × Ω => (p.1 : ℝ≥0)) (g := fun _ => t₁) hf measurable_const
    exact StronglyMeasurable.ite hset stronglyMeasurable_const hZi
  · set s' := max s t₁ with hs'
    have hs'T : s' ≤ M.T := max_le hsT ht₁T
    have heq : ∀ ω, ∫⁻ r in Icc (s : ℝ) M.T,
        ‖(fun r ω => if r < t₁ then (0 : ℝ) else Z r ω) r.toNNReal ω‖ₑ ^ 2 =
        ∫⁻ r in Icc (s' : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
      intro ω
      have hsub : Icc (s' : ℝ) M.T ⊆ Icc (s : ℝ) M.T :=
        Icc_subset_Icc_left (by exact_mod_cast le_max_left s t₁)
      rw [← inter_eq_left.2 hsub,
        ← setLIntegral_indicator (measurableSet_Icc : MeasurableSet (Icc (s' : ℝ) M.T))]
      refine setLIntegral_congr_fun (measurableSet_Icc : MeasurableSet (Icc (s : ℝ) M.T))
        (fun r hr => ?_)
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg s).trans hr.1
      by_cases h : r < t₁
      · have h' : r.toNNReal < t₁ := (Real.toNNReal_lt_iff_lt_coe hr0).2 h
        have hn : r ∉ Icc (s' : ℝ) M.T := fun hm => by
          have : (t₁ : ℝ) ≤ s' := by exact_mod_cast le_max_right s t₁
          linarith [hm.1]
        simp only [if_pos h', indicator_of_notMem hn, enorm_zero]
        norm_num
      · have h' : ¬ r.toNNReal < t₁ := fun hlt => h ((Real.toNNReal_lt_iff_lt_coe hr0).1 hlt)
        have hm : r ∈ Icc (s' : ℝ) M.T := by
          refine ⟨?_, hr.2⟩
          rw [hs', NNReal.coe_max]
          exact max_le hr.1 (not_lt.1 h)
        simp only [if_neg h', indicator_of_mem hm]
    have hYm : Measurable[futσ S t₁]
        (fun ω => ∫⁻ r in Icc (s' : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2) :=
      (energy_meas hprog (s' : ℝ) M.T).mono (filt_fut S t₁ M.T) le_rfl
    have h2 := Q42i.indep_bmo (past_le S t₁) (filt_fut S t₁ s') (fut_le S t₁)
      (indep_past_fut S t₁) hYm ENNReal.ofReal_ne_top
      (fun A' hA' => hK s' (le_max_right _ _) hs'T A' hA')
    calc _ = ∫⁻ ω in A, (∫⁻ r in Icc (s' : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2) ∂S.P :=
          lintegral_congr (fun ω => heq ω)
      _ ≤ _ := h2 A (filt_split S htt₁ (le_max_left s t₁) A hA)

end Q42j
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} (M : Model Θ) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) {Z : ℝ≥0 → Ω → ℝ} (hZ : M.IsAA S t₁ Z) :
    M.IsAA S t (fun r ω => if r < t₁ then 0 else Z r ω) :=
  DynPrincipalAgent.HJB.Q42j.concat_AA M S htt₁ ht₁T hZ
