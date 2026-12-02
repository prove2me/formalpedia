-- Prove2me | solution 1 for DynPrincipalAgent.HJB.proposition_4_4_upper_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:20:56.067403+00:00
-- url     : https://prove2.me/submissions/c085bde1-e958-4422-9621-42a19bb9e1ac

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
import Theorems.hex_83.hex_c2.Thm_Peng1990_SMP_ito_memLp
import Theorems.hex_17.hex_b8.Thm_DynPrincipalAgent_HJB_ito_exists_filt
import Theorems.hex_33.hex_ca.Thm_DynPrincipalAgent_HJB_girsanov_bmo_mean_zero
import Theorems.hex_20.hex_15.Thm_DynPrincipalAgent_HJB_lemma_3_4
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing
import Theorems.hex_fa.hex_75.Thm_DynPrincipalAgent_HJB_itoIntegral_zero_ae

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace ZeroJ

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The one-dimensional Brownian motion of a setting, as a `Fin 1`-dimensional standard one. -/
lemma stdBrownian (S : Setting Ω) :
    IsStdBrownian S.P (fun s ω (_ : Fin 1) => S.B s ω) := by
  have := S.isProb
  refine ⟨fun s => measurable_pi_lambda _ fun _ => S.meas s, fun _ => S.brownian, ?_⟩
  exact iIndepFun.of_subsingleton

lemma filt_le (S : Setting Ω) (t : ℝ≥0) (s : ℝ≥0) :
    S.filt t s ≤ brownianFiltration (stdBrownian S) s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t j) inferInstance) ≤
    (⨆ j ≤ s, MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B j ω) inferInstance)
  have hB : ∀ k ≤ s, Measurable[⨆ j ≤ s, MeasurableSpace.comap
      (fun ω (_ : Fin 1) => S.B j ω) inferInstance] (S.B k) := by
    intro k hk
    have h1 : Measurable[MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B k ω) inferInstance]
        (fun ω (_ : Fin 1) => S.B k ω) := comap_measurable _
    have h2 := (measurable_pi_apply (0 : Fin 1)).comp h1
    exact h2.mono (le_iSup₂_of_le k hk le_rfl) le_rfl
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t ≤ s
  · have : S.shiftB t j = fun ω => S.B (max j t) ω - S.B t ω := rfl
    rw [this]
    exact (hB _ (max_le hj hts)).sub (hB _ hts)
  · have hjt : max j t = t := max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))
    have : S.shiftB t j = fun _ => 0 := by
      funext ω; simp [Setting.shiftB, hjt]
    rw [this]; exact measurable_const

lemma isStronglyProgressive_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) : IsStronglyProgressive 𝓖 u := by
  intro i
  refine (hu i).mono ?_
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h i))

/-- Transfer a simple integrand to a larger filtration. -/
def liftSI {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    (H : SimpleIntegrand 𝓕 P T) : SimpleIntegrand 𝓖 P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ := H.ξ
  meas := fun i => (H.meas i).mono (h _)
  sq := H.sq

lemma isItoIntegral_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) : IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hp, hl⟩, ha, Hs, h1, h2⟩ := hJ
  exact ⟨⟨isStronglyProgressive_mono h hp, hl⟩, fun i => (ha i).mono (h i),
    fun m => liftSI h (Hs m), h1, h2⟩

theorem itoIntegral_zero_ae (S : Setting Ω) (t T : ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ) (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) J)
    (hc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Set.Icc t T)) :
    ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ T → J s ω = 0 := by
  have := S.isProb
  have hB := stdBrownian S
  have hJ' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) (fun _ _ => 0) J :=
    isItoIntegral_mono (fun s => filt_le S t s) hJ
  have hpt : ∀ u ≤ T, J u =ᵐ[S.P] fun _ => 0 :=
    ito_unique_ae (j := 0) hB hJ' ito_zero (Filter.Eventually.of_forall fun _ => rfl)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hD : ∀ᵐ ω ∂S.P, ∀ d ∈ D ∩ Set.Iic T, J d ω = 0 := by
    rw [ae_ball_iff (hDc.mono inter_subset_left)]
    intro d hd
    exact hpt d hd.2
  by_cases htT : t ≤ T
  swap
  · exact Filter.Eventually.of_forall fun ω s hts hsT => absurd (le_trans hts hsT) htT
  filter_upwards [hD, hc, hpt t htT] with ω hω hcω htω
  intro s hts hsT
  rcases eq_or_lt_of_le htT with hEq | hlt
  · have : s = t := le_antisymm (hEq ▸ hsT) hts
    rw [this]; exact htω
  · have hEqOn : EqOn (fun s => J s ω) (fun _ => (0:ℝ)) (Icc t T) := by
      refine Set.EqOn.of_subset_closure (s := Ioo t T ∩ D) ?_ hcω continuousOn_const
        (fun d hd => Ioo_subset_Icc_self hd.1) ?_
      · intro d hd
        exact hω d ⟨hd.2, le_of_lt hd.1.2⟩
      · rw [← closure_Ioo (ne_of_lt hlt)]
        calc closure (Ioo t T) ⊆ closure (closure (Ioo t T ∩ D)) :=
              closure_mono (hDd.open_subset_closure_inter isOpen_Ioo)
          _ = closure (Ioo t T ∩ D) := closure_closure
    exact hEqOn ⟨hts, hsT⟩

end ZeroJ
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Cumulative energy `q(s) = ∫₀ˢ |G|²`. -/
noncomputable def qq (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0:ℝ) s, ‖G x.toNNReal ω‖ₑ ^ 2

lemma qq_mono (G : ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone (fun s => qq G s ω) := fun _ _ h =>
  lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast h))

/-- The cumulative energy of a progressive process is progressive. -/
lemma qq_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (i : ℝ≥0) :
    Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)] (fun p : Iic i × Ω => qq G p.1 p.2) := by
  let _ : MeasurableSpace Ω := 𝓕 i
  have he : Measurable (fun q : (Iic i × Ω) × ℝ =>
      ((⟨min q.2.toNNReal i, mem_Iic.2 (min_le_right _ _)⟩ : Iic i), q.1.2)) :=
    ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk.prodMk
      (measurable_snd.comp measurable_fst)
  have hg : Measurable (fun q : (Iic i × Ω) × ℝ => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) :=
    (((hG i).comp_measurable he).measurable.enorm).pow_const 2
  set S : Set ((Iic i × Ω) × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ)} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).coe_nnreal_real))
  have hf := (hg.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have heq : (fun p : Iic i × Ω => qq G p.1 p.2) = fun p => ∫⁻ y : ℝ,
      S.indicator (fun q => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) (p, y) := by
    funext p
    rw [qq, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Icc (0:ℝ) ((p.1 : ℝ≥0) : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem (show (p, x) ∈ S from hx)]
      have : x.toNNReal ≤ i :=
        Real.toNNReal_le_iff_le_coe.2 (le_trans hx.2 (by exact_mod_cast p.1.2))
      simp only [min_eq_left this]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show (p, x) ∉ S from hx)]
  rw [heq]; exact hf

/-- The quadratic-variation cut `G · 1{q ≤ n}`. -/
noncomputable def cutQ (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω => if qq G s ω ≤ n then G s ω else 0

lemma cutQ_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (n : ℝ≥0∞) : IsStronglyProgressive 𝓕 (cutQ n G) := by
  intro i
  have hs : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
      {p : Iic i × Ω | qq G p.1 p.2 ≤ n} := measurableSet_le (qq_prog hG i) measurable_const
  exact StronglyMeasurable.ite hs (hG i) stronglyMeasurable_const

lemma cutQ_abs (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : |cutQ n G s ω| ≤ |G s ω| := by
  simp only [cutQ]; split_ifs <;> simp

lemma cutQ_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) (n : ℝ≥0∞) : L2F 𝓕 P T (cutQ n G) := by
  refine ⟨cutQ_prog hG.1 n, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2⟩
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (cutQ_abs n G _ ω)) 2

/-- The quadratic variation of the cut process is at most `n`. -/
lemma cutQ_qv (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 ≤ n := by
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  set D : Set ℝ := {x | qq G x.toNNReal ω ≤ n} with hD
  have hDm : MeasurableSet D :=
    measurableSet_le (show Monotone (fun x : ℝ => qq G x.toNNReal ω) from
      fun _ _ h => qq_mono G ω (Real.toNNReal_le_toNNReal h)).measurable measurable_const
  have h1 : ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 = ∫⁻ x in Icc (0:ℝ) T ∩ D, f x := by
    rw [inter_comm, ← setLIntegral_indicator hDm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]; simp only [cutQ, show qq G x.toNNReal ω ≤ n from hx, if_true, hf]
    · rw [indicator_of_notMem hx]
      simp only [cutQ, show ¬ qq G x.toNNReal ω ≤ n from hx, if_false]; simp
  rw [h1]
  set S := Icc (0:ℝ) T ∩ D with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe]; simp
  have hbdd : BddAbove S := ⟨T, fun x hx => hx.1.2⟩
  obtain ⟨u, hu, hut, huS⟩ := exists_seq_tendsto_sSup hSne hbdd
  set d := sSup S
  have hsub : S ⊆ (⋃ k, Icc (0:ℝ) (u k)) ∪ {d} := by
    intro x hx
    rcases eq_or_lt_of_le (le_csSup hbdd hx) with h | h
    · exact Or.inr h
    · obtain ⟨k, hk⟩ := (hut.eventually (lt_mem_nhds h)).exists
      exact Or.inl (mem_iUnion.2 ⟨k, hx.1.1, le_of_lt hk⟩)
  calc ∫⁻ x in S, f x ≤ ∫⁻ x in (⋃ k, Icc (0:ℝ) (u k)) ∪ {d}, f x := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x) + ∫⁻ x in ({d} : Set ℝ), f x := lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := by
        rw [setLIntegral_measure_zero ({d} : Set ℝ) f (by simp), add_zero]
    _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
        rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
          Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl (hu h))]
        exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
    _ ≤ n := by
        refine iSup_le fun k => ?_
        have hk := (huS k).2
        have h0 : 0 ≤ u k := (huS k).1.1
        simp only [hD, mem_setOf_eq, qq, Real.coe_toNNReal _ h0] at hk
        exact hk

end Cut
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Conv

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma ofReal_int_le {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi]; simp

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma energy_meas {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (a s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) := by
  have he : Measurable[borel ℝ |>.prod (𝓕 s), Subtype.instMeasurableSpace.prod (𝓕 s)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal s, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic s),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : StronglyMeasurable[borel ℝ |>.prod (𝓕 s)]
      (fun p : ℝ × Ω => (G (min p.1.toNNReal s) p.2) ^ 2) :=
    ((hG s).comp_measurable he).pow 2
  have hi : StronglyMeasurable[𝓕 s]
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) := by
    let _ : MeasurableSpace Ω := 𝓕 s
    exact StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc (a : ℝ) s)) hj
  have heq : (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) =
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) :=
    funext fun ω => setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [min_toNNReal hr.2]
  rw [heq]; exact hi

/-- The path `r ↦ G_r(ω)²` is integrable on `[a, T]` when the energy on `[0, T]` is finite. -/
lemma integrableOn_sq {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (ω : Ω)
    (hfin : ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤) :
    IntegrableOn (fun r : ℝ => (G r.toNNReal ω) ^ 2) (Icc a T) := by
  have h0 : Measurable (fun r : ℝ => (G (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => G (min r.toNNReal T) ω)
      (prog_joint hG T).measurable).pow_const 2
  refine ⟨h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun r hr => ?_)), ?_⟩
  · simp only [min_toNNReal hr.2]
  · have h1 : ∫⁻ r in Icc a T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc ha le_rfl)) hfin
    simpa [HasFiniteIntegral, enorm_pow] using h1

lemma energy_ae_fin {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) : ∀ᵐ ω ∂P, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ := by
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  exact ae_lt_top' hGm.aemeasurable hG.2.ne

/-- Itô isometry for the difference of two Itô integrals, bounded on `[0, u]`. -/
lemma ito_iso_diff_u (S : Setting Ω) {t T : ℝ≥0} {H₁ H₂ J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoIntegral (S.filt t) S.P T S.B H₁ J₁) (h₂ : IsItoIntegral (S.filt t) S.P T S.B H₂ J₂)
    {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖H₁ r.toNNReal ω - H₂ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  have hle : S.filt t ≤ brownianFiltration hB := fun s => ZeroJ.filt_le S t s
  have h₁' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₁ J₁ := ZeroJ.isItoIntegral_mono hle h₁
  have h₂' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₂ J₂ := ZeroJ.isItoIntegral_mono hle h₂
  have hd := Peng1990.SMP.ito_add (fun s => S.meas s) h₁' (Peng1990.SMP.ito_smul h₂' (-1))
  have iso := Peng1990.SMP.ito_isometry (j := 0) (j' := 0) hB hd hd hu
  have hm := Peng1990.SMP.ito_memLp (j := 0) hB hd hu
  simp only [if_true] at iso
  have hL : ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P =
      ENNReal.ofReal (∫ ω, (J₁ u ω + -1 * J₂ u ω) * (J₁ u ω + -1 * J₂ u ω) ∂S.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using hm.integrable_sq)
      (Filter.Eventually.of_forall fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
    ring_nf
  rw [hL, iso]
  refine (ofReal_int_le (Filter.Eventually.of_forall fun ω =>
    setIntegral_nonneg measurableSet_Icc fun r _ => mul_self_nonneg _)).trans
    (lintegral_mono fun ω => ?_)
  refine (ofReal_int_le (Filter.Eventually.of_forall fun r => mul_self_nonneg _)).trans ?_
  refine le_of_eq (lintegral_congr fun r => ?_)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  ring_nf

/-- An Itô integral whose integrand vanishes before `t` vanishes at time `t`. -/
lemma ito_eq_zero_at (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (S.filt t) S.P T S.B H J) (h0 : ∀ s : ℝ≥0, s < t → ∀ ω, H s ω = 0) :
    J t =ᵐ[S.P] fun _ => 0 := by
  have hle := ito_iso_diff_u S hJ (ito_zero (W := S.B)) htT
  have hz : ∀ ω, ∫⁻ r in Icc (0:ℝ) t, ‖H r.toNNReal ω - (fun _ _ => (0:ℝ)) r.toNNReal ω‖ₑ ^ 2
      = 0 := by
    intro ω
    rw [← setLIntegral_congr (Ico_ae_eq_Icc (a := (0:ℝ)) (b := (t:ℝ)))]
    rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => (0:ℝ≥0∞)) fun r hr => ?_]
    · simp
    have : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2
    simp [h0 _ this ω]
  simp only [hz, lintegral_zero, nonpos_iff_eq_zero] at hle
  have hJm : Measurable (J t) := ((hJ.2.1 t).mono ((S.filt t).le t)).measurable
  have := (lintegral_eq_zero_iff ((hJm.sub measurable_const).enorm.pow_const 2)).1 hle
  filter_upwards [this] with ω hω
  simpa using hω

/-- `L²` convergence of Itô integrals from dominated almost-everywhere convergence of the
integrands (dominated convergence + Itô isometry). -/
lemma ito_L2_conv (S : Setting Ω) {t T : ℝ≥0} {H : ℕ → ℝ≥0 → Ω → ℝ} {H₀ G : ℝ≥0 → Ω → ℝ}
    {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    (hJ : ∀ N, IsItoIntegral (S.filt t) S.P T S.B (H N) (J N))
    (hJ₀ : IsItoIntegral (S.filt t) S.P T S.B H₀ J₀)
    (hG : L2F (S.filt t) S.P T G)
    (hbd : ∀ N s ω, |H N s ω - H₀ s ω| ≤ |G s ω|)
    (hconv : ∀ ω, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ →
      ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)),
        Tendsto (fun N => H N r.toNNReal ω) atTop (𝓝 (H₀ r.toNNReal ω))) :
    Tendsto (fun N => ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂S.P) atTop (𝓝 0) := by
  have := S.isProb
  set P := S.P
  set e : ℕ → ℝ≥0∞ := fun N => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with he
  have hle : ∀ N, ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂P ≤ e N := fun N =>
    ito_iso_diff_u S (hJ N) hJ₀ le_rfl
  have hpt : ∀ N ω r, ‖H N r ω - H₀ r ω‖ₑ ^ 2 ≤ ‖G r ω‖ₑ ^ 2 := by
    intro N ω r
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (hbd N r ω)) 2
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  have hjN : ∀ N, Measurable (fun p : ℝ × Ω =>
      ‖H N (min p.1.toNNReal T) p.2 - H₀ (min p.1.toNNReal T) p.2‖ₑ ^ 2) := fun N =>
    ((prog_joint (hJ N).1.1 T).measurable.sub
      (prog_joint hJ₀.1.1 T).measurable).enorm.pow_const 2
  have hmeasN : ∀ N, Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T,
      ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2) := by
    intro N
    have := (hjN N).lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [min_toNNReal hr.2]
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence _ hmeasN
      (fun N => Eventually.of_forall fun ω => lintegral_mono fun r => hpt N ω _) hG.2.ne ?_
    filter_upwards [ae_lt_top' hGm.aemeasurable hG.2.ne] with ω hω
    have h0' : (0 : ℝ≥0∞) = ∫⁻ r in Icc (0:ℝ) T, (0 : ℝ≥0∞) := by simp
    rw [h0']
    refine tendsto_lintegral_of_dominated_convergence' (fun r => ‖G r.toNNReal ω‖ₑ ^ 2) ?_
      (fun N => Eventually.of_forall fun r => hpt N ω _) hω.ne ?_
    · intro N
      have hm := Measurable.of_uncurry_right (f := fun (r : ℝ) (w : Ω) =>
        ‖H N (min r.toNNReal T) w - H₀ (min r.toNNReal T) w‖ₑ ^ 2) (hjN N) (y := ω)
      refine hm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => ?_))
      simp only [min_toNNReal hr.2]
    · filter_upwards [hconv ω hω] with r hr
      have h1 : Tendsto (fun N => H N r.toNNReal ω - H₀ r.toNNReal ω) atTop (𝓝 0) := by
        simpa using hr.sub_const (H₀ r.toNNReal ω)
      have h2 := (ENNReal.continuous_pow 2).tendsto _ |>.comp (continuous_enorm.tendsto _ |>.comp h1)
      simpa [Function.comp_def] using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 (fun _ => bot_le) hle

/-- `L²` convergence gives almost-everywhere convergence along a subsequence. -/
lemma subseq_of_L2 {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ N, AEMeasurable (f N) P) (hg : AEMeasurable g P)
    (h : Tendsto (fun N => ∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k => f (ns k) ω) atTop (𝓝 (g ω)) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae ?_
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hb : ∀ N, P {ω | ε ≤ edist (f N ω) (g ω)} ≤ (∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) / ε ^ 2 := by
    intro N
    refine le_trans (measure_mono fun ω hω => ?_)
      (meas_ge_le_lintegral_div (((hf N).sub hg).enorm.pow_const 2) hε2 (ENNReal.pow_ne_top hεt))
    simp only [mem_setOf_eq, edist_eq_enorm_sub] at hω ⊢
    exact pow_le_pow_left₀ bot_le hω 2
  have h' := ENNReal.Tendsto.div_const h (Or.inr hε2)
  rw [ENNReal.zero_div] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => bot_le) hb

/-- The cumulative energy is left-continuous: if it exceeds `n` at `r > 0`, it already exceeds
`n` strictly before `r`. -/
lemma qq_left (G : ℝ≥0 → Ω → ℝ) (ω : Ω) {r : ℝ≥0} (hr : 0 < r) {n : ℝ≥0∞}
    (h : n < Cut.qq G r ω) : ∃ s < r, n < Cut.qq G s ω := by
  obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_strictMono_tendsto' hr
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  have hsub : Ico (0:ℝ) r ⊆ ⋃ k, Icc (0:ℝ) (u k) := by
    intro x hx
    have hx' : x.toNNReal < r := (Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2
    obtain ⟨k, hk⟩ := (hu2.eventually (lt_mem_nhds hx')).exists
    refine mem_iUnion.2 ⟨k, hx.1, ?_⟩
    have := (Real.toNNReal_lt_iff_lt_coe hx.1).1 hk
    exact this.le
  have hq : Cut.qq G r ω ≤ ⨆ k, Cut.qq G (u k) ω := by
    calc Cut.qq G r ω = ∫⁻ x in Ico (0:ℝ) r, f x := by
          rw [Cut.qq]; exact (setLIntegral_congr Ico_ae_eq_Icc).symm
      _ ≤ ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := lintegral_mono_set hsub
      _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
          rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
            Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl
              (by exact_mod_cast hu.monotone h))]
          exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
      _ = ⨆ k, Cut.qq G (u k) ω := rfl
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 (lt_of_lt_of_le h hq)
  exact ⟨u k, (hu1 k).2, hk⟩

end Conv
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K2h

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- A bound on `∫_A Y` for all `A ∈ m` gives the same bound against every `m`-measurable weight. -/
lemma mult_of_set {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {c : ℝ≥0∞}
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y ω ∂P ≤ c * ∫⁻ ω, g ω ∂P := by
  have hle : (P.withDensity Y).trim hm ≤ (c • P).trim hm := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      Measure.smul_apply, smul_eq_mul]
    exact h A hA
  calc ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hY (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y).trim hm) := (lintegral_trim hm hg).symm
    _ ≤ ∫⁻ ω, g ω ∂((c • P).trim hm) := lintegral_mono' hle le_rfl
    _ = ∫⁻ ω, g ω ∂(c • P) := lintegral_trim hm hg
    _ = c * ∫⁻ ω, g ω ∂P := lintegral_smul_measure c g

/-- An equality `∫_A Y = P(A)` for all `A ∈ m` gives `∫ g Y = ∫ g` for every `m`-measurable `g`. -/
lemma mult_eq_of_set {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂P = P A) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂P := by
  have heq : (P.withDensity Y).trim hm = P.trim hm := by
    refine Measure.ext fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA)]
    exact h A hA
  calc ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hY (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y).trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ ω, g ω ∂(P.trim hm) := by rw [heq]
    _ = ∫⁻ ω, g ω ∂P := lintegral_trim hm hg

lemma ofReal_int_le {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
  calc ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun ω => le_max_left _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun ω => le_max_right _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
        congr 1; funext ω
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]; exact max_eq_left (by positivity)

/-- The remaining energy `∫ₐᵀ |β|²` as a function of `ω`, for `a ≥ t`. -/
lemma rem_meas {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) :
    Measurable (fun ω => ∫⁻ r in Icc a T, ‖β r.toNNReal ω‖ₑ ^ 2) := by
  have hj : Measurable (fun p : ℝ × Ω => ‖startAt t β (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
    (Conv.prog_joint hG T).measurable.enorm.pow_const 2
  have := hj.lintegral_prod_left' (μ := volume.restrict (Icc a T))
  convert this using 1
  funext ω
  refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  simp only [Conv.min_toNNReal hr.2, startAt, htr, if_true]

lemma path_aesm {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => (β r.toNNReal ω) ^ 2) (volume.restrict (Icc a T)) := by
  have h0 : Measurable (fun r : ℝ => (startAt t β (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => startAt t β (min r.toNNReal T) ω)
      (Conv.prog_joint hG T).measurable).pow_const 2
  refine h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun r hr => ?_))
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  simp only [Conv.min_toNNReal hr.2, startAt, htr, if_true]

lemma int_eq_toReal {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    ∫ r in Icc a T, (β r.toNNReal ω) ^ 2 = (∫⁻ r in Icc a T, ‖β r.toNNReal ω‖ₑ ^ 2).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => sq_nonneg _) (path_aesm hG ha ω)]
  congr 1
  refine lintegral_congr fun r => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end K2h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ₀_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma dh_strictMono (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMono (deriv (M.h θ s)) := by
  have hΛ := Λ₀_pos M hM
  apply strictMono_of_deriv_pos
  intro α
  exact lt_of_lt_of_le (by positivity) (hM.h_deriv2 θ s hs α).1

lemma dh_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    deriv (M.h θ s) 0 = 0 := by
  have hmin : IsLocalMin (M.h θ s) 0 := Filter.Eventually.of_forall (fun α => by
    rw [hM.h_zero θ s hs]; exact hM.h_nonneg θ s hs α)
  exact hmin.deriv_eq_zero

lemma Ih_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.Ih θ s 0 = 0 := by
  have hinj := (dh_strictMono M hM θ hs).injective
  unfold Model.Ih
  conv_lhs => rw [← dh_zero M hM θ hs]
  exact Function.leftInverse_invFun hinj 0

lemma H_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.H θ s 0 = 0 := by
  unfold Model.H
  rw [Ih_zero M hM θ hs, hM.h_zero θ s hs]; ring

lemma f_strictMonoOn (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMonoOn (M.f θ s) (Iic M.C₀) := by
  have hΛ := Λ₀_pos M hM
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact (hM.f_diff θ s hs).1.continuous.continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    exact lt_of_lt_of_le (by positivity) (hM.f_deriv_ge θ s hs x (le_of_lt hx))

/-- `f'(η) ≥ f'(C₀) + (C₀ - η)/Λ₀` for `η ≤ C₀`. -/
lemma df_lower (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    deriv (M.f θ s) M.C₀ + (M.C₀ - η) / M.Λ₀ ≤ deriv (M.f θ s) η := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set g : ℝ → ℝ := fun y => deriv (M.f θ s) y + y / M.Λ₀ with hg
  have hgd : ∀ y, HasDerivAt g (deriv (deriv (M.f θ s)) y + 1 / M.Λ₀) y := by
    intro y
    have h1 := (hd2 y).hasDerivAt
    have h2 := (hasDerivAt_id y).div_const M.Λ₀
    have := h1.add h2
    simp only [id] at this
    exact this
  have hanti : AntitoneOn g (Iic M.C₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hgd y).continuousAt).continuousOn
    · exact fun y _ => (hgd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hgd y).deriv]
      have := hM.f_deriv2_le θ s hs y (le_of_lt hy)
      have : -1 / M.Λ₀ + 1 / M.Λ₀ = 0 := by ring
      linarith
  have := hanti hη (le_refl M.C₀) hη
  simp only [g] at this
  have e : (M.C₀ - η) / M.Λ₀ = M.C₀ / M.Λ₀ - η / M.Λ₀ := by ring
  linarith

/-- Quadratic bound: `f(η) ≤ f(C₀) - (C₀ - η)^2 / (2 Λ₀)` for `η ≤ C₀`. -/
lemma f_quad (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.f θ s η ≤ M.f θ s M.C₀ - (M.C₀ - η) ^ 2 / (2 * M.Λ₀) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set ψ : ℝ → ℝ := fun y => M.f θ s y + (M.C₀ - y) ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.f θ s) y - (M.C₀ - y) / M.Λ₀) y := by
    intro y
    have h1 := (hd1 y).hasDerivAt
    have h2 : HasDerivAt (fun y => (M.C₀ - y) ^ 2 / (2 * M.Λ₀))
        (2 * (M.C₀ - y) ^ 1 * (-1) / (2 * M.Λ₀)) y := by
      have := ((hasDerivAt_id y).const_sub M.C₀).pow 2
      simpa using this.div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact (h1.add h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn ψ (Iic M.C₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt).continuousOn
    · exact fun y _ => (hψd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hψd y).deriv]
      have h1 := df_lower M hM θ hs (le_of_lt hy)
      have h2 := hM.f_deriv_ge θ s hs M.C₀ le_rfl
      have : 0 < 1 / M.Λ₀ := by positivity
      linarith
  have := hmono hη (le_refl M.C₀) hη
  simp only [ψ, sub_self] at this
  have h0 : (0:ℝ) ^ 2 / (2 * M.Λ₀) = 0 := by simp
  linarith

lemma f_continuous (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    Continuous (M.f θ s) := (hM.f_diff θ s hs).1.continuous

/-- Existence of a preimage `η ≤ C₀` of any `y ≤ f(C₀)`. -/
lemma f_surj (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : ∃ η, η ≤ M.C₀ ∧ M.f θ s η = y := by
  have hΛ := Λ₀_pos M hM
  set η₀ := M.C₀ - Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) with hη₀
  have hsq : 0 ≤ Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) := Real.sqrt_nonneg _
  have hle : η₀ ≤ M.C₀ := by linarith
  have hfη₀ : M.f θ s η₀ ≤ y := by
    have := f_quad M hM θ hs hle
    have e : (M.C₀ - η₀) ^ 2 = 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
      rw [hη₀, sub_sub_cancel, Real.sq_sqrt (by nlinarith)]
    rw [e] at this
    have : 2 * M.Λ₀ * (M.f θ s M.C₀ - y) / (2 * M.Λ₀) = M.f θ s M.C₀ - y := by
      field_simp
    linarith
  obtain ⟨η, hη, hfη⟩ := intermediate_value_Icc hle (f_continuous M hM θ hs).continuousOn
    ⟨hfη₀, hy⟩
  exact ⟨η, hη.2, hfη⟩

lemma If_spec (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : M.If θ s y ≤ M.C₀ ∧ M.f θ s (M.If θ s y) = y := by
  obtain ⟨η, hη, hfη⟩ := f_surj M hM θ hs hy
  refine ⟨(Function.invFun (fun η : Set.Iic M.C₀ => M.f θ s η) y).2, ?_⟩
  have := @Function.invFun_eq (Set.Iic M.C₀) ℝ ⟨⟨M.C₀, Set.mem_Iic.mpr le_rfl⟩⟩
    (fun η : Set.Iic M.C₀ => M.f θ s η) y ⟨⟨η, hη⟩, hfη⟩
  exact this

lemma If_sq (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) :
    (M.C₀ - M.If θ s y) ^ 2 ≤ 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  have := f_quad M hM θ hs h1
  rw [h2] at this
  have h3 : (M.C₀ - M.If θ s y) ^ 2 / (2 * M.Λ₀) ≤ M.f θ s M.C₀ - y := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h3

lemma If_le_iff (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y a : ℝ}
    (hy : y ≤ M.f θ s M.C₀) (ha : a ≤ M.C₀) :
    M.If θ s y ≤ a ↔ y ≤ M.f θ s a := by
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  conv_rhs => rw [← h2]
  exact ((f_strictMonoOn M hM θ hs).le_iff_le h1 ha).symm


/-! ### The deterministic contract (3.6) -/

section Eta
variable (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ)

/-- `ε_n = (L̄ - x)/n`. -/
noncomputable def eps : ℝ := (M.Lbar θ t - x) / n

lemma eps_nonneg (hx : x ≤ M.Lbar θ t) : 0 ≤ eps M θ t x n := by
  unfold eps; apply div_nonneg <;> [linarith; positivity]

lemma eta_b1 {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s < t + eps M θ t x n) :
    M.eta36 θ t x n s = M.If θ s (M.f θ s M.C₀ - n) := by
  unfold Model.eta36; rw [if_pos ⟨h1, h2⟩]

lemma eta_b2 {s : ℝ} (h1 : (t:ℝ) + eps M θ t x n ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s = M.C₀ := by
  unfold Model.eta36
  rw [if_neg (fun h => by unfold eps at h1; linarith [h.2]), if_pos ⟨h1, h2⟩]

lemma s_mem_of (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) : s ∈ Icc (0:ℝ) M.T :=
  ⟨le_trans (NNReal.coe_nonneg t) h1, by linarith⟩

lemma f_eta_b1 (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) :
    M.f θ s (M.eta36 θ t x n s) = M.f θ s M.C₀ - n := by
  rw [eta_b1 M θ t x n h1 h2]
  exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h2) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2

lemma eta_le (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s ≤ M.C₀ := by
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  · rw [eta_b2 M θ t x n h h2]

lemma eta_ge (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.C₀ - Real.sqrt (2 * M.Λ₀ * n) ≤ M.eta36 θ t x n s := by
  have hΛ := Λ₀_pos M hM
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    have hs := s_mem_of M θ t x n hε h1 h
    have hy : M.f θ s M.C₀ - n ≤ M.f θ s M.C₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq := If_sq M hM θ hs hy
    have h3 : M.C₀ - M.If θ s (M.f θ s M.C₀ - n) ≤ Real.sqrt (2 * M.Λ₀ * n) := by
      rw [show M.f θ s M.C₀ - (M.f θ s M.C₀ - n) = (n:ℝ) by ring] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  · rw [eta_b2 M θ t x n h h2]
    linarith [Real.sqrt_nonneg (2 * M.Λ₀ * n)]

lemma If_measSet (hM : M.A22) (A : Set ℝ) (hA : MeasurableSet A) (hAT : A ⊆ Icc (0:ℝ) M.T) (g : ℝ → ℝ)
    (hg : Measurable g) (hgle : ∀ s ∈ A, g s ≤ M.f θ s M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {s | M.If θ s (g s) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hs; exact le_trans (If_spec M hM θ (hAT hs) (hgle s hs)).1 ha
    rw [this]; exact hA
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A ∩ {s | g s ≤ M.f θ s a} := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hs; exact If_le_iff M hM θ (hAT hs) (hgle s hs) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma f_meas_s (hM : M.A22) {a : ℝ} : Measurable (fun s => M.f θ s a) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma eta_measurable (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    Measurable (fun s : ℝ => M.eta36 θ t x n s) := by
  apply measurable_of_Iic
  intro a
  set e := eps M θ t x n with he
  have key : (fun s : ℝ => M.eta36 θ t x n s) ⁻¹' Iic a =
      (Ico (t:ℝ) (t + e) ∩ {s | M.If θ s (M.f θ s M.C₀ - n) ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ Icc ((t:ℝ) + e) M.T) ∩ {_s | M.C₀ ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ (Icc ((t:ℝ) + e) M.T)ᶜ) ∩ {_s | (0:ℝ) ≤ a}) := by
    ext s
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_compl_iff,
      mem_setOf_eq, Model.eta36, he, eps]
    split_ifs <;> tauto
  rw [key]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · refine If_measSet M θ hM _ measurableSet_Ico ?_ _ ?_ ?_ a
    · intro s hs; exact s_mem_of M θ t x n hε hs.1 hs.2
    · exact (f_meas_s M θ hM).sub measurable_const
    · intro s _; linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc).inter
      (by by_cases h : M.C₀ ≤ a <;> simp [h])
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc.compl).inter
      (by by_cases h : (0:ℝ) ≤ a <;> simp [h])


lemma f_eta_eq (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {r : ℝ} (h1 : (t:ℝ) ≤ r)
    (h2 : r ≤ M.T) :
    M.f θ r (M.eta36 θ t x n r) =
      M.f θ r M.C₀ - (if r < t + eps M θ t x n then (n:ℝ) else 0) := by
  split_ifs with h
  · exact f_eta_b1 M θ t x n hM hε h1 h
  · rw [eta_b2 M θ t x n (not_lt.1 h) h2]; ring

lemma f_C₀_bound (hM : M.A22) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : |M.f θ r M.C₀| ≤ M.Λ₀ := by
  have hΛ := Λ₀_pos M hM
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  have : 0 < 1 / M.Λ₀ := by positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  rw [abs_le]; constructor <;> linarith

lemma intOn_fC₀ (hM : M.A22) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r M.C₀) (Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (f_meas_s M θ hM).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr =>
    by rw [Real.norm_eq_abs]; exact f_C₀_bound M θ hM ⟨le_trans ha hr.1, le_trans hr.2 hb⟩

lemma intOn_feta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {a b : ℝ} (ha : (t:ℝ) ≤ a)
    (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc a b) := by
  have hmeas : Measurable (fun r => M.f θ r (M.eta36 θ t x n r)) :=
    hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk (eta_measurable M θ t x n hM hε)))
  refine Measure.integrableOn_of_bounded (M := M.Λ₀ + n) (by simp) hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have hr1 : (t:ℝ) ≤ r := le_trans ha hr.1
  have hr2 : r ≤ M.T := le_trans hr.2 hb
  rw [Real.norm_eq_abs, f_eta_eq M θ t x n hM hε hr1 hr2]
  have hb' := f_C₀_bound M θ hM ⟨le_trans (NNReal.coe_nonneg t) hr1, hr2⟩
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> rw [abs_le] at hb' ⊢ <;> constructor <;> linarith [hb'.1, hb'.2]

lemma int_f_eta (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ}
    (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
      (∫ r in Icc (t:ℝ) s, M.f θ r M.C₀) - n * (min s (t + eps M θ t x n) - t) := by
  set e := eps M θ t x n with he
  have he0 : 0 ≤ e := eps_nonneg M θ t x n hx
  rcases lt_or_ge s (t + e) with hs | hs
  · rw [min_eq_left hs.le]
    have : ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t:ℝ) s, (M.f θ r M.C₀ - n) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      exact f_eta_b1 M θ t x n hM hε hr.1 (lt_of_le_of_lt hr.2 hs)
    have h3 := integral_sub (μ := volume.restrict (Icc (t:ℝ) s)) (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2)
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [this, h3, setIntegral_const, Real.volume_real_Icc_of_le h1, smul_eq_mul]
    ring
  · rw [min_eq_right hs]
    have hU : Ico (t:ℝ) (t + e) ∪ Icc (t + e) s = Icc (t:ℝ) s :=
      Set.Ico_union_Icc_eq_Icc (by linarith) hs
    have hD : Disjoint (Ico (t:ℝ) (t + e)) (Icc (t + e) s) :=
      Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1]
    have hI1 : IntegrableOn (fun r => M.f θ r M.C₀) (Ico (t:ℝ) (t + e)) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hI2 : IntegrableOn (fun r => M.f θ r M.C₀) (Icc (t + e) s) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    have hJ1 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Ico (t:ℝ) (t + e)) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hJ2 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc (t + e) s) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    rw [← hU, setIntegral_union hD measurableSet_Icc hJ1 hJ2, setIntegral_union hD measurableSet_Icc hI1 hI2]
    have e1 : ∫ r in Ico (t:ℝ) (t + e), M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Ico (t:ℝ) (t + e), (M.f θ r M.C₀ - n) :=
      setIntegral_congr_fun measurableSet_Ico fun r hr => f_eta_b1 M θ t x n hM hε hr.1 hr.2
    have e2 : ∫ r in Icc (t + e) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t + e) s, M.f θ r M.C₀ :=
      setIntegral_congr_fun measurableSet_Icc fun r hr => by
        rw [eta_b2 M θ t x n hr.1 (le_trans hr.2 h2)]
    have h3 := integral_sub (μ := volume.restrict (Ico (t:ℝ) (t + e))) hI1
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [e1, e2, h3, setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
    ring

end Eta

end L34
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace L25

open L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma dh_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    |a| / M.Λ₀ ≤ |deriv (M.h θ s) a| ∧ |deriv (M.h θ s) a| ≤ M.Λ₀ * |a| := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  -- g(a) = Λ₀ a - h'(a) and k(a) = h'(a) - a/Λ₀ are monotone
  have hg : Monotone (fun a => M.Λ₀ * a - deriv (M.h θ s) a) := by
    apply monotone_of_deriv_nonneg
    · exact ((differentiable_id.const_mul _).sub hd2)
    · intro y
      have h1 : HasDerivAt (fun a => M.Λ₀ * a - deriv (M.h θ s) a)
          (M.Λ₀ * 1 - deriv (deriv (M.h θ s)) y) y :=
        ((hasDerivAt_id y).const_mul M.Λ₀).sub (hd2 y).hasDerivAt
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).2]
  have hk : Monotone (fun a => deriv (M.h θ s) a - a / M.Λ₀) := by
    apply monotone_of_deriv_nonneg
    · exact hd2.sub (differentiable_id.div_const _)
    · intro y
      have h1 : HasDerivAt (fun a => deriv (M.h θ s) a - a / M.Λ₀)
          (deriv (deriv (M.h θ s)) y - 1 / M.Λ₀) y :=
        (hd2 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).1]
  have h0 := dh_zero M hM θ hs
  rcases le_total 0 a with ha | ha
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : 0 ≤ a / M.Λ₀ := div_nonneg ha hΛ.le
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : a / M.Λ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hΛ.le
    rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    have e : -a / M.Λ₀ = -(a / M.Λ₀) := by ring
    rw [e]
    constructor <;> nlinarith

lemma dh_surj (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    ∃ a, deriv (M.h θ s) a = z := by
  have hΛ := Λ₀_pos M hM
  have hcont : Continuous (deriv (M.h θ s)) := (hM.h_diff θ s hs).2.continuous
  have hmono := dh_strictMono M hM θ hs
  have h0 := dh_zero M hM θ hs
  -- at a = Λ₀ |z| the derivative is ≥ |z|, at a = -Λ₀ |z| it is ≤ -|z|
  have hp : z ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
    have := (dh_bounds M θ hM hs (M.Λ₀ * |z|)).1
    have hpos : 0 ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
      rw [← h0]; exact hmono.monotone (by positivity)
    rw [abs_of_nonneg hpos, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [le_abs_self z]
  have hn : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ z := by
    have := (dh_bounds M θ hM hs (-(M.Λ₀ * |z|))).1
    have hneg : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ 0 := by
      rw [← h0]; exact hmono.monotone (by
        have : 0 ≤ M.Λ₀ * |z| := by positivity
        linarith)
    rw [abs_of_nonpos hneg, abs_neg, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [neg_abs_le z]
  have hle : -(M.Λ₀ * |z|) ≤ M.Λ₀ * |z| := by
    have : 0 ≤ M.Λ₀ * |z| := by positivity
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hn, hp⟩
  exact ⟨a, ha⟩

lemma dh_Ih (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    deriv (M.h θ s) (M.Ih θ s z) = z :=
  Function.invFun_eq (dh_surj M θ hM hs z)

lemma Ih_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |M.Ih θ s z| ≤ M.Λ₀ * |z| := by
  have hΛ := Λ₀_pos M hM
  have := (dh_bounds M θ hM hs (M.Ih θ s z)).1
  rw [dh_Ih M θ hM hs z, div_le_iff₀ hΛ] at this
  linarith

lemma h_lower (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    a ^ 2 / (2 * M.Λ₀) ≤ M.h θ s a := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  set ψ : ℝ → ℝ := fun a => M.h θ s a - a ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.h θ s) y - y / M.Λ₀) y := by
    intro y
    have h2 : HasDerivAt (fun a => a ^ 2 / (2 * M.Λ₀)) (2 * y ^ 1 * 1 / (2 * M.Λ₀)) y := by
      simpa using ((hasDerivAt_id y).pow 2).div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact ((hd1 y).hasDerivAt.sub h2).congr_deriv (by field_simp)
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt
  have hdiff : Differentiable ℝ ψ := fun y => (hψd y).differentiableAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hM.h_zero θ s hs]
  have hb := fun y => dh_bounds M θ hM hs y
  have key : 0 ≤ ψ a := by
    rcases le_total 0 a with ha | ha
    · have hm : MonotoneOn ψ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Ici] at hy
        rw [(hψd y).deriv]
        have hy0 : 0 ≤ y := le_of_lt hy
        have hpos : 0 ≤ deriv (M.h θ s) y := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonneg hy0, abs_of_nonneg hpos] at this
        linarith
      have := hm (le_refl (0:ℝ)) ha ha
      rwa [hψ0] at this
    · have hm : AntitoneOn ψ (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Iic] at hy
        rw [(hψd y).deriv]
        have hy0 : y ≤ 0 := le_of_lt hy
        have hneg : deriv (M.h θ s) y ≤ 0 := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonpos hy0, abs_of_nonpos hneg] at this
        have e : -y / M.Λ₀ = -(y / M.Λ₀) := by ring
        linarith
      have := hm ha (le_refl (0:ℝ)) ha
      rwa [hψ0] at this
  simp only [ψ] at key
  linarith

/-- `|z|² ≤ 2 Λ₀³ h(I^h(z))`. -/
lemma z_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * M.h θ s (M.Ih θ s z) := by
  have hΛ := Λ₀_pos M hM
  set a := M.Ih θ s z
  have h1 := (dh_bounds M θ hM hs a).2
  rw [dh_Ih M θ hM hs z] at h1
  have h2 := h_lower M θ hM hs a
  have h3 : z ^ 2 ≤ M.Λ₀ ^ 2 * a ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg z) h1
    rw [← sq_abs z, ← sq_abs a]; nlinarith [sq_abs z, sq_abs a]
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- `C₀ - η ≤ Λ₀ (f(C₀) - f(η))` for `η ≤ C₀`. -/
lemma C₀_sub_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.C₀ - η ≤ M.Λ₀ * (M.f θ s M.C₀ - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, -⟩ := hM.f_diff θ s hs
  have hm : MonotoneOn (fun y => M.f θ s y - y / M.Λ₀) (Iic M.C₀) := by
    have hd : ∀ y, HasDerivAt (fun y => M.f θ s y - y / M.Λ₀) (deriv (M.f θ s) y - 1 / M.Λ₀) y :=
      fun y => (hd1 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Iic] at hy
    rw [(hd y).deriv]
    linarith [hM.f_deriv_ge θ s hs y (le_of_lt hy)]
  have := hm hη (le_refl M.C₀) hη
  simp only at this
  have e : (M.C₀ - η) = M.Λ₀ * (M.C₀ / M.Λ₀ - η / M.Λ₀) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hΛ.le

/-- `η² ≤ (2 C₀² + 4 Λ₀)(1 - f(η))` for `η ≤ C₀`. -/
lemma eta_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    η ^ 2 ≤ (2 * M.C₀ ^ 2 + 4 * M.Λ₀) * (1 - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  have hq := f_quad M hM θ hs hη
  have hfC := hM.f_le θ s hs M.C₀ le_rfl
  have hfη := hM.f_le θ s hs η hη
  have : 0 < 1 / M.Λ₀ := by positivity
  have e : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  have h1 : (M.C₀ - η) ^ 2 ≤ 2 * M.Λ₀ * (- M.f θ s η) := by
    have : (M.C₀ - η) ^ 2 / (2 * M.Λ₀) ≤ - M.f θ s η := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : η ^ 2 ≤ 2 * M.C₀ ^ 2 + 2 * (M.C₀ - η) ^ 2 := by nlinarith [sq_nonneg (M.C₀ + (M.C₀ - η))]
  have h3 : 0 ≤ 2 * M.C₀ ^ 2 := by positivity
  nlinarith

end L25
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- `λ (f + H) ≤ ½ α² − ½ (α − λ z)²` with `α = I^h(z)`, `λ = Λ₀⁻³`. -/
lemma drift_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) (z : ℝ) :
    (1 / M.Λ₀ ^ 3) * (M.f θ s η + M.H θ s z) ≤
      (1 / 2) * (M.Ih θ s z) ^ 2 - (1 / 2) * (M.Ih θ s z - (1 / M.Λ₀ ^ 3) * z) ^ 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hz := L25.z_sq_le M θ hM hs z
  have hf := hM.f_le θ s hs η hη
  have hf0 : M.f θ s η ≤ 0 := hf.trans (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  unfold Model.H
  set a := M.Ih θ s z
  set l : ℝ := 1 / M.Λ₀ ^ 3 with hl
  have hl0 : 0 < l := by positivity
  have h1 : l * z ^ 2 ≤ 2 * M.h θ s a := by
    rw [hl, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hl0.le, mul_nonpos_of_nonneg_of_nonpos hl0.le hf0]

/-- (2.12): `0 ≤ H(θ; s, z) ≤ Λ₀ z² / 2`. -/
lemma H_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    0 ≤ M.H θ s z ∧ M.H θ s z ≤ M.Λ₀ * z ^ 2 / 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hza := L25.dh_Ih M θ hM hs z
  have hlow := L25.h_lower M θ hM hs (M.Ih θ s z)
  have hmono := L34.dh_strictMono M hM θ hs
  obtain ⟨hd1, -⟩ := hM.h_diff θ s hs
  have h0 := hM.h_zero θ s hs
  unfold Model.H
  set a := M.Ih θ s z with ha
  constructor
  · -- `h(a) ≤ a h'(a) = a z` by the mean value theorem and monotonicity of `h'`
    rcases lt_trichotomy 0 a with hpos | hzero | hneg
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hpos hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hcd
      have : deriv (M.h θ s) c ≤ z := hza ▸ hmono.monotone hc.2.le
      nlinarith
    · rw [← hzero, h0]; simp
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hneg hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, zero_sub, zero_sub, eq_div_iff (by linarith)] at hcd
      have : z ≤ deriv (M.h θ s) c := hza ▸ hmono.monotone hc.1.le
      nlinarith
  · rw [div_le_iff₀ (by positivity)] at hlow
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_nonneg (a - M.Λ₀ * z)]

end Q61e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61h

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Clamping a time into `[0, T]`. -/
def clampT (r : ℝ) : ℝ := max 0 (min r M.T)

lemma clampT_mem (r : ℝ) : clampT M r ∈ Icc (0:ℝ) M.T :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩

lemma clampT_eq {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : clampT M r = r := by
  unfold clampT; rw [min_eq_left hr.2, max_eq_right hr.1]

lemma measurable_clampT : Measurable (clampT M) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- `(s, z) ↦ I^h(θ; s, z)` is jointly measurable on `[0, T] × ℝ` (after clamping the time). -/
lemma Ih_meas (hM : M.A22) : Measurable (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) := by
  refine measurable_of_Iio fun x => ?_
  have hset : (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) ⁻¹' Iio x =
      {p : ℝ × ℝ | p.2 < deriv (M.h θ (clampT M p.1)) x} := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_setOf_eq]
    have hs := clampT_mem M p.1
    have hmono := L34.dh_strictMono M hM θ hs
    rw [← hmono.lt_iff_lt, L25.dh_Ih M θ hM hs]
  rw [hset]
  have hdh : Measurable (fun p : ℝ × ℝ => deriv (M.h θ (clampT M p.1)) x) :=
    hM.dh_meas.comp (measurable_const.prodMk (((measurable_clampT M).comp measurable_fst).prodMk
      measurable_const))
  exact measurableSet_lt measurable_snd hdh

/-- The drift `r ↦ f(θ; r, η_r) + H(θ; r, Z_r)` of a fixed type is integrable on `[a, b] ⊆ [0, T]`
when `η` is bounded and `Z` is square integrable there. -/
lemma drift_int (hM : M.A22) {Ω : Type} (η Z : ℝ≥0 → Ω → ℝ) (ω : Ω) {a b : ℝ≥0} (hb : b ≤ M.T)
    (K : ℝ) (hηm : Measurable fun r : ℝ => η (min r.toNNReal M.T) ω)
    (hZm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω)
    (hηb : ∀ s : ℝ≥0, a ≤ s → s ≤ b → -K ≤ η s ω ∧ η s ω ≤ M.C₀)
    (hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (a : ℝ) b)) :
    IntegrableOn (M.drift θ η Z ω) (Icc (a : ℝ) b) := by
  have hΛ := L34.Λ₀_pos M hM
  -- a measurable function agreeing with the drift on `[a, b]`
  set e : ℝ → ℝ := fun r => η (min r.toNNReal M.T) ω with he
  set z : ℝ → ℝ := fun r => Z (min r.toNNReal M.T) ω with hz
  set φ : ℝ → ℝ := fun r => M.f θ (clampT M r) (e r) +
    (z r * M.Ih θ (clampT M r) (z r) - M.h θ (clampT M r) (M.Ih θ (clampT M r) (z r))) with hφ
  have hφm : Measurable φ := by
    have hc := measurable_clampT M
    have hI : Measurable (fun r => M.Ih θ (clampT M r) (z r)) :=
      (Ih_meas M θ hM).comp (measurable_id.prodMk hZm)
    refine (hM.f_meas.comp (measurable_const.prodMk (hc.prodMk hηm))).add
      ((hZm.mul hI).sub (hM.h_meas.comp (measurable_const.prodMk (hc.prodMk hI))))
  have hab : ∀ r ∈ Icc (a : ℝ) b, r ∈ Icc (0:ℝ) M.T := fun r hr =>
    ⟨(NNReal.coe_nonneg a).trans hr.1, hr.2.trans (by exact_mod_cast hb)⟩
  have hmin : ∀ r ∈ Icc (a : ℝ) b, min r.toNNReal M.T = r.toNNReal := fun r hr =>
    min_eq_left (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hab r hr).1]; exact (hab r hr).2)
  have heq : EqOn (M.drift θ η Z ω) φ (Icc (a : ℝ) b) := by
    intro r hr
    simp only [Model.drift, Model.H, hφ, he, hz, hmin r hr, clampT_eq M (hab r hr)]
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Icc
  -- domination
  set C : ℝ := |M.f θ 0 (-K)| + M.ρ M.T with hC
  refine Integrable.mono' ((integrableOn_const (C := C) (by simp)).add (hZ2.const_mul (M.Λ₀ / 2)))
    hφm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 := hab r hr
  rw [← heq hr]
  have hrnn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0.1
  have hηr := hηb r.toNNReal (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.1)
    (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.2)
  have hH := Q61e.H_bounds M θ hM hr0 (Z r.toNNReal ω)
  have hf := hM.f_le θ r hr0 _ hηr.2
  have hfmono : M.f θ r (-K) ≤ M.f θ r (η r.toNNReal ω) :=
    (L34.f_strictMonoOn M hM θ hr0).monotoneOn (hηr.1.trans hηr.2) hηr.2 hηr.1
  have hfu := hM.f_unif θ r hr0 0 ⟨le_rfl, by positivity⟩ (-K) (hηr.1.trans hηr.2)
  have hρ : M.ρ |r - 0| ≤ M.ρ M.T := by
    rw [sub_zero, abs_of_nonneg hr0.1]
    exact hM.modulus.mono hr0.1 (by positivity : (0:ℝ) ≤ M.T) hr0.2
  have hf0 : M.f θ r (η r.toNNReal ω) ≤ 0 := hf.trans (by
    rw [neg_div]; exact neg_nonpos.2 (by positivity))
  simp only [Model.drift, Pi.add_apply, Real.norm_eq_abs]
  have h1 := (abs_le.1 hfu).1
  have h2 : |M.f θ 0 (-K)| ≥ -M.f θ 0 (-K) := neg_le_abs _
  rw [abs_le]
  constructor <;> nlinarith [hH.1, hH.2]

end Q61h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q218

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The time-clamped effort `α'_r = I^h(θ; r ∧ T, Z_r)` started at `t` is progressive. -/
lemma alphac_prog (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (Z : ℝ≥0 → Ω → ℝ) (hZ : IsStronglyProgressive (S.filt t) Z) :
    IsStronglyProgressive (S.filt t)
      (startAt t (fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω))) := by
  classical
  intro s
  have heq : (fun p : Set.Iic s × Ω =>
      startAt t (fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω)) p.1 p.2) =
      fun p => if p ∈ {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} then
        M.Ih θ (Q61h.clampT M ((p.1 : ℝ≥0) : ℝ)) (Z p.1 p.2) else 0 := by
    funext p; by_cases hp : t ≤ (p.1 : ℝ≥0) <;> simp [startAt, hp]
  rw [heq]
  letI : MeasurableSpace Ω := S.filt t s
  have hcoe : Measurable (fun p : Set.Iic s × Ω => ((p.1 : ℝ≥0) : ℝ)) :=
    (measurable_subtype_coe.comp measurable_fst).coe_nnreal_real
  have hc : MeasurableSet {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  refine (Measurable.ite hc ?_ measurable_const).stronglyMeasurable
  exact (Q61h.Ih_meas M θ hM).comp (hcoe.prodMk (hZ s).measurable)

lemma alphac_bound (hM : M.A22) (r z : ℝ) :
    |M.Ih θ (Q61h.clampT M r) z| ≤ M.Λ₀ * |z| :=
  L25.Ih_bound M θ hM (Q61h.clampT_mem M r) z

lemma Lbar_eq_set {a : ℝ} (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

/-- (2.18), "only if": an admissible contract for `(t, x)` forces `x ≤ L̄^θ_t`. -/
theorem le_Lbar (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (x : ℝ) (ht : t < M.T) (η Z : ℝ≥0 → Ω → ℝ) (hA : M.InA S θ t x η Z) :
    x ≤ M.Lbar θ t := by
  classical
  obtain ⟨J, ⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, hJc⟩, hfin⟩ := hA
  have hΛ := L34.Λ₀_pos M hM
  set α' : ℝ≥0 → Ω → ℝ := fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω) with hα'
  have hαp := alphac_prog M θ hM S t Z hZp
  -- square integrability of the clamped effort
  have hpt : ∀ r ω, ‖startAt t α' r ω‖ₑ ^ 2 ≤ ENNReal.ofReal (M.Λ₀ ^ 2) * ‖startAt t Z r ω‖ₑ ^ 2 := by
    intro r ω
    by_cases hr : t ≤ r
    · simp only [startAt, if_pos hr, hα', Real.enorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_pow hΛ.le, ← mul_pow, ← ENNReal.ofReal_mul hΛ.le]
      gcongr
      exact alphac_bound M θ hM _ _
    · simp [startAt, hr]
  have hL2 : L2F (S.filt t) S.P M.T (startAt t α') := by
    refine ⟨hαp, ?_⟩
    have hb : ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P ≤
        ENNReal.ofReal (M.Λ₀ ^ 2) *
          ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
      calc ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
          ≤ ∫⁻ ω, ENNReal.ofReal (M.Λ₀ ^ 2) *
              ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
            refine lintegral_mono fun ω => ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono fun r => hpt _ _
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    exact lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ.1.2)
  obtain ⟨I, hI⟩ := ito_exists_filt S t M.T (startAt t α') hL2
    (fun s hs ω => by simp [startAt, not_le.2 hs])
  set K : ℝ := max (max Kz 0) M.Λ₀ with hK
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |α' r ω| ≤ K * |Z r ω| := fun r _ _ ω =>
    (alphac_bound M θ hM _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  obtain ⟨hQprob, hMint, hM0⟩ := girsanov_bmo_mean_zero S t M.T ht.le Z α' J I K hZK hαZ hJ hI
  -- the pathwise inequality
  have hpath : ∀ᵐ ω ∂S.P, x + (J M.T ω - J t ω -
      ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω) ≤ M.Lbar θ t := by
    filter_upwards [hfin, Conv.energy_ae_fin hJ.1] with ω ⟨hint, hfwd⟩ hE
    have hmem : ∀ r ∈ Icc (t : ℝ) M.T, r ∈ Icc (0:ℝ) M.T := fun r hr =>
      ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2⟩
    have htr : ∀ r ∈ Icc (t : ℝ) M.T, t ≤ r.toNNReal := fun r hr => by
      rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hr.1
    have hrT : ∀ r ∈ Icc (t : ℝ) M.T, r.toNNReal ≤ M.T := fun r hr => by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    have hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (t : ℝ) M.T) :=
      (Conv.integrableOn_sq hJ.1.1 M.T (NNReal.coe_nonneg t) ω hE).congr_fun
        (fun r hr => by simp only [startAt, if_pos (htr r hr)]) measurableSet_Icc
    -- measurable versions of the paths
    have hzm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω :=
      Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => Z (min r.toNNReal M.T) ω)
        (Conv.prog_joint hZp M.T).measurable
    have hprod : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω *
        M.Ih θ (Q61h.clampT M ((min r.toNNReal M.T : ℝ≥0) : ℝ)) (Z (min r.toNNReal M.T) ω) :=
      hzm.mul ((Q61h.Ih_meas M θ hM).comp
        (((measurable_real_toNNReal.min measurable_const).coe_nnreal_real).prodMk hzm))
    have hZα : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * α' r.toNNReal ω) (Icc (t : ℝ) M.T) := by
      refine Integrable.mono' (hZ2.const_mul M.Λ₀) ?_ ?_
      · refine hprod.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
          (Eventually.of_forall fun r hr => ?_))
        simp only [hα', min_eq_left (hrT r hr)]
      · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
        have hb := alphac_bound M θ hM (r.toNNReal : ℝ) (Z r.toNNReal ω)
        simp only [hα', Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (Z r.toNNReal ω), sq_abs (Z r.toNNReal ω)]
    have hdiff : IntegrableOn (fun r => M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)
        (Icc (t : ℝ) M.T) := hint.sub hZα
    have hle : ∫ r in Icc (t : ℝ) M.T, (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω) ≤
        ∫ r in Icc (t : ℝ) M.T, M.f θ r M.C₀ := by
      refine setIntegral_mono_on hdiff (L34.intOn_fC₀ M θ hM (NNReal.coe_nonneg t) le_rfl)
        measurableSet_Icc fun r hr => ?_
      have hr0 := hmem r hr
      have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0.1
      have hηr := (hηb r.toNNReal (htr r hr) (hrT r hr) ω).2
      have hfm : M.f θ r (η r.toNNReal ω) ≤ M.f θ r M.C₀ :=
        (L34.f_strictMonoOn M hM θ hr0).monotoneOn hηr (mem_Iic.2 le_rfl) hηr
      have hh := hM.h_nonneg θ r hr0 (M.Ih θ r (Z r.toNNReal ω))
      simp only [Model.drift, Model.H, hα', hrr, Q61h.clampT_eq M hr0]
      linarith
    have hsplit : ∫ r in Icc (t : ℝ) M.T, M.drift θ η Z ω r =
        (∫ r in Icc (t : ℝ) M.T, (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)) +
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω := by
      rw [← integral_add hdiff hZα]; congr 1; funext r; ring
    have hf := hfwd
    simp only [Model.fwd] at hf
    rw [Lbar_eq_set M θ (by exact_mod_cast ht.le)]
    linarith
  -- integrate under the Girsanov measure
  set Q := S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I M.T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) M.T, (α' r.toNNReal ω) ^ 2)) with hQ
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  haveI := hQprob
  calc x = ∫ ω, (x + (J M.T ω - J t ω -
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω)) ∂Q := by
        rw [integral_add (integrable_const x) hMint, hM0, integral_const]
        simp
    _ ≤ ∫ _ω, M.Lbar θ t ∂Q :=
        integral_mono_ae ((integrable_const x).add hMint) (integrable_const _) (hQP.ae_le hpath)
    _ = M.Lbar θ t := by rw [integral_const]; simp

/-- (2.18): for `t < T`, `𝒜^θ_{t,x} ≠ ∅` if and only if `x ≤ L̄^θ_t`. -/
theorem eq218 (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (x : ℝ)
    (ht : t < M.T) : (∃ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z) ↔ x ≤ M.Lbar θ t := by
  constructor
  · rintro ⟨η, Z, h⟩; exact le_Lbar M θ hM S t x ht η Z h
  · intro hx
    obtain ⟨N, hN⟩ := (lemma_3_4 M hM S θ t ht 1 one_pos).1 x hx
    exact ⟨_, _, (hN N le_rfl).2.2.2.1⟩

end Q218
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q44

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

theorem at_Lbar (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (x : ℝ) (ht : t < M.T) (η Z : ℝ≥0 → Ω → ℝ) (hA : M.InA S θ t x η Z)
    (hx : x = M.Lbar θ t) :
    ∀ᵐ ω ∂S.P, ∀ᵐ r ∂(volume.restrict (Icc (t : ℝ) M.T)),
      η r.toNNReal ω = M.C₀ ∧ Z r.toNNReal ω = 0 := by
  classical
  obtain ⟨J, ⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, hJc⟩, hfin⟩ := hA
  have hΛ := L34.Λ₀_pos M hM
  set α' : ℝ≥0 → Ω → ℝ := fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω) with hα'
  have hαp := Q218.alphac_prog M θ hM S t Z hZp
  -- square integrability of the clamped effort
  have hpt : ∀ r ω, ‖startAt t α' r ω‖ₑ ^ 2 ≤ ENNReal.ofReal (M.Λ₀ ^ 2) * ‖startAt t Z r ω‖ₑ ^ 2 := by
    intro r ω
    by_cases hr : t ≤ r
    · simp only [startAt, if_pos hr, hα', Real.enorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_pow hΛ.le, ← mul_pow, ← ENNReal.ofReal_mul hΛ.le]
      gcongr
      exact Q218.alphac_bound M θ hM _ _
    · simp [startAt, hr]
  have hL2 : L2F (S.filt t) S.P M.T (startAt t α') := by
    refine ⟨hαp, ?_⟩
    have hb : ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P ≤
        ENNReal.ofReal (M.Λ₀ ^ 2) *
          ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
      calc ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
          ≤ ∫⁻ ω, ENNReal.ofReal (M.Λ₀ ^ 2) *
              ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
            refine lintegral_mono fun ω => ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono fun r => hpt _ _
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    exact lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ.1.2)
  obtain ⟨I, hI⟩ := ito_exists_filt S t M.T (startAt t α') hL2
    (fun s hs ω => by simp [startAt, not_le.2 hs])
  set K : ℝ := max (max Kz 0) M.Λ₀ with hK
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |α' r ω| ≤ K * |Z r ω| := fun r _ _ ω =>
    (Q218.alphac_bound M θ hM _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  obtain ⟨hQprob, hMint, hM0⟩ := girsanov_bmo_mean_zero S t M.T ht.le Z α' J I K hZK hαZ hJ hI
  -- the pathwise inequality
  set g : Ω → ℝ → ℝ := fun ω r => M.f θ r M.C₀ -
      (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω) with hg
  have hpath : ∀ᵐ ω ∂S.P, IntegrableOn (g ω) (Icc (t : ℝ) M.T) ∧
      (∀ r ∈ Icc (t : ℝ) M.T, 0 ≤ g ω r ∧
        g ω r = (M.f θ r M.C₀ - M.f θ r (η r.toNNReal ω)) + M.h θ r (M.Ih θ r (Z r.toNNReal ω)) ∧
        η r.toNNReal ω ≤ M.C₀) ∧
      M.Lbar θ t - (x + (J M.T ω - J t ω -
      ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω)) = ∫ r in Icc (t : ℝ) M.T, g ω r := by
    filter_upwards [hfin, Conv.energy_ae_fin hJ.1] with ω ⟨hint, hfwd⟩ hE
    have hmem : ∀ r ∈ Icc (t : ℝ) M.T, r ∈ Icc (0:ℝ) M.T := fun r hr =>
      ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2⟩
    have htr : ∀ r ∈ Icc (t : ℝ) M.T, t ≤ r.toNNReal := fun r hr => by
      rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hr.1
    have hrT : ∀ r ∈ Icc (t : ℝ) M.T, r.toNNReal ≤ M.T := fun r hr => by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    have hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (t : ℝ) M.T) :=
      (Conv.integrableOn_sq hJ.1.1 M.T (NNReal.coe_nonneg t) ω hE).congr_fun
        (fun r hr => by simp only [startAt, if_pos (htr r hr)]) measurableSet_Icc
    -- measurable versions of the paths
    have hzm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω :=
      Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => Z (min r.toNNReal M.T) ω)
        (Conv.prog_joint hZp M.T).measurable
    have hprod : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω *
        M.Ih θ (Q61h.clampT M ((min r.toNNReal M.T : ℝ≥0) : ℝ)) (Z (min r.toNNReal M.T) ω) :=
      hzm.mul ((Q61h.Ih_meas M θ hM).comp
        (((measurable_real_toNNReal.min measurable_const).coe_nnreal_real).prodMk hzm))
    have hZα : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * α' r.toNNReal ω) (Icc (t : ℝ) M.T) := by
      refine Integrable.mono' (hZ2.const_mul M.Λ₀) ?_ ?_
      · refine hprod.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
          (Eventually.of_forall fun r hr => ?_))
        simp only [hα', min_eq_left (hrT r hr)]
      · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
        have hb := Q218.alphac_bound M θ hM (r.toNNReal : ℝ) (Z r.toNNReal ω)
        simp only [hα', Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (Z r.toNNReal ω), sq_abs (Z r.toNNReal ω)]
    have hdiff : IntegrableOn (fun r => M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)
        (Icc (t : ℝ) M.T) := hint.sub hZα
    have hgi : IntegrableOn (g ω) (Icc (t : ℝ) M.T) :=
      (L34.intOn_fC₀ M θ hM (NNReal.coe_nonneg t) le_rfl).sub hdiff
    have hgv : ∀ r ∈ Icc (t : ℝ) M.T, 0 ≤ g ω r ∧
        g ω r = (M.f θ r M.C₀ - M.f θ r (η r.toNNReal ω)) + M.h θ r (M.Ih θ r (Z r.toNNReal ω)) ∧
        η r.toNNReal ω ≤ M.C₀ := by
      intro r hr
      have hr0 := hmem r hr
      have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0.1
      have hηr := (hηb r.toNNReal (htr r hr) (hrT r hr) ω).2
      have hfm : M.f θ r (η r.toNNReal ω) ≤ M.f θ r M.C₀ :=
        (L34.f_strictMonoOn M hM θ hr0).monotoneOn hηr (mem_Iic.2 le_rfl) hηr
      have hh := hM.h_nonneg θ r hr0 (M.Ih θ r (Z r.toNNReal ω))
      have heq : g ω r = (M.f θ r M.C₀ - M.f θ r (η r.toNNReal ω)) +
          M.h θ r (M.Ih θ r (Z r.toNNReal ω)) := by
        simp only [hg, Model.drift, Model.H, hα', hrr, Q61h.clampT_eq M hr0]
        ring
      exact ⟨by rw [heq]; linarith, heq, hηr⟩
    have hsplit : ∫ r in Icc (t : ℝ) M.T, M.drift θ η Z ω r =
        (∫ r in Icc (t : ℝ) M.T, (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)) +
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω := by
      rw [← integral_add hdiff hZα]; congr 1; funext r; ring
    have hf := hfwd
    simp only [Model.fwd] at hf
    refine ⟨hgi, hgv, ?_⟩
    rw [Q218.Lbar_eq_set M θ (by exact_mod_cast ht.le), hg,
      integral_sub (L34.intOn_fC₀ M θ hM (NNReal.coe_nonneg t) le_rfl) hdiff]
    linarith
  set Q := S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I M.T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) M.T, (α' r.toNNReal ω) ^ 2)) with hQ
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  have hdm : Measurable fun ω => ENNReal.ofReal (Real.exp
      (I M.T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) M.T, (α' r.toNNReal ω) ^ 2)) := by
    have h1 : Measurable (I M.T) := ((hI.2.1 M.T).mono ((S.filt t).le M.T)).measurable
    have h2 : Measurable (I t) := ((hI.2.1 t).mono ((S.filt t).le t)).measurable
    have h3 : Measurable fun ω => ∫ r in Icc (t : ℝ) M.T, (α' r.toNNReal ω) ^ 2 := by
      rw [show (fun ω => ∫ r in Icc (t : ℝ) M.T, (α' r.toNNReal ω) ^ 2) =
        fun ω => (∫⁻ r in Icc (t : ℝ) M.T, ‖α' r.toNNReal ω‖ₑ ^ 2).toReal from
        funext fun ω => K2h.int_eq_toReal (T := M.T) hαp le_rfl ω]
      exact (K2h.rem_meas (T := M.T) hαp le_rfl).ennreal_toReal
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((h1.sub h2).sub
      (measurable_const.mul h3)))
  have hPQ : S.P ≪ Q := withDensity_absolutelyContinuous' hdm.aemeasurable
    (Eventually.of_forall fun ω => by simp [Real.exp_pos])
  have := hQprob
  set D : Ω → ℝ := fun ω => M.Lbar θ t - (x + (J M.T ω - J t ω -
      ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω)) with hD
  have hDi : Integrable D Q := (integrable_const _).sub ((integrable_const x).add hMint)
  have hD0 : ∫ ω, D ω ∂Q = 0 := by
    have hDeq : D = fun ω => (M.Lbar θ t - x) - (J M.T ω - J t ω -
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω) := by
      funext ω; simp only [hD]; ring
    rw [hDeq, integral_sub (integrable_const _) hMint, hM0, integral_const]
    simp [hx]
  have hDnn : 0 ≤ᵐ[Q] D := hQP.ae_le (by
    filter_upwards [hpath] with ω ⟨hgi, hgv, hDe⟩
    show 0 ≤ D ω
    simp only [hD]
    rw [hDe]
    exact setIntegral_nonneg measurableSet_Icc fun r hr => (hgv r hr).1)
  have hDz : D =ᵐ[Q] 0 := (integral_eq_zero_iff_of_nonneg_ae hDnn hDi).1 hD0
  filter_upwards [hPQ.ae_le hDz, hpath] with ω hω ⟨hgi, hgv, hDe⟩
  have hint0 : ∫ r in Icc (t : ℝ) M.T, g ω r = 0 := by rw [← hDe]; exact hω
  have hgz := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => (hgv r hr).1)) hgi).1 hint0
  filter_upwards [hgz, ae_restrict_mem measurableSet_Icc] with r hr0 hr
  obtain ⟨_, heq, hηr⟩ := hgv r hr
  have hr' : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2⟩
  have hfm : M.f θ r (η r.toNNReal ω) ≤ M.f θ r M.C₀ :=
    (L34.f_strictMonoOn M hM θ hr').monotoneOn hηr (mem_Iic.2 le_rfl) hηr
  have hh := hM.h_nonneg θ r hr' (M.Ih θ r (Z r.toNNReal ω))
  have hz : g ω r = 0 := hr0
  rw [heq] at hz
  have hfe : M.f θ r (η r.toNNReal ω) = M.f θ r M.C₀ := by linarith
  have hhe : M.h θ r (M.Ih θ r (Z r.toNNReal ω)) = 0 := by linarith
  refine ⟨(L34.f_strictMonoOn M hM θ hr').injOn hηr (mem_Iic.2 le_rfl) hfe, ?_⟩
  have hlow := L25.h_lower M θ hM hr' (M.Ih θ r (Z r.toNNReal ω))
  have hΛ := L34.Λ₀_pos M hM
  have hI0 : M.Ih θ r (Z r.toNNReal ω) = 0 := by
    rw [hhe] at hlow
    have : (M.Ih θ r (Z r.toNNReal ω)) ^ 2 ≤ 0 := by
      have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * M.Λ₀)).1 hlow
      linarith
    nlinarith [sq_nonneg (M.Ih θ r (Z r.toNNReal ω))]
  have := L25.dh_Ih M θ hM hr' (Z r.toNNReal ω)
  rw [hI0, L34.dh_zero M hM θ hr'] at this
  exact this.symm

end Q44
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false

namespace LB

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma fC_meas (hM : M.A22) (θ : Θ) : Measurable (fun s => M.f θ s M.C₀) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma fC_bounds (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) :
    -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) := by
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  refine ⟨h2, ?_⟩
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma fC_ii (hM : M.A22) (θ : Θ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    IntervalIntegrable (fun s => M.f θ s M.C₀) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (fC_meas M hM θ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have := fC_bounds M hM θ ⟨le_trans ha hr.1, le_trans hr.2 hb⟩
  have hp : 0 < 1 / M.Λ₀ := by have := Λ_pos M hM; positivity
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

lemma Lbar_sub (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    M.Lbar θ t - M.Lbar θ s = -∫ r in s..t, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [← intervalIntegral.integral_add_adjacent_intervals (fC_ii M hM θ hs hst ht)
    (fC_ii M hM θ (le_trans hs hst) ht le_rfl)]
  ring

theorem Lbar_bilip (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    (t - s) / M.Λ₀ ≤ M.Lbar θ t - M.Lbar θ s ∧ M.Lbar θ t - M.Lbar θ s ≤ M.Λ₀ * (t - s) := by
  rw [Lbar_sub M hM θ hs hst ht]
  have hi := fC_ii M hM θ hs hst ht
  have hb : ∀ r ∈ Icc s t, -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) :=
    fun r hr => fC_bounds M hM θ ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have up : (∫ r in s..t, M.f θ r M.C₀) ≤ ∫ r in s..t, -(1 / M.Λ₀) :=
    intervalIntegral.integral_mono_on hst hi intervalIntegrable_const fun r hr => (hb r hr).2
  have lo : (∫ r in s..t, -M.Λ₀) ≤ ∫ r in s..t, M.f θ r M.C₀ :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hi fun r hr => (hb r hr).1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at up lo
  constructor
  · have : (t - s) / M.Λ₀ = (t - s) * (1 / M.Λ₀) := by ring
    linarith
  · linarith

end LB
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
namespace LG

variable {Θ : Type} (M : Model Θ)

theorem gap (h31 : M.A31) (θ : Θ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) M.T) :
    M.Lund θ t + 1 / M.Λ₀ ≤ M.Lbar θ t := by
  have h1 := (h31.a27.R_bounds θ t ht).2
  have h2 := h31.c_ge θ t ht
  unfold Model.Lund
  linarith

theorem gap_D (hΛ : 0 < M.Λ₀) (h31 : M.A31) (θ : Θ) {t : ℝ} (h0 : 0 ≤ t) (hT : t < M.T) :
    M.Lund θ t + 1 / M.Λ₀ ≤ M.Lbar θ t ∧ (t, M.Lbar θ t) ∈ M.D θ := by
  have g := gap M h31 θ ⟨h0, hT.le⟩
  have : 0 < 1 / M.Λ₀ := by positivity
  exact ⟨g, h0, hT, by linarith, le_rfl⟩

end LG
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q44b

/-- An Itô integral of an integrand that vanishes `dt ⊗ dP`-a.e. on `[0, T]` is an Itô integral
of the zero integrand. -/
lemma ito_of_ae_zero {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J)
    (h0 : ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)), H r.toNNReal ω = 0) :
    IsItoIntegral 𝓕 P T W (fun _ _ => 0) J := by
  obtain ⟨_, hA, Hs, h1, h2⟩ := hJ
  refine ⟨(ito_zero (𝓕 := 𝓕) (P := P) (T := T) (W := W)).1, hA, Hs, ?_, h2⟩
  refine h1.congr fun m => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with ω hω
  refine lintegral_congr_ae ?_
  filter_upwards [hω] with r hr
  simp [hr]

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma toNN_mem {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : ((r.toNNReal : ℝ≥0) : ℝ) ∈ Icc (0:ℝ) M.T := by
  rw [Real.coe_toNNReal _ hr.1]; exact hr

/-- Every value recorded in `valSetWith g θ t L̄^θ_t` equals `−C₀ (T − t)`. -/
theorem val_at_Lbar (hM : M.A22) (h31 : M.A31) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (t : ℝ≥0) (ht : t < M.T) (v : ℝ)
    (hv : v ∈ M.valSetWith S g θ t (M.Lbar θ t)) : v = -M.C₀ * ((M.T : ℝ) - t) := by
  classical
  obtain ⟨η, Z, J, I, hA, hI, _, _, rfl⟩ := hv
  have hae := Q44.at_Lbar M θ hM S t _ ht η Z ⟨J, hA⟩ rfl
  obtain ⟨_, _, ⟨hJ, hJc⟩, hfin⟩ := hA
  have hΛ := L34.Λ₀_pos M hM
  have := S.isProb
  -- the integrands vanish a.e. on `[0, T]`
  have hZ0 : ∀ᵐ ω ∂S.P, ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) M.T)),
      startAt t Z r.toNNReal ω = 0 := by
    filter_upwards [hae] with ω hω
    rw [ae_restrict_iff' measurableSet_Icc] at hω ⊢
    filter_upwards [hω] with r hr hr0
    by_cases htr : t ≤ r.toNNReal
    · have hmem : r ∈ Icc (t : ℝ) M.T := ⟨(Real.le_toNNReal_iff_coe_le hr0.1).1 htr, hr0.2⟩
      simp [startAt, htr, (hr hmem).2]
    · simp [startAt, htr]
  have hα0 : ∀ᵐ ω ∂S.P, ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) M.T)),
      startAt t (M.alpha (fun _ _ => θ) Z) r.toNNReal ω = 0 := by
    filter_upwards [hae] with ω hω
    rw [ae_restrict_iff' measurableSet_Icc] at hω ⊢
    filter_upwards [hω] with r hr hr0
    by_cases htr : t ≤ r.toNNReal
    · have hmem : r ∈ Icc (t : ℝ) M.T := ⟨(Real.le_toNNReal_iff_coe_le hr0.1).1 htr, hr0.2⟩
      simp only [startAt, htr, if_true, Model.alpha, (hr hmem).2]
      exact L34.Ih_zero M hM θ (toNN_mem M hr0)
    · simp [startAt, htr]
  -- `J` vanishes on `[t, T]`
  have hJ0 := itoIntegral_zero_ae S t M.T J (ito_of_ae_zero hJ hZ0) hJc
  -- `I_u = 0` a.s. for `u ≤ T`
  have hI' := ito_of_ae_zero hI hα0
  have hI0 : ∀ u : ℝ≥0, u ≤ M.T → ∀ᵐ ω ∂S.P, I u ω = 0 := by
    intro u hu
    have hle := Conv.ito_iso_diff_u S hI' (ito_zero (W := S.B)) hu
    simp only [sub_self, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      lintegral_const, zero_mul, nonpos_iff_eq_zero, sub_zero] at hle
    have hIm : Measurable (I u) := ((hI.2.1 u).mono ((S.filt t).le u)).measurable
    have := (lintegral_eq_zero_iff (hIm.enorm.pow_const 2)).1 hle
    filter_upwards [this] with ω hω
    simpa using hω
  -- the Girsanov measure is `ℙ`
  have hQ : M.girsanov S t (M.alpha (fun _ _ => θ) Z) I = S.P := by
    unfold Model.girsanov
    conv_rhs => rw [← withDensity_one (μ := S.P)]
    refine withDensity_congr_ae ?_
    filter_upwards [hI0 M.T le_rfl, hI0 t ht.le, hae] with ω h1 h2 hω
    have hsq : ∫ r in Icc (t : ℝ) M.T, (M.alpha (fun _ _ => θ) Z r.toNNReal ω) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hω' := hω
      rw [ae_restrict_iff' measurableSet_Icc] at hω'
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hω'] with r hr hmem
      have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg t).trans hmem.1, hmem.2⟩
      simp only [Model.alpha, (hr hmem).2, Pi.zero_apply]
      rw [L34.Ih_zero M hM θ (toNN_mem M hr0)]; simp
    simp [h1, h2, hsq]
  rw [hQ]
  -- pathwise value
  have hpath : ∀ᵐ ω ∂S.P,
      ((∫ r in Icc (t : ℝ) (M.hitTime θ t (M.Lbar θ t) η Z J ω),
          (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
        + (if M.hitTime θ t (M.Lbar θ t) η Z J ω < M.T then g (M.hitTime θ t (M.Lbar θ t) η Z J ω)
          else 0)) = -M.C₀ * ((M.T : ℝ) - t) := by
    filter_upwards [hJ0, hae] with ω hJω hω
    have hω' := (ae_restrict_iff' measurableSet_Icc).1 hω
    -- the forward process sits on the upper barrier
    have hfwd : ∀ j : ℝ≥0, t ≤ j → j ≤ M.T → M.fwd θ t (M.Lbar θ t) η Z J j ω = M.Lbar θ j := by
      intro j htj hjT
      have hdr : ∫ r in Icc (t : ℝ) j, M.drift θ η Z ω r = ∫ r in Icc (t : ℝ) j, M.f θ r M.C₀ := by
        refine setIntegral_congr_ae measurableSet_Icc ?_
        filter_upwards [hω'] with r hr hmem
        have hmem' : r ∈ Icc (t : ℝ) M.T := ⟨hmem.1, hmem.2.trans (by exact_mod_cast hjT)⟩
        have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg t).trans hmem'.1, hmem'.2⟩
        simp only [Model.drift, (hr hmem').1, (hr hmem').2, L34.H_zero M hM θ hr0, add_zero]
      have hsub := LB.Lbar_sub M hM θ (NNReal.coe_nonneg t) (s := (t : ℝ)) (t := (j : ℝ))
        (by exact_mod_cast htj) (by exact_mod_cast hjT)
      rw [intervalIntegral.integral_of_le (by exact_mod_cast htj),
        ← integral_Icc_eq_integral_Ioc] at hsub
      simp only [Model.fwd, hJω j htj hjT, hJω t le_rfl ht.le, hdr]
      linarith
    have hhit : M.hitTime θ t (M.Lbar θ t) η Z J ω = M.T := by
      unfold Model.hitTime
      rw [hittingBtwn_eq_end_iff]
      rintro ⟨j, hj, hjs⟩
      exfalso
      simp only [mem_Iic] at hjs
      rw [hfwd j hj.1 hj.2] at hjs
      have hj0 : (j : ℝ) ∈ Icc (0:ℝ) M.T := ⟨NNReal.coe_nonneg j, by exact_mod_cast hj.2⟩
      have := LG.gap M h31 θ hj0
      have : 0 < 1 / M.Λ₀ := by positivity
      linarith
    rw [hhit, if_neg (lt_irrefl _), add_zero]
    have hcongr : ∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω) =
        ∫ r in Icc (t : ℝ) M.T, (-M.C₀) := by
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [hω'] with r hr hmem
      have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg t).trans hmem.1, hmem.2⟩
      rw [(hr hmem).1, (hr hmem).2, L34.Ih_zero M hM θ hr0]; ring
    rw [hcongr, setIntegral_const, Real.volume_real_Icc_of_le (by exact_mod_cast ht.le)]
    simp only [smul_eq_mul]; ring
  rw [integral_congr_ae hpath, integral_const]
  simp
end Q44b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q44d

section Stoch
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma prog_det' (𝓕 : Filtration ℝ≥0 mΩ) (g : ℝ → ℝ) (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => g s) := by
  intro i
  exact ((hg.comp (measurable_coe_nnreal_real.comp measurable_subtype_coe)).comp
    measurable_fst).stronglyMeasurable

/-- The zero simple integrand on `[0, T]`. -/
noncomputable def zeroSI' (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    SimpleIntegrand 𝓕 P T where
  r := 1
  t := ![0, T]
  mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start := by simp
  finish := by simp
  ξ := fun _ _ => 0
  meas := fun _ => stronglyMeasurable_const
  sq := fun _ => by simp

lemma ito_zero' (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) : IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨isStronglyProgressive_const 𝓕 (0:ℝ), by simp⟩, stronglyAdapted_const 𝓕 (0:ℝ),
    fun _ => zeroSI' 𝓕 P T, ?_, ?_⟩
  · simp [SimpleIntegrand.eval, zeroSI']
  · intro u _
    simp [SimpleIntegrand.integral, zeroSI']

/-- An `L²_𝔽` integrand vanishing `dt ⊗ dP`-a.e. on `[0, T]` has the Itô integrals of `0`. -/
lemma ito_of_ae_zero' {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W (fun _ _ => 0) J)
    (hH : L2F 𝓕 P T H)
    (h0 : ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)), H r.toNNReal ω = 0) :
    IsItoIntegral 𝓕 P T W H J := by
  obtain ⟨_, hA, Hs, h1, h2⟩ := hJ
  refine ⟨hH, hA, Hs, ?_, h2⟩
  refine h1.congr fun m => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with ω hω
  refine lintegral_congr_ae ?_
  filter_upwards [hω] with r hr
  simp [hr]

end Stoch

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Proposition 4.4, first boundary condition, for every new-hire value `g`:
`sup_{(η,Z)} E^{θ,Z}[∫_t^τ (I^h − η) ds + g(τ) 1_{τ<T}] = −C₀ (T − t)` at `x = L̄^θ_t`, provided the
effort `s ↦ I^h(θ; s, 0)` of the zero sensitivity is Borel on the whole time axis. -/
theorem uWith_at_Lbar (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (g : ℝ → ℝ) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t < M.T) :
    M.uWith S g θ t (M.Lbar θ t) = -M.C₀ * ((M.T : ℝ) - t) := by
  have hA22 := hM.a22
  have h31 := hM.a31
  have := S.isProb
  have hΛ := L34.Λ₀_pos M hA22
  set u : ℝ≥0 := t.toNNReal with hu
  have hut : (u : ℝ) = t := Real.coe_toNNReal t ht0
  have huT : u < M.T := by rw [← NNReal.coe_lt_coe, hut]; exact htT
  have hC0 := hA22.C₀_pos
  -- the effort of the zero sensitivity vanishes on `[0, T]`
  have hα0 : ∀ r : ℝ, r ∈ Icc (0:ℝ) M.T → ∀ ω : Ω,
      startAt u (M.alpha (fun _ _ => θ) (fun _ _ => (0:ℝ))) r.toNNReal ω = 0 := by
    intro r hr ω
    simp only [startAt, Model.alpha]
    split_ifs
    · exact L34.Ih_zero M hA22 θ (Q44b.toNN_mem M hr)
    · rfl
  have hαform : startAt u (M.alpha (fun _ _ => θ) (fun _ _ => (0:ℝ))) =
      fun (s : ℝ≥0) (_ : Ω) => (fun r : ℝ => if (u : ℝ) ≤ r then M.Ih θ r 0 else 0) (s : ℝ) := by
    funext s ω
    simp only [startAt, Model.alpha, NNReal.coe_le_coe]
  have hL2 : L2F (S.filt u) S.P M.T (startAt u (M.alpha (fun _ _ => θ) (fun _ _ => (0:ℝ)))) := by
    refine ⟨?_, ?_⟩
    · rw [hαform]
      exact prog_det' _ _ (Measurable.ite measurableSet_Ici hIh measurable_const)
    · have : ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T,
          ‖startAt u (M.alpha (fun _ _ => θ) (fun _ _ => (0:ℝ))) s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
            = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω => ?_)
        refine setLIntegral_eq_zero measurableSet_Icc ?_
        intro r hr
        simp [hα0 r hr ω]
      rw [this]; exact ENNReal.zero_lt_top
  have hI : IsItoIntegral (S.filt u) S.P M.T S.B
      (startAt u (M.alpha (fun _ _ => θ) (fun _ _ => (0:ℝ)))) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) :=
    ito_of_ae_zero' (ito_zero' _ _ _ _) hL2
      (Eventually.of_forall fun ω => (ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => hα0 r hr ω))
  have hJ : IsItoIntegral (S.filt u) S.P M.T S.B (startAt u (fun _ _ => (0:ℝ)))
      (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) := by
    have : startAt u (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) = fun _ _ => 0 := by
      funext s ω; simp [startAt]
    rw [this]; exact ito_zero' _ _ _ _
  -- the drift equals `f(θ; r, C₀)` on `[0, T]`
  have hdrift : ∀ ω : Ω, ∀ r ∈ Icc (0:ℝ) M.T,
      M.drift θ (fun (_ : ℝ≥0) (_ : Ω) => M.C₀) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) ω r = M.f θ r M.C₀ := by
    intro ω r hr
    simp only [Model.drift, L34.H_zero M hA22 θ hr, add_zero]
  have hfwd : ∀ ω : Ω, ∀ j : ℝ≥0, u ≤ j → j ≤ M.T →
      M.fwd θ u (M.Lbar θ t) (fun (_ : ℝ≥0) (_ : Ω) => M.C₀) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) j ω = M.Lbar θ j := by
    intro ω j huj hjT
    have hdr : ∫ r in Icc (u : ℝ) j, M.drift θ (fun (_ : ℝ≥0) (_ : Ω) => M.C₀) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) ω r =
        ∫ r in Icc (u : ℝ) j, M.f θ r M.C₀ := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => hdrift ω r ?_
      exact ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2.trans (by exact_mod_cast hjT)⟩
    have hsub := LB.Lbar_sub M hA22 θ (NNReal.coe_nonneg u) (s := (u : ℝ)) (t := (j : ℝ))
      (by exact_mod_cast huj) (by exact_mod_cast hjT)
    rw [intervalIntegral.integral_of_le (by exact_mod_cast huj),
      ← integral_Icc_eq_integral_Ioc] at hsub
    simp only [Model.fwd, hdr, sub_self, add_zero]
    rw [← hut]; linarith
  have hhit : ∀ ω : Ω, M.hitTime θ u (M.Lbar θ t) (fun (_ : ℝ≥0) (_ : Ω) => M.C₀) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))
      (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) ω = M.T := by
    intro ω
    unfold Model.hitTime
    rw [hittingBtwn_eq_end_iff]
    rintro ⟨j, hj, hjs⟩
    simp only [mem_Iic] at hjs
    rw [hfwd ω j hj.1 hj.2] at hjs
    have hj0 : (j : ℝ) ∈ Icc (0:ℝ) M.T := ⟨NNReal.coe_nonneg j, by exact_mod_cast hj.2⟩
    have := LG.gap M h31 θ hj0
    have : 0 < 1 / M.Λ₀ := by positivity
    linarith
  -- the Girsanov measure is `ℙ`
  have hQ : M.girsanov S u (M.alpha (fun _ _ => θ) (fun _ _ => (0:ℝ))) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) = S.P := by
    unfold Model.girsanov
    conv_rhs => rw [← withDensity_one (μ := S.P)]
    congr 1
    funext ω
    have hsq : ∫ r in Icc (u : ℝ) M.T,
        (M.alpha (fun _ _ => θ) (fun _ _ => (0:ℝ)) r.toNNReal ω) ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
      simp only [Model.alpha]
      rw [L34.Ih_zero M hA22 θ (Q44b.toNN_mem M hr0)]; simp
    simp [hsq]
  -- the pathwise reward
  set c : ℝ := -M.C₀ * ((M.T : ℝ) - u) with hc
  have hrun : ∫ r in Icc (u : ℝ) M.T, (M.Ih θ r 0 - M.C₀) = c := by
    have : ∫ r in Icc (u : ℝ) M.T, (M.Ih θ r 0 - M.C₀) = ∫ r in Icc (u : ℝ) M.T, (-M.C₀) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
      simp only [L34.Ih_zero M hA22 θ hr0]; ring
    rw [this, setIntegral_const, Real.volume_real_Icc_of_le (by exact_mod_cast huT.le),
      smul_eq_mul, hc]; ring
  have hF : ∀ ω : Ω,
      ((∫ r in Icc (u : ℝ) (M.hitTime θ u (M.Lbar θ t) (fun (_ : ℝ≥0) (_ : Ω) => M.C₀) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))
          (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) ω),
          (M.Ih θ r ((fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) -
            (fun (_ : ℝ≥0) (_ : Ω) => M.C₀) r.toNNReal ω))
        + (if M.hitTime θ u (M.Lbar θ t) (fun (_ : ℝ≥0) (_ : Ω) => M.C₀) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) ω < M.T
          then g (M.hitTime θ u (M.Lbar θ t) (fun (_ : ℝ≥0) (_ : Ω) => M.C₀) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))
            (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) ω) else 0)) = c := by
    intro ω
    rw [hhit ω, if_neg (lt_irrefl _), add_zero]
    exact hrun
  have hmem : c ∈ M.valSetWith S g θ u (M.Lbar θ t) := by
    refine ⟨fun (_ : ℝ≥0) (_ : Ω) => M.C₀, fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ), fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ), fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ), ?_, hI, ?_, ?_, ?_⟩
    · refine ⟨⟨isStronglyProgressive_const _ M.C₀, M.C₀, fun s _ _ ω => ⟨by linarith, le_rfl⟩⟩,
        ⟨isStronglyProgressive_const _ (0:ℝ), 0, fun s _ _ A _ => by simp⟩,
        ⟨hJ, Eventually.of_forall fun ω => continuousOn_const⟩,
        Eventually.of_forall fun ω => ⟨?_, ?_⟩⟩
      · have huT' : (u : ℝ) ≤ M.T := by exact_mod_cast huT.le
        have hi := LB.fC_ii M hA22 θ (NNReal.coe_nonneg u) huT' le_rfl
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le huT'] at hi
        refine hi.congr_fun (fun r hr => (hdrift ω r ?_).symm) measurableSet_Icc
        exact ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
      · rw [hfwd ω M.T huT.le le_rfl]
        unfold Model.Lbar
        simp
    · refine Eventually.of_forall fun ω => ?_
      have : IntegrableOn (fun _ : ℝ => -M.C₀) (Icc (u : ℝ) M.T) :=
        integrableOn_const measure_Icc_lt_top.ne
      refine this.congr_fun (fun r hr => ?_) measurableSet_Icc
      have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
      simp only [L34.Ih_zero M hA22 θ hr0]; ring
    · rw [hQ]
      simp only [hF]
      exact integrable_const _
    · rw [hQ]
      simp only [hF, integral_const, probReal_univ, smul_eq_mul, one_mul]
  -- every recorded value equals `c`
  have hall : ∀ v ∈ M.valSetWith S g θ u (M.Lbar θ t), v = c := by
    intro v hv
    have hv' : v ∈ M.valSetWith S g θ u (M.Lbar θ u) := by rw [hut]; exact hv
    rw [Q44b.val_at_Lbar M θ hA22 h31 S g u huT v hv']
  have hset : M.valSetWith S g θ u (M.Lbar θ t) = {c} :=
    (Set.eq_singleton_iff_unique_mem).2 ⟨hmem, hall⟩
  show sSup (M.valSetWith S g θ t.toNNReal (M.Lbar θ t)) = _
  rw [← hu, hset, csSup_singleton, hc, hut]

/-- Proposition 4.4, first boundary condition (4.4): `u₁(θ; t, L̄^θ_t) = −C₀ (T − t)` for `t ∈ [0, T)`. -/
theorem u1_at_Lbar (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T) :
    M.u1 S θ t (M.Lbar θ t) = -M.C₀ * ((M.T : ℝ) - t) :=
  uWith_at_Lbar M θ hM S hIh (M.u0bar S) t ht0 htT

/-- Proposition 4.4 (first line of (4.4)) and its analogue for `u_n` (Theorem 5.1). -/
theorem prop_4_4_Lbar (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T) :
    M.u1 S θ t (M.Lbar θ t) = -M.C₀ * ((M.T : ℝ) - t) ∧
      ∀ n : ℕ, M.uN S n θ t (M.Lbar θ t) = -M.C₀ * ((M.T : ℝ) - t) :=
  ⟨u1_at_Lbar M θ hM S hIh t ht0 htT,
    fun n => uWith_at_Lbar M θ hM S hIh (M.ubarN S (n - 1)) t ht0 htT⟩

end Q44d
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T) :
    M.u1 S θ t (M.Lbar θ t) = -M.C₀ * ((M.T : ℝ) - t) ∧
      ∀ n : ℕ, M.uN S n θ t (M.Lbar θ t) = -M.C₀ * ((M.T : ℝ) - t) :=
  DynPrincipalAgent.HJB.Q44d.prop_4_4_Lbar M θ hM S hIh t ht0 htT
