-- Prove2me | solution 1 for DynPrincipalAgent.HJB.exp_bmo_unit_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:12:30.388554+00:00
-- url     : https://prove2.me/submissions/35f572aa-6de2-44d5-895f-fb7d4f8f2d72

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
import Theorems.hex_07.hex_70.Thm_DynPrincipalAgent_HJB_exp_qv_bounded_unit_mean
import Theorems.hex_a8.hex_7b.Thm_DynPrincipalAgent_HJB_ito_stopped_grid
import Theorems.hex_d9.hex_82.Thm_DynPrincipalAgent_HJB_ito_stopped_exists
import Theorems.hex_45.hex_e6.Thm_DynPrincipalAgent_HJB_unit_mean_of_approx
import Theorems.hex_3c.hex_6c.Thm_DynPrincipalAgent_HJB_exp_bmo_jensen_stopped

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



open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace Grid

/-- The uniform grid `t = p₀ < p₁ < ⋯ < p_N = T`. -/
noncomputable def gp (t T : ℝ≥0) (N j : ℕ) : ℝ≥0 := t + (T - t) * ((j : ℝ≥0) / N)

variable {t T : ℝ≥0} {N : ℕ}

lemma gp_coe (htT : t ≤ T) (j : ℕ) :
    (gp t T N j : ℝ) = t + ((T : ℝ) - t) * ((j : ℝ) / N) := by
  simp [gp, NNReal.coe_sub htT]

lemma gp_zero : gp t T N 0 = t := by simp [gp]

lemma gp_last (hN : N ≠ 0) (htT : t ≤ T) : gp t T N N = T := by
  rw [gp, div_self (show (N : ℝ≥0) ≠ 0 by exact_mod_cast hN), mul_one, add_tsub_cancel_of_le htT]

lemma le_gp (j : ℕ) : t ≤ gp t T N j := le_self_add

lemma gp_mono (htT : t ≤ T) : Monotone (gp t T N) := by
  intro j k h
  rw [← NNReal.coe_le_coe, gp_coe htT, gp_coe htT]
  have : (T : ℝ) - t ≥ 0 := sub_nonneg.2 (by exact_mod_cast htT)
  gcongr

lemma gp_strictMono (htT : t < T) (hN : N ≠ 0) : StrictMono (gp t T N) := by
  intro j k h
  rw [← NNReal.coe_lt_coe, gp_coe htT.le, gp_coe htT.le]
  have h1 : (T : ℝ) - t > 0 := sub_pos.2 (by exact_mod_cast htT)
  have h2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h3 : (j : ℝ) / N < k / N := div_lt_div_of_pos_right (by exact_mod_cast h) h2
  nlinarith

lemma gp_le (htT : t ≤ T) {j : ℕ} (hj : j ≤ N) : gp t T N j ≤ T := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; have : j = 0 := by omega
    subst this; simpa [gp_zero] using htT
  · calc gp t T N j ≤ gp t T N N := gp_mono htT hj
      _ = T := gp_last h.ne' htT

lemma gp_succ (htT : t ≤ T) (j : ℕ) :
    (gp t T N (j + 1) : ℝ) = gp t T N j + ((T : ℝ) - t) / N := by
  rw [gp_coe htT, gp_coe htT]; push_cast; ring

/-- A downward closed subset of `range N` is an initial segment. -/
lemma filter_range_eq {P : ℕ → Prop} [DecidablePred P] (hP : ∀ j k, j ≤ k → P k → P j) :
    ∀ N : ℕ, (Finset.range N).filter P = Finset.range ((Finset.range N).filter P).card := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hN : P N
    · have hall : (Finset.range N).filter P = Finset.range N := by
        rw [Finset.filter_eq_self]
        intro j hj
        exact hP j N (le_of_lt (Finset.mem_range.1 hj)) hN
      rw [if_pos hN, hall, Finset.card_insert_of_notMem (by simp), Finset.card_range,
        Finset.range_add_one]
    · rw [if_neg hN]; exact ih

lemma lt_card_iff {P : ℕ → Prop} [DecidablePred P] (hP : ∀ j k, j ≤ k → P k → P j) (N j : ℕ) :
    j < ((Finset.range N).filter P).card ↔ j < N ∧ P j := by
  rw [← Finset.mem_range, ← filter_range_eq hP N, Finset.mem_filter, Finset.mem_range]

lemma card_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ((Finset.range N).filter P).card ≤ N :=
  le_trans (Finset.card_filter_le _ _) (by simp)

/-- Telescoping along an initial segment. -/
lemma sum_tele (x : ℕ → ℝ) {K N : ℕ} (hK : K ≤ N) :
    ∑ j ∈ Finset.range N, (if j < K then x (j + 1) - x j else 0) = x K - x 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have : (Finset.range N).filter (fun j => j < K) = Finset.range K := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.sum_range_sub]

section Stop

variable {Ω : Type} (q : ℝ≥0 → Ω → ℝ≥0∞) (n : ℝ≥0∞) (t T : ℝ≥0) (N : ℕ)

open Classical in
/-- Number of grid points before the energy first exceeds `n`. -/
noncomputable def cnt (ω : Ω) : ℕ :=
  ((Finset.range N).filter (fun j => q (gp t T N j) ω ≤ n)).card

/-- The grid stopping time. -/
noncomputable def tau (ω : Ω) : ℝ≥0 := gp t T N (cnt q n t T N ω)

variable {q n t T N}

lemma cnt_spec (hq : ∀ ω, Monotone (q · ω)) (htT : t ≤ T) (ω : Ω) (j : ℕ) :
    j < cnt q n t T N ω ↔ j < N ∧ q (gp t T N j) ω ≤ n := by
  classical
  unfold cnt
  convert lt_card_iff (P := fun j => q (gp t T N j) ω ≤ n)
    (fun j k hjk hk => le_trans (hq ω (gp_mono htT hjk)) hk) N j

lemma cnt_le (ω : Ω) : cnt q n t T N ω ≤ N := by
  classical
  unfold cnt; exact card_le _ N

lemma tau_le (htT : t ≤ T) (ω : Ω) : tau q n t T N ω ≤ T := gp_le htT (cnt_le ω)

lemma le_tau (ω : Ω) : t ≤ tau q n t T N ω := le_gp _

/-- On `(t, T]`, the sum of the grid cuts is the indicator of `r ≤ τ`. -/
lemma sum_cells (hq : ∀ ω, Monotone (q · ω)) (htT : t < T) (hN : N ≠ 0) (ω : Ω) {r : ℝ≥0}
    (hr1 : t < r) (hr2 : r ≤ T) (g : ℝ) :
    ∑ j ∈ Finset.range N, (if gp t T N j < r ∧ r ≤ gp t T N (j + 1) then
      (if q (gp t T N j) ω ≤ n then g else 0) else 0) =
      if r ≤ tau q n t T N ω then g else 0 := by
  classical
  have hsm := gp_strictMono htT hN (t := t) (T := T)
  -- the cell containing `r`
  set F := (Finset.range (N + 1)).filter (fun j => gp t T N j < r) with hF
  have hFne : F.Nonempty := ⟨0, by simp [hF, gp_zero, hr1]⟩
  set j₀ := F.max' hFne with hj₀
  have hj₀F : j₀ ∈ F := F.max'_mem hFne
  have hj₀lt : gp t T N j₀ < r := (Finset.mem_filter.1 hj₀F).2
  have hj₀N : j₀ < N := by
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hj₀F).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
    · exact h
    · exfalso; rw [h, gp_last hN htT.le] at hj₀lt; exact absurd hr2 (not_le.2 hj₀lt)
  have hj₀le : r ≤ gp t T N (j₀ + 1) := by
    by_contra h
    have hmem : j₀ + 1 ∈ F := Finset.mem_filter.2 ⟨by simp; omega, not_le.1 h⟩
    have := F.le_max' _ hmem
    omega
  have hcell : ∀ j, (gp t T N j < r ∧ r ≤ gp t T N (j + 1)) ↔ j = j₀ := by
    intro j
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy j j₀ with h | h | h
      · exfalso
        have : gp t T N (j + 1) ≤ gp t T N j₀ := hsm.monotone (by omega)
        exact absurd (lt_of_le_of_lt (h2.trans this) hj₀lt) (lt_irrefl _)
      · exact h
      · exfalso
        have : gp t T N (j₀ + 1) ≤ gp t T N j := hsm.monotone (by omega)
        exact absurd (lt_of_le_of_lt (hj₀le.trans this) h1) (lt_irrefl _)
    · rintro rfl; exact ⟨hj₀lt, hj₀le⟩
  rw [Finset.sum_eq_single j₀]
  · rw [if_pos ⟨hj₀lt, hj₀le⟩]
    have key : q (gp t T N j₀) ω ≤ n ↔ r ≤ tau q n t T N ω := by
      rw [show (q (gp t T N j₀) ω ≤ n) ↔ (j₀ < N ∧ q (gp t T N j₀) ω ≤ n) from
        ⟨fun h => ⟨hj₀N, h⟩, fun h => h.2⟩, ← cnt_spec hq htT.le ω j₀]
      constructor
      · intro h
        exact hj₀le.trans (hsm.monotone (by omega))
      · intro h
        exact hsm.lt_iff_lt.1 (lt_of_lt_of_le hj₀lt h)
    by_cases h : q (gp t T N j₀) ω ≤ n
    · rw [if_pos h, if_pos (key.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]
  · intro j _ hj
    rw [if_neg (fun h => hj ((hcell j).1 h))]
  · intro h; exact absurd (Finset.mem_range.2 hj₀N) h

/-- As the grid is refined, `r ≤ τ_N` becomes equivalent to `q(r) ≤ n`. -/
lemma tau_conv (hq : ∀ ω, Monotone (q · ω)) (htT : t < T) (ω : Ω) {r : ℝ≥0}
    (hr1 : t < r) (hr2 : r ≤ T) (hlc : n < q r ω → ∃ s < r, n < q s ω) :
    ∀ᶠ N in atTop, (r ≤ tau q n t T N ω ↔ q r ω ≤ n) := by
  by_cases hqr : q r ω ≤ n
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    simp only [hqr, iff_true]
    by_contra h
    push_neg at h
    have hK := cnt_le (q := q) (n := n) (t := t) (T := T) (N := N) ω
    have hKN : cnt q n t T N ω < N := by
      rcases lt_or_eq_of_le hK with h' | h'
      · exact h'
      · exfalso
        simp only [tau, h', gp_last (show N ≠ 0 by omega) htT.le] at h
        exact absurd hr2 (not_le.2 h)
    have := (cnt_spec hq htT.le ω (cnt q n t T N ω)).2 ⟨hKN, le_trans (hq ω (le_of_lt h)) hqr⟩
    exact lt_irrefl _ this
  · obtain ⟨s, hsr, hs⟩ := hlc (not_le.1 hqr)
    have hpos : (0 : ℝ) < r - s := sub_pos.2 (by exact_mod_cast hsr)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((T : ℝ) - t) / (r - s))
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    simp only [hqr, iff_false, not_le]
    have hN1 : N ≠ 0 := by have := le_trans (le_max_right N₀ 1) hN; omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN1
    have hmesh : ((T : ℝ) - t) / N < r - s := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hpos] at hN₀
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left N₀ 1) hN
      nlinarith
    by_contra h
    push_neg at h
    set K := cnt q n t T N ω with hK
    rcases Nat.eq_zero_or_pos K with hK0 | hK0
    · simp only [tau, ← hK, hK0, gp_zero] at h
      exact absurd hr1 (not_lt.2 h)
    · have hprev := (cnt_spec (n := n) (N := N) hq htT.le ω (K - 1)).1 (by rw [← hK]; omega)
      have hgp : (gp t T N (K - 1) : ℝ) = gp t T N K - ((T : ℝ) - t) / N := by
        have := gp_succ (N := N) htT.le (K - 1)
        rw [Nat.sub_add_cancel hK0] at this
        linarith
      have hle : (r : ℝ) ≤ gp t T N K := by exact_mod_cast h
      have hsp : s ≤ gp t T N (K - 1) := by
        rw [← NNReal.coe_le_coe, hgp]; linarith
      exact absurd (le_trans (hq ω hsp) hprev.2) (not_le.2 hs)

end Stop

end Grid
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K1A

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma cnt_meas (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {G : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive (S.filt t) G) (n : ℝ≥0∞) (M j : ℕ) :
    MeasurableSet[S.filt t (Grid.gp t T M j)] {ω | j < Grid.cnt (Cut.qq G) n t T M ω} := by
  have heq : {ω | j < Grid.cnt (Cut.qq G) n t T M ω} =
      {ω | j < M ∧ Cut.qq G (Grid.gp t T M j) ω ≤ n} := by
    ext ω; exact Grid.cnt_spec (Cut.qq_mono G) htT ω j
  rw [heq]
  by_cases hj : j < M
  · simp only [hj, true_and]
    set i := Grid.gp t T M j
    have h1 := Cut.qq_prog hG i
    have h2 : Measurable[S.filt t i, Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun ω => ((⟨i, mem_Iic.2 le_rfl⟩ : Iic i), ω)) := by
      refine Measurable.prodMk ?_ ?_
      · exact measurable_const
      · exact measurable_id
    exact measurableSet_le (h1.comp h2) measurable_const
  · simp [hj]

lemma cnt_eq_meas (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {G : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive (S.filt t) G) (n : ℝ≥0∞) (M j : ℕ) :
    MeasurableSet[S.filt t (Grid.gp t T M j)] {ω | Grid.cnt (Cut.qq G) n t T M ω = j} := by
  have heq : {ω | Grid.cnt (Cut.qq G) n t T M ω = j} =
      {ω | j < Grid.cnt (Cut.qq G) n t T M ω}ᶜ ∩ {ω | j ≤ Grid.cnt (Cut.qq G) n t T M ω} := by
    ext ω; simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]; omega
  rw [heq]
  refine (cnt_meas S htT hG n M j).compl.inter ?_
  cases j with
  | zero => simp
  | succ i =>
    have h := cnt_meas S htT hG n M i
    have hle : S.filt t (Grid.gp t T M i) ≤ S.filt t (Grid.gp t T M (i + 1)) :=
      (S.filt t).mono (Grid.gp_mono htT (Nat.le_succ i))
    have h' := hle _ h
    have hs : {ω | i + 1 ≤ Grid.cnt (Cut.qq G) n t T M ω} = {ω | i < Grid.cnt (Cut.qq G) n t T M ω} := by
      ext ω; exact Nat.succ_le_iff
    rw [hs]; exact h'

lemma tau_eq_meas (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {G : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive (S.filt t) G) (n : ℝ≥0∞) (M : ℕ) (s : ℝ≥0) :
    MeasurableSet[S.filt t s] {ω | Grid.tau (Cut.qq G) n t T M ω = s} := by
  have heq : {ω | Grid.tau (Cut.qq G) n t T M ω = s} =
      ⋃ j ∈ {j : ℕ | Grid.gp t T M j = s}, {ω | Grid.cnt (Cut.qq G) n t T M ω = j} := by
    ext ω
    simp only [Grid.tau, mem_setOf_eq, mem_iUnion, exists_prop]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  rw [heq]
  refine MeasurableSet.biUnion (to_countable _) fun j hj => ?_
  have := cnt_eq_meas S htT hG n M j
  rw [show Grid.gp t T M j = s from hj] at this
  exact this

lemma Z_meas (S : Setting Ω) {t T s : ℝ≥0} (hts : t ≤ s) (β I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) :
    Measurable[S.filt t s] (fun ω => ENNReal.ofReal (Real.exp
      (I s ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2))) := by
  have hIs : StronglyMeasurable[S.filt t s] (I s) := hI.2.1 s
  have hIt : StronglyMeasurable[S.filt t s] (I t) := (hI.2.1 t).mono ((S.filt t).mono hts)
  have hE := Conv.energy_meas hI.1.1 t s
  have heq : (fun ω => ∫ r in Icc (t : ℝ) s, (startAt t β r.toNNReal ω) ^ 2) =
      fun ω => ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2 := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
    simp [startAt, this]
  rw [heq] at hE
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((hIs.measurable.sub hIt.measurable).sub (hE.measurable.const_mul _)))

/-- Kazamaki's criterion: the stochastic exponential of a BMO integrand has unit mean. -/
theorem main (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P = 1 := by
  have := S.isProb
  set P := S.P with hPdef
  rcases eq_or_lt_of_le ht with htT | htT
  · subst htT
    simp
  set K' := max K 0 with hK'
  have hK0 : 0 ≤ K' := le_max_right _ _
  have hβ' : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K' * P A := fun s h1 h2 A hA =>
    (hβ s h1 h2 A hA).trans (by gcongr; exact le_max_left _ _)
  set G := startAt t β with hGdef
  have hG : L2F (S.filt t) P T G := hI.1
  set q := Cut.qq G with hqdef
  have hq : ∀ ω, Monotone (q · ω) := Cut.qq_mono G
  have hG0 : ∀ s : ℝ≥0, s < t → ∀ ω, G s ω = 0 := fun s hs ω => by
    simp [hGdef, startAt, not_le.2 hs]
  have hGβ : ∀ r : ℝ, (t : ℝ) ≤ r → ∀ ω, G r.toNNReal ω = β r.toNNReal ω := by
    intro r hr ω
    have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr)).2 hr
    simp [hGdef, startAt, this]
  have hfinG := Conv.energy_ae_fin hG
  have hIt0 := Conv.ito_eq_zero_at S ht hI hG0
  -- the exponent
  set Zr : ℝ≥0 → Ω → ℝ := fun s ω =>
    I s ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2 with hZr
  -- quadratic-variation cuts
  set C : ℕ → ℝ≥0 → Ω → ℝ := fun n => Cut.cutQ (n : ℝ≥0∞) G with hC
  have hCL : ∀ n, L2F (S.filt t) P T (C n) := fun n => Cut.cutQ_L2F hG _
  have hC0 : ∀ n, ∀ s : ℝ≥0, s < t → ∀ ω, C n s ω = 0 := fun n s hs ω => by
    simp [hC, Cut.cutQ, hG0 s hs ω]
  choose J hJ using fun n => DynPrincipalAgent.HJB.ito_exists_filt S t T (C n) (hCL n) (hC0 n)
  have hJt0 : ∀ n, J n t =ᵐ[P] fun _ => 0 := fun n => Conv.ito_eq_zero_at S ht (hJ n) (hC0 n)
  have hCs : ∀ n, startAt t (C n) = C n := fun n => by
    funext s ω; simp only [startAt]; split_ifs with h
    · rfl
    · exact (hC0 n s (not_le.1 h) ω).symm
  set Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.exp (J n T ω - J n t ω -
    (1 / 2) * ∫ r in Icc (t : ℝ) T, (C n r.toNNReal ω) ^ 2)) with hY
  have hY1 : ∀ n, ∫⁻ ω, Y n ω ∂P = 1 := by
    intro n
    refine DynPrincipalAgent.HJB.exp_qv_bounded_unit_mean S t T ht (C n) (J n) n (fun ω => ?_)
      (by rw [hCs]; exact hJ n)
    calc ∫⁻ r in Icc (t:ℝ) T, ‖C n r.toNNReal ω‖ₑ ^ 2
        ≤ ∫⁻ r in Icc (0:ℝ) T, ‖C n r.toNNReal ω‖ₑ ^ 2 :=
          lintegral_mono_set (Icc_subset_Icc t.2 le_rfl)
      _ ≤ n := Cut.cutQ_qv _ G T ω
      _ = ENNReal.ofReal n := by simp
  have hYm : ∀ n, Measurable (Y n) := by
    intro n
    have hJT : Measurable (J n T) := (((hJ n).2.1 T).mono ((S.filt t).le T)).measurable
    have hJt : Measurable (J n t) := (((hJ n).2.1 t).mono ((S.filt t).le t)).measurable
    have hE := ((Conv.energy_meas (hCL n).1 t T).mono ((S.filt t).le T)).measurable
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hJT.sub hJt).sub (hE.const_mul _)))
  -- grid stopping times
  set p : ℕ → ℕ → ℝ≥0 := fun N => Grid.gp t T (N + 1) with hp
  have hpm : ∀ N, StrictMono (p N) := fun N => Grid.gp_strictMono htT (Nat.succ_ne_zero N)
  have hp0 : ∀ N, p N 0 = t := fun N => Grid.gp_zero
  have hpN : ∀ N, p N (N + 1) = T := fun N => Grid.gp_last (Nat.succ_ne_zero N) ht
  set κ : ℕ → ℕ → Ω → ℕ := fun n N => Grid.cnt q (n : ℝ≥0∞) t T (N + 1) with hκ
  have hκle : ∀ n N ω, κ n N ω ≤ N + 1 := fun n N ω => Grid.cnt_le ω
  have hκm : ∀ n N j, MeasurableSet[S.filt t (p N j)] {ω | j < κ n N ω} := fun n N j =>
    cnt_meas S ht hG.1 _ _ j
  set τ : ℕ → ℕ → Ω → ℝ≥0 := fun n N ω => p N (κ n N ω) with hτ
  have hτT : ∀ n N ω, t ≤ τ n N ω ∧ τ n N ω ≤ T := fun n N ω =>
    ⟨Grid.le_tau ω, Grid.tau_le ht ω⟩
  set X : ℕ → ℕ → Ω → ℝ≥0∞ := fun n N ω => ENNReal.ofReal (Real.exp (Zr (τ n N ω) ω)) with hX
  have hXm : ∀ n N, Measurable (X n N) := by
    intro n N
    have hκmeas : Measurable (κ n N) := measurable_to_countable' fun j =>
      (S.filt t).le _ _ (cnt_eq_meas S ht hG.1 _ _ j)
    have hf : Measurable (fun x : Ω × ℕ => ENNReal.ofReal (Real.exp (Zr (p N x.2) x.1))) :=
      measurable_from_prod_countable_left fun j =>
        (Z_meas S (Grid.le_gp j) β I hI).mono ((S.filt t).le _) le_rfl
    have h2 := hf.comp (measurable_id.prodMk hκmeas)
    exact h2
  set Z : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (Zr T ω)) with hZ
  have hZm : Measurable Z := (Z_meas S ht β I hI).mono ((S.filt t).le _) le_rfl
  -- domination of the stopped exponentials
  set L : ℝ≥0∞ := ENNReal.ofReal (Real.exp (K' / 2)) with hL
  have hdom : ∀ n N (c : ℝ≥0∞), ∫⁻ ω in {ω | c < X n N ω}, X n N ω ∂P ≤
      L * ∫⁻ ω in {ω | c < X n N ω}, Z ω ∂P := by
    intro n N c
    set A := {ω | c < X n N ω} with hA
    have hfin : (range (τ n N)).Finite :=
      ((Set.finite_Iic (N + 1)).image (p N)).subset (by
        rintro _ ⟨ω, rfl⟩; exact ⟨_, hκle n N ω, rfl⟩)
    have hAm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | τ n N ω = s}) := by
      intro s
      by_cases hts : t ≤ s
      · have heq : A ∩ {ω | τ n N ω = s} =
            {ω | c < ENNReal.ofReal (Real.exp (Zr s ω))} ∩ {ω | τ n N ω = s} := by
          ext ω
          simp only [hA, hX, mem_inter_iff, mem_setOf_eq]
          constructor
          · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; rw [← h2] at h1; exact ⟨h1, h2⟩
        rw [heq]
        exact (measurableSet_lt measurable_const (Z_meas S hts β I hI)).inter
          (tau_eq_meas S ht hG.1 _ _ s)
      · have : A ∩ {ω | τ n N ω = s} = ∅ := by
          ext ω
          simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro _ h
          exact hts (h ▸ (hτT n N ω).1)
        rw [this]; exact @MeasurableSet.empty Ω (S.filt t s)
    have hJs := DynPrincipalAgent.HJB.exp_bmo_jensen_stopped S t T ht β I K' hK0 hβ' hI (τ n N)
      (hτT n N) hfin A hAm
    have hone : L * ENNReal.ofReal (Real.exp (-(K' / 2))) = 1 := by
      rw [hL, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    calc ∫⁻ ω in A, X n N ω ∂P
        = L * (ENNReal.ofReal (Real.exp (-(K' / 2))) * ∫⁻ ω in A, X n N ω ∂P) := by
          rw [← mul_assoc, hone, one_mul]
      _ ≤ L * ∫⁻ ω in A, Z ω ∂P := by gcongr
  -- pointwise convergence of the grid stopping times
  have hevent : ∀ (n : ℕ) (ω : Ω) {r : ℝ≥0}, t < r → r ≤ T →
      ∀ᶠ N in atTop, (r ≤ τ n N ω ↔ q r ω ≤ (n : ℝ≥0∞)) := by
    intro n ω r h1 h2
    have := Grid.tau_conv (n := (n : ℝ≥0∞)) hq htT ω h1 h2
      (fun h => Conv.qq_left G ω (lt_of_le_of_lt bot_le h1) h)
    exact (tendsto_add_atTop_nat 1).eventually this
  have hne : ∀ a b : ℝ, ∀ᵐ r ∂(volume.restrict (Icc a b)), r ≠ (t : ℝ) := fun a b =>
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hJm : ∀ n u, Measurable (J n u) := fun n u => (((hJ n).2.1 u).mono ((S.filt t).le u)).measurable
  have hIm : ∀ u, Measurable (I u) := fun u => ((hI.2.1 u).mono ((S.filt t).le u)).measurable
  -- energy convergence along the grid
  have hEconv : ∀ (n : ℕ) (ω : Ω), ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ →
      Tendsto (fun N => ∫ r in Icc (t:ℝ) (τ n N ω), (β r.toNNReal ω) ^ 2) atTop
        (𝓝 (∫ r in Icc (t:ℝ) T, (C n r.toNNReal ω) ^ 2)) := by
    intro n ω hω
    have hint := Conv.integrableOn_sq hG.1 T (a := (t:ℝ)) t.coe_nonneg ω hω
    have heqN : ∀ N, ∫ r in Icc (t:ℝ) (τ n N ω), (β r.toNNReal ω) ^ 2 =
        ∫ r in Icc (t:ℝ) T, (Icc (t:ℝ) (τ n N ω)).indicator (fun r => (G r.toNNReal ω) ^ 2) r := by
      intro N
      rw [setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, max_self,
        min_eq_right (by exact_mod_cast (hτT n N ω).2)]
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      simp only [hGβ r hr.1 ω]
    simp_rw [heqN]
    refine tendsto_integral_of_dominated_convergence (fun r => (G r.toNNReal ω) ^ 2)
      (fun N => hint.1.indicator measurableSet_Icc) hint
      (fun N => Eventually.of_forall fun r => ?_) ?_
    · by_cases h : r ∈ Icc (t:ℝ) (τ n N ω)
      · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem h, norm_zero]; exact sq_nonneg _
    · filter_upwards [hne _ _, ae_restrict_mem measurableSet_Icc] with r hrt hr
      have hgt : (t:ℝ) < r := lt_of_le_of_ne hr.1 (Ne.symm hrt)
      have h1 : t < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hgt
      have h2 : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hevent n ω h1 h2] with N hN
      have hr' : r ∈ Icc (t:ℝ) (τ n N ω) ↔ r.toNNReal ≤ τ n N ω :=
        ⟨fun h => Real.toNNReal_le_iff_le_coe.2 h.2,
          fun h => ⟨hr.1, Real.toNNReal_le_iff_le_coe.1 h⟩⟩
      simp only [hC, Cut.cutQ]
      by_cases hqn : q r.toNNReal ω ≤ (n : ℝ≥0∞)
      · rw [if_pos hqn, indicator_of_mem (hr'.2 (hN.2 hqn))]
      · rw [if_neg hqn, indicator_of_notMem (fun h => hqn (hN.1 (hr'.1 h)))]; simp
  -- the stopped exponentials converge to the cut exponentials along a subsequence
  have hlimX : ∀ n, ∃ ns : ℕ → ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun k => X n (ns k) ω) atTop (𝓝 (Y n ω)) := by
    intro n
    choose JS hJS using fun N => DynPrincipalAgent.HJB.ito_stopped_exists S (p N) (N + 1)
      (hpm N) (hp0 N) (hpN N) (κ n N) (hκle n N) (hκm n N) hG
    have hstop : ∀ N, JS N T =ᵐ[P] fun ω => I (p N (κ n N ω)) ω - I t ω := fun N =>
      DynPrincipalAgent.HJB.ito_stopped_grid S (p N) (N + 1) (hpm N) (hp0 N) (hpN N) (κ n N)
        (hκle n N) (hκm n N) hI (hJS N)
    have hJSm : ∀ N, Measurable (JS N T) := fun N =>
      (((hJS N).2.1 T).mono ((S.filt t).le T)).measurable
    have hL2 := Conv.ito_L2_conv S hJS (hJ n) hG (fun N s ω => by
        simp only [hC, Cut.cutQ]; split_ifs <;> simp)
      (fun ω hω => by
        filter_upwards [hne _ _, ae_restrict_mem measurableSet_Icc] with r hrt hr
        rcases lt_or_gt_of_ne hrt with hlt | hgt
        · have h1 : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1).2 hlt
          have e2 : C n r.toNNReal ω = 0 := hC0 n _ h1 ω
          rw [e2]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
          simp [not_lt.2 h1.le]
        · have h1 : t < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hgt
          have h2 : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hevent n ω h1 h2] with N hN
          simp only [hC, Cut.cutQ]
          by_cases hqn : q r.toNNReal ω ≤ (n : ℝ≥0∞)
          · rw [if_pos hqn, if_pos ⟨h1, hN.2 hqn⟩]
          · rw [if_neg hqn, if_neg (fun h => hqn (hN.1 h.2))])
    obtain ⟨ns, hnsm, hns⟩ := Conv.subseq_of_L2 (fun N => (hJSm N).aemeasurable)
      (hJm n T).aemeasurable hL2
    refine ⟨ns, ?_⟩
    filter_upwards [hns, ae_all_iff.2 hstop, hJt0 n, hfinG] with ω h1 h2 h3 h4
    have hE := (hEconv n ω h4).comp hnsm.tendsto_atTop
    have hexp : Tendsto (fun k => Zr (τ n (ns k) ω) ω) atTop (𝓝 (J n T ω - J n t ω -
        (1 / 2) * ∫ r in Icc (t : ℝ) T, (C n r.toNNReal ω) ^ 2)) := by
      have he : ∀ k, Zr (τ n (ns k) ω) ω = JS (ns k) T ω -
          (1 / 2) * ∫ r in Icc (t : ℝ) (τ n (ns k) ω), (β r.toNNReal ω) ^ 2 := fun k => by
        rw [h2 (ns k)]
      simp_rw [he]
      rw [h3, sub_zero]
      exact h1.sub (hE.const_mul _)
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hexp)
  -- the cut exponentials converge to the exponential along a subsequence
  have hL2' := Conv.ito_L2_conv S hJ hI hG (fun n s ω => by
      simp only [hC, Cut.cutQ]; split_ifs <;> simp)
    (fun ω hω => by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈(q T ω).toReal⌉₊] with n hn
      have hqT : q T ω ≤ (n : ℝ≥0∞) := by
        have hω' : q T ω ≠ ⊤ := ne_of_lt hω
        rw [← ENNReal.ofReal_toReal hω', ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal ((Nat.le_ceil _).trans (by exact_mod_cast hn))
      have hq' : q r.toNNReal ω ≤ (n : ℝ≥0∞) :=
        (hq ω (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hqT
      simp only [hC, Cut.cutQ]
      exact (if_pos hq').symm)
  obtain ⟨ms, hmsm, hms⟩ := Conv.subseq_of_L2 (fun n => (hJm n T).aemeasurable)
    (hIm T).aemeasurable hL2'
  have hYZ : ∀ᵐ ω ∂P, Tendsto (fun k => Y (ms k) ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [hms, ae_all_iff.2 hJt0, hIt0, hfinG] with ω h1 h2 h3 h4
    have hEq : ∀ᶠ k in atTop, ∫ r in Icc (t : ℝ) T, (C (ms k) r.toNNReal ω) ^ 2 =
        ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2 := by
      filter_upwards [hmsm.tendsto_atTop.eventually (eventually_ge_atTop ⌈(q T ω).toReal⌉₊)]
        with k hk
      have hqT : q T ω ≤ (ms k : ℝ≥0∞) := by
        have h4' : q T ω ≠ ⊤ := ne_of_lt h4
        rw [← ENNReal.ofReal_toReal h4', ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal ((Nat.le_ceil _).trans (by exact_mod_cast hk))
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have hq' : q r.toNNReal ω ≤ (ms k : ℝ≥0∞) :=
        (hq ω (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hqT
      simp only [hC, Cut.cutQ, hGβ r hr.1 ω]
      rw [if_pos hq']
    have hexp : Tendsto (fun k => J (ms k) T ω - J (ms k) t ω -
        (1 / 2) * ∫ r in Icc (t : ℝ) T, (C (ms k) r.toNNReal ω) ^ 2) atTop (𝓝 (Zr T ω)) := by
      simp only [hZr]
      rw [h3]
      simp_rw [h2, sub_zero]
      refine h1.sub (tendsto_const_nhds.congr' ?_)
      filter_upwards [hEq] with k hk
      rw [hk]
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hexp)
  exact DynPrincipalAgent.HJB.unit_mean_of_approx (μ := P) (Y := fun k => Y (ms k))
    (X := fun k N => X (ms k) N) (Z := Z) (fun k => hYm _) (fun k N => hXm _ _) hZm
    (fun k => hY1 _) hYZ (fun k => hlimX (ms k)) (L := L) ENNReal.ofReal_ne_top
    (fun k N c => hdom _ _ c)

end K1A
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0)
    (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P = 1 :=
  DynPrincipalAgent.HJB.K1A.main S t T ht β I K hβ hI
