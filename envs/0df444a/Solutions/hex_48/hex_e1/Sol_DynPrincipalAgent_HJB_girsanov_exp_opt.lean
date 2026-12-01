-- Prove2me | solution 1 for DynPrincipalAgent.HJB.girsanov_exp_opt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:20:40.164004+00:00
-- url     : https://prove2.me/submissions/27b4a64e-5154-4f11-9735-b666934a5192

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
import Theorems.hex_cb.hex_aa.Thm_DynPrincipalAgent_HJB_exp_bmo_cond_unit_mean
import Theorems.hex_a7.hex_c5.Thm_DynPrincipalAgent_HJB_exp_bmo_mart
import Theorems.hex_29.hex_5e.Thm_DynPrincipalAgent_HJB_girsanov_exp_super
import Theorems.hex_ca.hex_c3.Thm_DynPrincipalAgent_HJB_girsanov_exp_opt_grid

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

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61a

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma mult_eq_two {P : Measure Ω} {Y1 Y2 : Ω → ℝ≥0∞} (h1 : Measurable Y1) (h2 : Measurable Y2)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y1 ω ∂P = ∫⁻ ω in A, Y2 ω ∂P) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y1 ω ∂P = ∫⁻ ω, g ω * Y2 ω ∂P := by
  have heq : (P.withDensity Y1).trim hm = (P.withDensity Y2).trim hm := by
    refine Measure.ext fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      withDensity_apply _ (hm _ hA)]
    exact h A hA
  calc ∫⁻ ω, g ω * Y1 ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y1) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h1 (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y1).trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y2).trim hm) := by rw [heq]
    _ = ∫⁻ ω, g ω ∂(P.withDensity Y2) := lintegral_trim hm hg
    _ = ∫⁻ ω, g ω * Y2 ω ∂P := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h2 (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]

lemma en_meas {𝓕 : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) (s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (t : ℝ) s, (γ r.toNNReal ω) ^ 2) := by
  have hE := Conv.energy_meas hGp t s
  have heq : (fun ω => ∫ r in Icc (t : ℝ) s, (startAt t γ r.toNNReal ω) ^ 2) =
      fun ω => ∫ r in Icc (t : ℝ) s, (γ r.toNNReal ω) ^ 2 := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
    simp [startAt, this]
  rwa [heq] at hE

lemma rem_real_meas {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) {a : ℝ} (ha : (t : ℝ) ≤ a) :
    Measurable (fun ω => ∫ r in Icc a T, (γ r.toNNReal ω) ^ 2) := by
  rw [show (fun ω => ∫ r in Icc a T, (γ r.toNNReal ω) ^ 2) =
    fun ω => (∫⁻ r in Icc a T, ‖γ r.toNNReal ω‖ₑ ^ 2).toReal from
    funext fun ω => K2h.int_eq_toReal hGp ha ω]
  exact (K2h.rem_meas hGp ha).ennreal_toReal

lemma split_Icc {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Icc a c)) :
    ∫ r in Icc a c, f r = (∫ r in Icc a b, f r) + ∫ r in Icc b c, f r := by
  have hdisj : AEDisjoint volume (Icc a b) (Icc b c) := by
    refine measure_mono_null (fun x hx => ?_) (measure_singleton b)
    exact mem_singleton_iff.2 (le_antisymm hx.1.2 hx.2.1)
  rw [← Icc_union_Icc_eq_Icc hab hbc, integral_union_ae hdisj
    measurableSet_Icc.nullMeasurableSet (hf.mono_set (Icc_subset_Icc le_rfl hbc))
    (hf.mono_set (Icc_subset_Icc hab le_rfl))]

lemma sq_int_ae {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : L2F 𝓕 P T (startAt t γ)) :
    ∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ => (γ r.toNNReal ω) ^ 2) (Icc (t : ℝ) T) := by
  filter_upwards [Conv.energy_ae_fin hγ] with ω hω
  have hint0 := Conv.integrableOn_sq hγ.1 T (a := (t : ℝ)) t.2 ω hω
  refine hint0.congr_fun (fun r hr => ?_) measurableSet_Icc
  have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
  simp [startAt, this]

lemma path_aem {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    AEMeasurable (fun r : ℝ => ‖γ r.toNNReal ω‖ₑ ^ 2) (volume.restrict (Icc a T)) := by
  have h0 : Measurable (fun r : ℝ => ‖startAt t γ (min r.toNNReal T) ω‖ₑ ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => startAt t γ (min r.toNNReal T) ω)
      (Conv.prog_joint hGp T).measurable).enorm.pow_const 2
  refine h0.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun r hr => ?_))
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  show ‖startAt t γ (min r.toNNReal T) ω‖ₑ ^ 2 = ‖γ r.toNNReal ω‖ₑ ^ 2
  rw [Conv.min_toNNReal hr.2]
  simp only [startAt, htr, if_true]

/-- Energy bound for `α - l Z` from those of `α` and `Z`. -/
lemma bmo_comb (S : Setting Ω) (t T : ℝ≥0) (α Z : ℝ≥0 → Ω → ℝ) (Ka Kz l : ℝ)
    (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hαp : IsStronglyProgressive (S.filt t) (startAt t α))
    (hZp : IsStronglyProgressive (S.filt t) (startAt t Z))
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A) :
    ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω - l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (2 * Ka + 2 * l ^ 2 * Kz) * S.P A := by
  intro s hts hsT A hA
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  set a2 : ℝ≥0∞ := ENNReal.ofReal 2 with ha2
  set b2 : ℝ≥0∞ := ENNReal.ofReal (2 * l ^ 2) with hb2
  have hpt : ∀ ω, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω - l * Z r.toNNReal ω‖ₑ ^ 2 ≤
      a2 * (∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2) +
        b2 * ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
    intro ω
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' ((path_aem hαp hts' ω).const_mul _)]
    refine lintegral_mono fun r => ?_
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [sq_abs]
    nlinarith [sq_nonneg (α r.toNNReal ω + l * Z r.toNNReal ω)]
  have hmα : Measurable (fun ω => ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2) :=
    K2h.rem_meas hαp hts'
  calc ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω - l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
      ≤ ∫⁻ ω in A, (a2 * (∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2) +
          b2 * ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2) ∂S.P := lintegral_mono hpt
    _ = a2 * (∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P) +
          b2 * ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
        rw [lintegral_add_left (hmα.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ a2 * (ENNReal.ofReal Ka * S.P A) + b2 * (ENNReal.ofReal Kz * S.P A) := by
        gcongr
        · exact hα s hts hsT A hA
        · exact hZ s hts hsT A hA
    _ = ENNReal.ofReal (2 * Ka + 2 * l ^ 2 * Kz) * S.P A := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ha2, hb2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Supermartingale property, under the Girsanov measure `dQ = 𝓔^α_T dP`, of
`exp(-l(J_u - J_s) + l ∫ₛᵘ g)` when `l g ≤ ½α² - ½(α - l Z)²`:
`E^Q[1_B exp(-l(J_u-J_s) + l∫ₛᵘ g)] ≤ Q(B)` for `B ∈ 𝓕ᵗₛ`. -/
theorem super (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (α Z g I J : ℝ≥0 → Ω → ℝ)
    (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (s u : ℝ≥0) (hts : t ≤ s) (hsu : s ≤ u) (huT : u ≤ T)
    (B : Set Ω) (hB : MeasurableSet[S.filt t s] B) :
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J u ω - J s ω) + l * ∫ r in Icc (s : ℝ) u, g r.toNNReal ω))
        ∂S.P ≤
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) ∂S.P := by
  classical
  have := S.isProb
  set P := S.P with hP
  set 𝓕 := S.filt t with h𝓕
  set β : ℝ≥0 → Ω → ℝ := fun r ω => α r ω - l * Z r ω with hβdef
  set K : ℝ≥0 → Ω → ℝ := fun r ω => I r ω + (-l) * J r ω with hKdef
  have hK : IsItoIntegral 𝓕 P T S.B (startAt t β) K := by
    have h := Peng1990.SMP.ito_add (fun r => S.meas r) hI (Peng1990.SMP.ito_smul hJ (-l))
    have heq : startAt t β = fun r ω => startAt t α r ω + (-l) * startAt t Z r ω := by
      funext r ω; simp only [startAt, hβdef]; split_ifs <;> ring
    rw [heq]; exact h
  have hαp : IsStronglyProgressive 𝓕 (startAt t α) := hI.1.1
  have hβp : IsStronglyProgressive 𝓕 (startAt t β) := hK.1.1
  have hβ := bmo_comb S t T α Z Ka Kz l hKa hKz hαp hJ.1.1 hα hZ
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsu' : (s : ℝ) ≤ u := by exact_mod_cast hsu
  have huT' : (u : ℝ) ≤ T := by exact_mod_cast huT
  have htu : t ≤ u := hts.trans hsu
  have htu' : (t : ℝ) ≤ u := by exact_mod_cast htu
  have hIm : ∀ v, Measurable[𝓕 v] (I v) := fun v => (hI.2.1 v).measurable
  have hJm : ∀ v, Measurable[𝓕 v] (J v) := fun v => (hJ.2.1 v).measurable
  have hBm : MeasurableSet B := (𝓕.le s) _ hB
  -- the pieces
  set Aa : ℝ → ℝ → Ω → ℝ := fun x y ω => ∫ r in Icc x y, (α r.toNNReal ω) ^ 2 with hAa
  set Bb : ℝ → ℝ → Ω → ℝ := fun x y ω => ∫ r in Icc x y, (β r.toNNReal ω) ^ 2 with hBb
  set ex2 : Ω → ℝ := fun ω => I s ω - I t ω - (1 / 2) * Aa t s ω -
      (K s ω - K t ω - (1 / 2) * Bb t s ω) with hex2
  set w2 : Ω → ℝ≥0∞ := B.indicator (fun ω => ENNReal.ofReal (Real.exp (ex2 ω))) with hw2
  set Dβu : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (K u ω - K t ω - (1 / 2) * Bb t u ω))
    with hDβu
  set Dβs : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (K s ω - K t ω - (1 / 2) * Bb t s ω))
    with hDβs
  set Yu : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (I T ω - I u ω - (1 / 2) * Aa u T ω))
    with hYu
  set Dαs : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (I s ω - I t ω - (1 / 2) * Aa t s ω))
    with hDαs
  -- measurability
  have hAs : Measurable[𝓕 s] (Aa t s) := (en_meas hαp s).measurable
  have hBs : Measurable[𝓕 s] (Bb t s) := (en_meas hβp s).measurable
  have hBu : Measurable[𝓕 u] (Bb t u) := (en_meas hβp u).measurable
  have hKm : ∀ v, Measurable[𝓕 v] (K v) := fun v => (hK.2.1 v).measurable
  have hex2m : Measurable[𝓕 s] ex2 :=
    (((hIm s).sub ((hIm t).mono (𝓕.mono hts) le_rfl)).sub (measurable_const.mul hAs)).sub
      (((hKm s).sub ((hKm t).mono (𝓕.mono hts) le_rfl)).sub (measurable_const.mul hBs))
  have hw2m : Measurable[𝓕 s] w2 :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hex2m)).indicator hB
  have hDβum : Measurable[𝓕 u] Dβu := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((hKm u).sub ((hKm t).mono (𝓕.mono htu) le_rfl)).sub (measurable_const.mul hBu)))
  have hDβsm : Measurable[𝓕 s] Dβs := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((hKm s).sub ((hKm t).mono (𝓕.mono hts) le_rfl)).sub (measurable_const.mul hBs)))
  have hYum : Measurable Yu := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((((hIm T).mono (𝓕.le T) le_rfl).sub ((hIm u).mono (𝓕.le u) le_rfl)).sub
      (measurable_const.mul (rem_real_meas hαp htu'))))
  have hw1m : Measurable[𝓕 u] (fun ω => w2 ω * Dβu ω) :=
    (hw2m.mono (𝓕.mono hsu) le_rfl).mul hDβum
  -- step 1: pathwise bound
  have hpath : ∀ᵐ ω ∂P, B.indicator (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J u ω - J s ω) + l * ∫ r in Icc (s : ℝ) u, g r.toNNReal ω)))
        ω ≤ w2 ω * Dβu ω * Yu ω := by
    filter_upwards [sq_int_ae hI.1, sq_int_ae hK.1, hgi] with ω hαi hβi hgω
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω, hw2, indicator_of_mem hω]
      have h1 := split_Icc hts' (hsu'.trans huT') hαi
      have h2 := split_Icc hsu' huT' (hαi.mono_set (Icc_subset_Icc hts' le_rfl))
      have h3 := split_Icc hts' hsu' (hβi.mono_set (Icc_subset_Icc le_rfl huT'))
      have hsub : Icc (s : ℝ) u ⊆ Icc (t : ℝ) T := Icc_subset_Icc hts' huT'
      have h4 : ∫ r in Icc (s : ℝ) u, l * g r.toNNReal ω ≤
          ∫ r in Icc (s : ℝ) u, ((1 / 2) * (α r.toNNReal ω) ^ 2 -
            (1 / 2) * (β r.toNNReal ω) ^ 2) := by
        refine setIntegral_mono_on ((hgω.mono_set hsub).const_mul l)
          (((hαi.mono_set hsub).const_mul _).sub ((hβi.mono_set hsub).const_mul _))
          measurableSet_Icc fun r hr => ?_
        have hr0 : (0 : ℝ) ≤ r := le_trans s.2 hr.1
        have h1r : t ≤ r.toNNReal :=
          (Real.le_toNNReal_iff_coe_le hr0).2 (le_trans hts' hr.1)
        have h2r : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 (le_trans hr.2 huT')
        exact hg _ h1r h2r ω
      rw [integral_const_mul, integral_sub ((hαi.mono_set hsub).const_mul _)
        ((hβi.mono_set hsub).const_mul _), integral_const_mul, integral_const_mul] at h4
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      simp only [hex2, hKdef, hAa, hBb] at h1 h2 h3 ⊢
      linarith
    · rw [indicator_of_notMem hω]; exact bot_le
  -- step 2: remove the factor on `[u, T]`
  have hstep2 : ∫⁻ ω, (w2 ω * Dβu ω) * Yu ω ∂P = ∫⁻ ω, w2 ω * Dβu ω ∂P :=
    K2h.mult_eq_of_set hYum (𝓕.le u) (fun A hA =>
      DynPrincipalAgent.HJB.exp_bmo_cond_unit_mean S t T ht α I Ka hα hI u htu huT A hA) hw1m
  -- step 3: the martingale property of the `β`-exponential between `s` and `u`
  have hstep3 : ∫⁻ ω, w2 ω * Dβu ω ∂P = ∫⁻ ω, w2 ω * Dβs ω ∂P := by
    refine mult_eq_two (hDβum.mono (𝓕.le u) le_rfl) (hDβsm.mono (𝓕.le s) le_rfl) (𝓕.le s)
      (fun A hA => ?_) hw2m
    have hu := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht β K _ hβ hK u htu huT A
      ((𝓕.mono hsu) _ hA)
    have hs := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht β K _ hβ hK s hts (hsu.trans huT) A hA
    exact hu.symm.trans hs
  -- step 4: back to `Q(B)`
  have hstep4 : ∫⁻ ω, w2 ω * Dβs ω ∂P = ∫⁻ ω in B, Dαs ω ∂P := by
    rw [← lintegral_indicator hBm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ B
    · rw [hw2, indicator_of_mem hω, indicator_of_mem hω, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      simp only [hex2, hDαs]; congr 2; ring
    · rw [hw2, indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  have hstep5 := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht α I Ka hα hI s hts (hsu.trans huT) B hB
  rw [← lintegral_indicator hBm]
  calc _ ≤ ∫⁻ ω, w2 ω * Dβu ω * Yu ω ∂P := lintegral_mono_ae hpath
    _ = ∫⁻ ω in B, Dαs ω ∂P := by rw [hstep2, hstep3, hstep4]
    _ = _ := hstep5.symm

end Q61a
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61b

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma int_meas {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (a s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (a : ℝ) s, G r.toNNReal ω) := by
  have he : Measurable[borel ℝ |>.prod (𝓕 s), Subtype.instMeasurableSpace.prod (𝓕 s)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal s, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic s),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : StronglyMeasurable[borel ℝ |>.prod (𝓕 s)]
      (fun p : ℝ × Ω => G (min p.1.toNNReal s) p.2) :=
    (hG s).comp_measurable he
  have hi : StronglyMeasurable[𝓕 s]
      (fun ω => ∫ r in Icc (a : ℝ) s, G (min r.toNNReal s) ω) := by
    let _ : MeasurableSpace Ω := 𝓕 s
    exact StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc (a : ℝ) s)) hj
  have heq : (fun ω => ∫ r in Icc (a : ℝ) s, G r.toNNReal ω) =
      (fun ω => ∫ r in Icc (a : ℝ) s, G (min r.toNNReal s) ω) :=
    funext fun ω => setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [Conv.min_toNNReal hr.2]
  rw [heq]; exact hi

lemma int_meas' {𝓕 : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {g : ℝ≥0 → Ω → ℝ}
    (hgp : IsStronglyProgressive 𝓕 (startAt t g)) {a s : ℝ≥0} (ha : t ≤ a) :
    Measurable[𝓕 s] (fun ω => ∫ r in Icc (a : ℝ) s, g r.toNNReal ω) := by
  have h := (int_meas hgp a s).measurable
  have heq : (fun ω => ∫ r in Icc (a : ℝ) s, startAt t g r.toNNReal ω) =
      (fun ω => ∫ r in Icc (a : ℝ) s, g r.toNNReal ω) :=
    funext fun ω => setIntegral_congr_fun measurableSet_Icc fun r hr => by
      have hr0 : (0 : ℝ) ≤ r := le_trans a.2 hr.1
      have : t ≤ r.toNNReal :=
        le_trans ha ((Real.le_toNNReal_iff_coe_le hr0).2 hr.1)
      simp [startAt, this]
  rwa [heq] at h

/-- Weighted form of a set inequality between two densities. -/
lemma mult_le_two {P : Measure Ω} {Y1 Y2 : Ω → ℝ≥0∞} (h1 : Measurable Y1) (h2 : Measurable Y2)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y1 ω ∂P ≤ ∫⁻ ω in A, Y2 ω ∂P) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y1 ω ∂P ≤ ∫⁻ ω, g ω * Y2 ω ∂P := by
  have hle : (P.withDensity Y1).trim hm ≤ (P.withDensity Y2).trim hm := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      withDensity_apply _ (hm _ hA)]
    exact h A hA
  calc ∫⁻ ω, g ω * Y1 ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y1) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h1 (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y1).trim hm) := (lintegral_trim hm hg).symm
    _ ≤ ∫⁻ ω, g ω ∂((P.withDensity Y2).trim hm) := lintegral_mono' hle le_rfl
    _ = ∫⁻ ω, g ω ∂(P.withDensity Y2) := lintegral_trim hm hg
    _ = ∫⁻ ω, g ω * Y2 ω ∂P := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h2 (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]

lemma nat_min_meas {m : MeasurableSpace Ω} (σ : Ω → ℕ) (k : ℕ)
    (h : ∀ j, j < k → MeasurableSet[m] {ω | σ ω = j}) :
    Measurable[m] (fun ω => min (σ ω) k) := by
  let _ : MeasurableSpace Ω := m
  refine measurable_to_countable' fun j => ?_
  rcases lt_trichotomy j k with hj | hj | hj
  · have : (fun ω => min (σ ω) k) ⁻¹' {j} = {ω | σ ω = j} := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq]; omega
    rw [this]; exact h j hj
  · have : (fun ω => min (σ ω) k) ⁻¹' {j} = (⋃ i ∈ Finset.range k, {ω | σ ω = i})ᶜ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion,
        mem_setOf_eq, Finset.mem_range, not_exists, not_and]
      constructor
      · intro h1 i hi h2; omega
      · intro h1; by_contra h2; exact h1 (σ ω) (by omega) rfl
    rw [this]
    exact (Finset.measurableSet_biUnion _ fun i hi => h i (Finset.mem_range.1 hi)).compl
  · have : (fun ω => min (σ ω) k) ⁻¹' {j} = ∅ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]; omega
    rw [this]; exact MeasurableSet.empty

lemma meas_index {m : MeasurableSpace Ω} {F : ℕ → Ω → ℝ≥0∞} (hF : ∀ j, Measurable[m] (F j))
    {κ : Ω → ℕ} (hκ : Measurable[m] κ) : Measurable[m] (fun ω => F (κ ω) ω) := by
  let _ : MeasurableSpace Ω := m
  have hf : Measurable (fun x : Ω × ℕ => F x.2 x.1) :=
    measurable_from_prod_countable_left (f := fun x : Ω × ℕ => F x.2 x.1) (fun j => hF j)
  exact hf.comp (measurable_id.prodMk hκ)

/-- Optional stopping, at grid-valued stopping times `σ ≤ ρ`, for the exponential
supermartingale of `girsanov_exp_super`. -/
theorem opt_disc (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (α Z g I J : ℝ≥0 → Ω → ℝ)
    (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (hgp : IsStronglyProgressive (S.filt t) (startAt t g))
    (N : ℕ) (σ ρ : Ω → ℕ) (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρN : ∀ ω, ρ ω ≤ N)
    (hσm : ∀ j, MeasurableSet[S.filt t (Grid.gp t T N j)] {ω | σ ω = j})
    (hρm : ∀ j, MeasurableSet[S.filt t (Grid.gp t T N j)] {ω | ρ ω = j})
    (A : Set Ω) (hA : ∀ j, MeasurableSet[S.filt t (Grid.gp t T N j)] (A ∩ {ω | σ ω = j})) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J (Grid.gp t T N (ρ ω)) ω - J (Grid.gp t T N (σ ω)) ω) +
        l * ∫ r in Icc (Grid.gp t T N (σ ω) : ℝ) (Grid.gp t T N (ρ ω)), g r.toNNReal ω)) ∂S.P ≤
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) ∂S.P := by
  classical
  have := S.isProb
  set P := S.P with hP
  set 𝓕 := S.filt t with h𝓕
  set p : ℕ → ℝ≥0 := fun j => Grid.gp t T N j with hp
  obtain ⟨D, hD⟩ : ∃ D : Ω → ℝ≥0∞, D = fun ω => ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ≥0 → ℝ≥0 → Ω → ℝ≥0∞, E = fun a b ω => ENNReal.ofReal (Real.exp
      (-l * (J b ω - J a ω) + l * ∫ r in Icc (a : ℝ) b, g r.toNNReal ω)) := ⟨_, rfl⟩
  have hIm : ∀ v, Measurable[𝓕 v] (I v) := fun v => (hI.2.1 v).measurable
  have hJm : ∀ v, Measurable[𝓕 v] (J v) := fun v => (hJ.2.1 v).measurable
  have hDm : Measurable D := hD ▸ ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((((hIm T).mono (𝓕.le T) le_rfl).sub ((hIm t).mono (𝓕.le t) le_rfl)).sub
      (measurable_const.mul (Q61a.rem_real_meas hI.1.1 le_rfl))))
  have hEm : ∀ a b, t ≤ a → a ≤ b → Measurable[𝓕 b] (E a b) := fun a b ha hab => hE ▸
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul ((hJm b).sub ((hJm a).mono (𝓕.mono hab) le_rfl))).add
        (measurable_const.mul (int_meas' hgp ha))))
  have hEm' : ∀ a b, t ≤ a → Measurable (E a b) := fun a b ha => hE ▸
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (((hJm b).mono (𝓕.le b) le_rfl).sub
        ((hJm a).mono (𝓕.le a) le_rfl))).add
        (measurable_const.mul ((int_meas' hgp ha).mono (𝓕.le b) le_rfl))))
  have hpt : ∀ j, t ≤ p j := fun j => Grid.le_gp j
  have hpm : ∀ {i j}, i ≤ j → p i ≤ p j := fun h => Grid.gp_mono ht h
  have hσm' : Measurable σ := measurable_to_countable' fun j => (𝓕.le _) _ (hσm j)
  have hρm' : Measurable ρ := measurable_to_countable' fun j => (𝓕.le _) _ (hρm j)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Ω → ℕ, c = fun k ω => max (σ ω) (min (ρ ω) k) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → Ω → ℝ≥0∞, X = fun k ω => E (p (σ ω)) (p (c k ω)) ω := ⟨_, rfl⟩
  have hXm : ∀ k, Measurable (X k) := by
    intro k
    have hf : Measurable (fun x : Ω × (ℕ × ℕ) => E (p x.2.1) (p x.2.2) x.1) :=
      measurable_from_prod_countable_left (f := fun x : Ω × (ℕ × ℕ) => E (p x.2.1) (p x.2.2) x.1)
        (fun ij => hEm' (p ij.1) (p ij.2) (hpt ij.1))
    have hck : Measurable (c k) := by
      have h2 : Measurable (fun ω => (σ ω, ρ ω)) := hσm'.prodMk hρm'
      rw [hc]
      exact (measurable_of_countable (fun x : ℕ × ℕ => max x.1 (min x.2 k))).comp h2
    have h3 : Measurable (fun ω => (ω, (σ ω, c k ω))) := measurable_id.prodMk (hσm'.prodMk hck)
    have h4 := Measurable.comp (g := fun x : Ω × (ℕ × ℕ) => E (p x.2.1) (p x.2.2) x.1)
      (f := fun ω => (ω, (σ ω, c k ω))) hf h3
    rw [hX]; exact h4
  -- base and final values
  have hX0 : ∀ ω, X 0 ω = 1 := by
    intro ω
    have hc0 : c 0 ω = σ ω := by simp [hc]
    rw [hX]; simp only [hc0, hE, sub_self, mul_zero, zero_add]
    rw [setIntegral_measure_zero _ (by rw [Real.volume_Icc, sub_self, ENNReal.ofReal_zero]),
      mul_zero, Real.exp_zero, ENNReal.ofReal_one]
  have hXN : ∀ ω, X N ω = E (p (σ ω)) (p (ρ ω)) ω := by
    intro ω
    have hcN : c N ω = ρ ω := by
      rw [hc]; simp only; rw [min_eq_left (hρN ω), max_eq_right (hσρ ω)]
    rw [hX]; simp only [hcN]
  -- the one-step inequality
  have hAm : MeasurableSet A := by
    have : A = ⋃ j, A ∩ {ω | σ ω = j} := by
      ext ω; simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, exists_and_left, exists_eq',
        and_true]
    rw [this]; exact MeasurableSet.iUnion fun j => (𝓕.le _) _ (hA j)
  have hstep : ∀ k, ∫⁻ ω in A, D ω * X (k + 1) ω ∂P ≤ ∫⁻ ω in A, D ω * X k ω ∂P := by
    intro k
    by_cases hkN : k + 1 ≤ N
    swap
    · have hXk : X (k + 1) = X k := by
        rw [hX]; funext ω; simp only
        have hck : c (k + 1) ω = c k ω := by
          rw [hc]; simp only
          rw [min_eq_left (show ρ ω ≤ k + 1 by have := hρN ω; omega),
            min_eq_left (show ρ ω ≤ k by have := hρN ω; omega)]
        rw [hck]
      rw [hXk]
    set C : Set Ω := {ω | σ ω ≤ k ∧ k < ρ ω} with hCdef
    have hACm : MeasurableSet[𝓕 (p k)] (A ∩ C) := by
      have h1 : A ∩ C = (⋃ j ∈ Finset.range (k + 1), (A ∩ {ω | σ ω = j})) ∩
          (⋃ j ∈ Finset.range (k + 1), {ω | ρ ω = j})ᶜ := by
        ext ω
        simp only [hCdef, mem_inter_iff, mem_iUnion, mem_setOf_eq, Finset.mem_range,
          mem_compl_iff, not_exists, not_and, exists_prop]
        constructor
        · rintro ⟨hA', h1, h2⟩
          exact ⟨⟨σ ω, by omega, hA', rfl⟩, fun j hj h => by omega⟩
        · rintro ⟨⟨j, hj, hA', h⟩, h2⟩
          refine ⟨hA', by omega, ?_⟩
          by_contra h'
          exact h2 (ρ ω) (by omega) rfl
      rw [h1]
      let _ : MeasurableSpace Ω := 𝓕 (p k)
      refine MeasurableSet.inter (Finset.measurableSet_biUnion _ fun j hj => ?_)
        (Finset.measurableSet_biUnion _ fun j hj => ?_).compl
      · exact (𝓕.mono (hpm (by have := Finset.mem_range.1 hj; omega))) _ (hA j)
      · exact (𝓕.mono (hpm (by have := Finset.mem_range.1 hj; omega))) _ (hρm j)
    have hACm' : MeasurableSet (A ∩ C) := (𝓕.le _) _ hACm
    obtain ⟨Y, hY⟩ : ∃ Y : Ω → ℝ≥0∞, Y = fun ω => E (p (min (σ ω) k)) (p k) ω := ⟨_, rfl⟩
    have hYm : Measurable[𝓕 (p k)] Y := by
      have hσk : Measurable[𝓕 (p k)] (fun ω => min (σ ω) k) :=
        nat_min_meas σ k (fun j hj => (𝓕.mono (hpm hj.le)) _ (hσm j))
      have h4 := meas_index (F := fun j => E (p (min j k)) (p k))
        (fun j => hEm _ _ (hpt _) (hpm (min_le_right _ _))) hσk
      simp only [min_assoc, min_self] at h4
      rw [hY]; exact h4
    have hYm' : Measurable Y := hYm.mono (𝓕.le _) le_rfl
    have hdecomp : ∀ᵐ ω ∂P, A.indicator (fun ω => D ω * X (k + 1) ω) ω =
        (A ∩ C).indicator Y ω * (D ω * E (p k) (p (k + 1)) ω) +
          (A ∩ Cᶜ).indicator (fun ω => D ω * X k ω) ω := by
      filter_upwards [hgi] with ω hgω
      by_cases hωA : ω ∈ A
      · by_cases hωC : ω ∈ C
        · have h1 : σ ω ≤ k := hωC.1
          have h2 : k < ρ ω := hωC.2
          rw [indicator_of_mem hωA, indicator_of_mem (show ω ∈ A ∩ C from ⟨hωA, hωC⟩),
            indicator_of_notMem (show ω ∉ A ∩ Cᶜ from fun h => h.2 hωC), add_zero]
          have hck1 : c (k + 1) ω = k + 1 := by
            rw [hc]; simp only
            rw [min_eq_right (show k + 1 ≤ ρ ω by omega), max_eq_right (show σ ω ≤ k + 1 by omega)]
          have hmin : min (σ ω) k = σ ω := min_eq_left h1
          have hsplit := Q61a.split_Icc (f := fun r => g r.toNNReal ω)
            (NNReal.coe_le_coe.2 (hpm h1)) (NNReal.coe_le_coe.2 (hpm (Nat.le_succ k)))
            (hgω.mono_set (Icc_subset_Icc (NNReal.coe_le_coe.2 (hpt _))
              (NNReal.coe_le_coe.2 (Grid.gp_le ht hkN))))
          beta_reduce at hsplit
          have hEE : E (p (σ ω)) (p (k + 1)) ω = E (p (σ ω)) (p k) ω * E (p k) (p (k + 1)) ω := by
            rw [hE]; simp only
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hsplit]
            congr 2; ring
          rw [hX, hY]; simp only [hck1, hmin]
          rw [hEE]; ring
        · rw [indicator_of_mem hωA, indicator_of_notMem (show ω ∉ A ∩ C from fun h => hωC h.2),
            indicator_of_mem (show ω ∈ A ∩ Cᶜ from ⟨hωA, hωC⟩), zero_mul, zero_add]
          have hck : c (k + 1) ω = c k ω := by
            rw [hc]; simp only
            simp only [hCdef, mem_setOf_eq, not_and_or, not_le, not_lt] at hωC
            rcases hωC with h | h
            · rw [max_eq_left (show min (ρ ω) (k + 1) ≤ σ ω by omega),
                max_eq_left (show min (ρ ω) k ≤ σ ω by omega)]
            · rw [min_eq_left (show ρ ω ≤ k + 1 by omega), min_eq_left h]
          rw [hX]; simp only [hck]
      · rw [indicator_of_notMem hωA, indicator_of_notMem (show ω ∉ A ∩ C from fun h => hωA h.1),
          indicator_of_notMem (show ω ∉ A ∩ Cᶜ from fun h => hωA h.1), zero_mul, zero_add]
    have hF1m : Measurable (fun ω => (A ∩ C).indicator Y ω * (D ω * E (p k) (p (k + 1)) ω)) :=
      (hYm'.indicator hACm').mul (hDm.mul (hEm' _ _ (hpt k)))
    have hsuper : ∫⁻ ω, (A ∩ C).indicator Y ω * (D ω * E (p k) (p (k + 1)) ω) ∂P ≤
        ∫⁻ ω, (A ∩ C).indicator Y ω * D ω ∂P := by
      refine mult_le_two (hDm.mul (hEm' _ _ (hpt k))) hDm (𝓕.le (p k)) (fun B hB => ?_)
        (hYm.indicator hACm)
      have := DynPrincipalAgent.HJB.girsanov_exp_super S t T ht α Z g I J Ka Kz l hKa hKz hα hZ
        hI hJ hg hgi (p k) (p (k + 1)) (hpt k) (hpm (Nat.le_succ k)) (Grid.gp_le ht hkN) B hB
      simp only [hD, hE]; exact this
    calc ∫⁻ ω in A, D ω * X (k + 1) ω ∂P
        = ∫⁻ ω, A.indicator (fun ω => D ω * X (k + 1) ω) ω ∂P := (lintegral_indicator hAm _).symm
      _ = ∫⁻ ω, ((A ∩ C).indicator Y ω * (D ω * E (p k) (p (k + 1)) ω) +
            (A ∩ Cᶜ).indicator (fun ω => D ω * X k ω) ω) ∂P := lintegral_congr_ae hdecomp
      _ = ∫⁻ ω, (A ∩ C).indicator Y ω * (D ω * E (p k) (p (k + 1)) ω) ∂P +
            ∫⁻ ω, (A ∩ Cᶜ).indicator (fun ω => D ω * X k ω) ω ∂P := lintegral_add_left hF1m _
      _ ≤ ∫⁻ ω, (A ∩ C).indicator Y ω * D ω ∂P +
            ∫⁻ ω, (A ∩ Cᶜ).indicator (fun ω => D ω * X k ω) ω ∂P := add_le_add hsuper le_rfl
      _ = ∫⁻ ω, ((A ∩ C).indicator Y ω * D ω +
            (A ∩ Cᶜ).indicator (fun ω => D ω * X k ω) ω) ∂P :=
          (lintegral_add_left ((hYm'.indicator hACm').mul hDm) _).symm
      _ = ∫⁻ ω, A.indicator (fun ω => D ω * X k ω) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases hωA : ω ∈ A
          · by_cases hωC : ω ∈ C
            · rw [indicator_of_mem (show ω ∈ A ∩ C from ⟨hωA, hωC⟩),
                indicator_of_notMem (show ω ∉ A ∩ Cᶜ from fun h => h.2 hωC),
                indicator_of_mem hωA, add_zero]
              have hmin : min (σ ω) k = σ ω := min_eq_left hωC.1
              have hck : c k ω = k := by
                rw [hc]; simp only
                rw [min_eq_right hωC.2.le, max_eq_right hωC.1]
              rw [hX, hY]; simp only [hmin, hck, mul_comm]
            · rw [indicator_of_notMem (show ω ∉ A ∩ C from fun h => hωC h.2),
                indicator_of_mem (show ω ∈ A ∩ Cᶜ from ⟨hωA, hωC⟩), indicator_of_mem hωA,
                zero_mul, zero_add]
          · rw [indicator_of_notMem (show ω ∉ A ∩ C from fun h => hωA h.1),
              indicator_of_notMem (show ω ∉ A ∩ Cᶜ from fun h => hωA h.1),
              indicator_of_notMem hωA, zero_mul, zero_add]
      _ = ∫⁻ ω in A, D ω * X k ω ∂P := lintegral_indicator hAm _
  have hchain : ∀ k, ∫⁻ ω in A, D ω * X k ω ∂P ≤ ∫⁻ ω in A, D ω ∂P := by
    intro k
    induction k with
    | zero => simp [hX0]
    | succ k ih => exact (hstep k).trans ih
  have hgoal := hchain N
  simp only [hXN] at hgoal
  simp only [hD, hE] at hgoal
  exact hgoal

end Q61b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61c

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Continuity of `(a, b) ↦ ∫_{[a,b]} g` along sequences inside `[t, T]`. -/
lemma int_tendsto {g : ℝ → ℝ} {t T : ℝ} (hg : IntegrableOn g (Icc t T)) {a b : ℕ → ℝ}
    {a0 b0 : ℝ} (ha : ∀ n, t ≤ a n) (hab : ∀ n, a n ≤ b n) (hb : ∀ n, b n ≤ T)
    (ha0 : Tendsto a atTop (𝓝 a0)) (hb0 : Tendsto b atTop (𝓝 b0)) (ht0 : t ≤ a0)
    (hab0 : a0 ≤ b0) (hb0T : b0 ≤ T) :
    Tendsto (fun n => ∫ r in Icc (a n) (b n), g r) atTop (𝓝 (∫ r in Icc a0 b0, g r)) := by
  set G : ℝ → ℝ := (Icc t T).indicator g with hGdef
  have hG : Integrable G := hg.integrable_indicator measurableSet_Icc
  have hGi : ∀ x y : ℝ, IntervalIntegrable G volume x y := fun x y => hG.intervalIntegrable
  set Φ : ℝ → ℝ := fun x => ∫ r in t..x, G r with hΦ
  have hΦc : Continuous Φ := intervalIntegral.continuous_primitive hGi t
  have heq : ∀ x y : ℝ, t ≤ x → x ≤ y → y ≤ T → ∫ r in Icc x y, g r = Φ y - Φ x := by
    intro x y hx hxy hy
    have h1 : ∫ r in Icc x y, g r = ∫ r in Icc x y, G r :=
      setIntegral_congr_fun measurableSet_Icc fun r hr => by
        rw [hGdef, indicator_of_mem (show r ∈ Icc t T from ⟨hx.trans hr.1, hr.2.trans hy⟩)]
    rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy, hΦ]
    simp only
    rw [intervalIntegral.integral_interval_sub_left (hGi t y) (hGi t x)]
  rw [heq a0 b0 ht0 hab0 hb0T]
  refine ((hΦc.tendsto b0).comp hb0 |>.sub ((hΦc.tendsto a0).comp ha0)).congr fun n => ?_
  exact (heq (a n) (b n) (ha n) (hab n) (hb n)).symm

theorem opt_cont (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (α Z g I J : ℝ≥0 → Ω → ℝ)
    (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hJc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t T))
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (hgp : IsStronglyProgressive (S.filt t) (startAt t g))
    (σ ρ : Ω → ℝ≥0) (htσ : ∀ ω, t ≤ σ ω) (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ T)
    (hσm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | σ ω ≤ s})
    (hρm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | ρ ω ≤ s})
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω ≤ s})) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J (ρ ω) ω - J (σ ω) ω) +
        l * ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω)) ∂S.P ≤
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) ∂S.P := by
  classical
  have := S.isProb
  set P := S.P with hP
  set 𝓕 := S.filt t with h𝓕
  rcases eq_or_lt_of_le ht with htT | htT
  · refine lintegral_mono fun ω => ?_
    have h1 : σ ω = ρ ω := le_antisymm (hσρ ω)
      (le_trans (hρT ω) (htT ▸ htσ ω))
    have h2 : ∫ r in Icc (ρ ω : ℝ) (ρ ω), g r.toNNReal ω = 0 :=
      setIntegral_measure_zero _ (by rw [Real.volume_Icc, sub_self, ENNReal.ofReal_zero])
    rw [h1, sub_self, mul_zero, zero_add, h2, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one, mul_one]
  obtain ⟨D, hD⟩ : ∃ D : Ω → ℝ≥0∞, D = fun ω => ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ≥0 → ℝ≥0 → Ω → ℝ≥0∞, E = fun a b ω => ENNReal.ofReal (Real.exp
      (-l * (J b ω - J a ω) + l * ∫ r in Icc (a : ℝ) b, g r.toNNReal ω)) := ⟨_, rfl⟩
  suffices key : ∫⁻ ω in A, D ω * E (σ ω) (ρ ω) ω ∂P ≤ ∫⁻ ω in A, D ω ∂P by
    simpa only [hD, hE] using key
  have hIm : ∀ v, Measurable[𝓕 v] (I v) := fun v => (hI.2.1 v).measurable
  have hJm : ∀ v, Measurable[𝓕 v] (J v) := fun v => (hJ.2.1 v).measurable
  have hDm : Measurable D := hD ▸ ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((((hIm T).mono (𝓕.le T) le_rfl).sub ((hIm t).mono (𝓕.le t) le_rfl)).sub
      (measurable_const.mul (Q61a.rem_real_meas hI.1.1 le_rfl))))
  have hEm' : ∀ a b, t ≤ a → Measurable (E a b) := fun a b ha => hE ▸
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (((hJm b).mono (𝓕.le b) le_rfl).sub
        ((hJm a).mono (𝓕.le a) le_rfl))).add
        (measurable_const.mul ((Q61b.int_meas' hgp ha).mono (𝓕.le b) le_rfl))))
  -- grid approximations from above
  set p : ℕ → ℕ → ℝ≥0 := fun n j => Grid.gp t T (n + 1) j with hp
  have hlast : ∀ n, p n (n + 1) = T := fun n => Grid.gp_last (Nat.succ_ne_zero n) ht
  have hpmono : ∀ n {i j : ℕ}, i ≤ j → p n i ≤ p n j := fun n i j h => Grid.gp_mono ht h
  have hexσ : ∀ n ω, ∃ j, σ ω ≤ p n j := fun n ω => ⟨n + 1, by rw [hlast]; exact (hσρ ω).trans (hρT ω)⟩
  have hexρ : ∀ n ω, ∃ j, ρ ω ≤ p n j := fun n ω => ⟨n + 1, by rw [hlast]; exact hρT ω⟩
  obtain ⟨σN, hσN⟩ : ∃ σN : ℕ → Ω → ℕ, σN = fun n ω => Nat.find (hexσ n ω) := ⟨_, rfl⟩
  obtain ⟨ρN, hρN⟩ : ∃ ρN : ℕ → Ω → ℕ, ρN = fun n ω => Nat.find (hexρ n ω) := ⟨_, rfl⟩
  have hfind : ∀ (x : ℝ≥0) n (hx : ∃ j, x ≤ p n j) j, Nat.find hx ≤ j ↔ x ≤ p n j := by
    intro x n hx j
    rw [Nat.find_le_iff]
    constructor
    · rintro ⟨m, hm, h⟩; exact h.trans (hpmono n hm)
    · intro h; exact ⟨j, le_rfl, h⟩
  have hσle : ∀ n ω j, σN n ω ≤ j ↔ σ ω ≤ p n j := fun n ω j => by
    rw [hσN]; exact hfind _ n _ j
  have hρle : ∀ n ω j, ρN n ω ≤ j ↔ ρ ω ≤ p n j := fun n ω j => by
    rw [hρN]; exact hfind _ n _ j
  have heqset : ∀ (f : Ω → ℕ) (x : Ω → ℝ≥0) n, (∀ ω j, f ω ≤ j ↔ x ω ≤ p n j) → ∀ i,
      {ω | f ω = i + 1} = {ω | x ω ≤ p n (i + 1)} \ {ω | x ω ≤ p n i} := by
    intro f x n hf i
    ext ω
    simp only [mem_setOf_eq, mem_diff]
    rw [← hf ω (i + 1), ← hf ω i]
    omega
  have heqset0 : ∀ (f : Ω → ℕ) (x : Ω → ℝ≥0) n, (∀ ω j, f ω ≤ j ↔ x ω ≤ p n j) →
      {ω | f ω = 0} = {ω | x ω ≤ p n 0} := by
    intro f x n hf
    ext ω
    simp only [mem_setOf_eq]
    rw [← hf ω 0]
    omega
  have hσNm : ∀ n j, MeasurableSet[𝓕 (p n j)] {ω | σN n ω = j} := by
    intro n j
    cases j with
    | zero => rw [heqset0 (σN n) σ n (hσle n)]; exact hσm _
    | succ i =>
      rw [heqset (σN n) σ n (hσle n) i]
      exact (hσm _).diff ((𝓕.mono (hpmono n (Nat.le_succ i))) _ (hσm _))
  have hρNm : ∀ n j, MeasurableSet[𝓕 (p n j)] {ω | ρN n ω = j} := by
    intro n j
    cases j with
    | zero => rw [heqset0 (ρN n) ρ n (hρle n)]; exact hρm _
    | succ i =>
      rw [heqset (ρN n) ρ n (hρle n) i]
      exact (hρm _).diff ((𝓕.mono (hpmono n (Nat.le_succ i))) _ (hρm _))
  have hAN : ∀ n j, MeasurableSet[𝓕 (p n j)] (A ∩ {ω | σN n ω = j}) := by
    intro n j
    cases j with
    | zero => rw [heqset0 (σN n) σ n (hσle n)]; exact hA _
    | succ i =>
      rw [heqset (σN n) σ n (hσle n) i, ← inter_diff_assoc]
      exact (hA _).diff ((𝓕.mono (hpmono n (Nat.le_succ i))) _ (hσm _))
  have hσρN : ∀ n ω, σN n ω ≤ ρN n ω := fun n ω =>
    (hσle n ω _).2 ((hσρ ω).trans ((hρle n ω _).1 le_rfl))
  have hρNle : ∀ n ω, ρN n ω ≤ n + 1 := fun n ω => (hρle n ω _).2 (by rw [hlast]; exact hρT ω)
  -- the grid inequality
  have hn : ∀ n, ∫⁻ ω in A, D ω * E (p n (σN n ω)) (p n (ρN n ω)) ω ∂P ≤ ∫⁻ ω in A, D ω ∂P := by
    intro n
    have h := DynPrincipalAgent.HJB.girsanov_exp_opt_grid S t T ht α Z g I J Ka Kz l hKa hKz hα hZ
      hI hJ hg hgi hgp (n + 1) (σN n) (ρN n) (hσρN n) (hρNle n) (hσNm n) (hρNm n) A (hAN n)
    rw [hD, hE]; exact h
  -- measurability of the approximations
  have hσNm' : ∀ n, Measurable (σN n) := fun n =>
    measurable_to_countable' fun j => (𝓕.le _) _ (hσNm n j)
  have hρNm' : ∀ n, Measurable (ρN n) := fun n =>
    measurable_to_countable' fun j => (𝓕.le _) _ (hρNm n j)
  have hFm : ∀ n, Measurable (fun ω => D ω * E (p n (σN n ω)) (p n (ρN n ω)) ω) := by
    intro n
    have hf : Measurable (fun x : Ω × (ℕ × ℕ) => E (p n x.2.1) (p n x.2.2) x.1) :=
      measurable_from_prod_countable_left (f := fun x : Ω × (ℕ × ℕ) => E (p n x.2.1) (p n x.2.2) x.1)
        (fun ij => hEm' (p n ij.1) (p n ij.2) (Grid.le_gp ij.1))
    have h3 : Measurable (fun ω => (ω, (σN n ω, ρN n ω))) :=
      measurable_id.prodMk ((hσNm' n).prodMk (hρNm' n))
    have h4 := Measurable.comp (g := fun x : Ω × (ℕ × ℕ) => E (p n x.2.1) (p n x.2.2) x.1)
      (f := fun ω => (ω, (σN n ω, ρN n ω))) hf h3
    exact hDm.mul h4
  -- pointwise convergence of the grid times
  have hgrid : ∀ (f : ℕ → Ω → ℕ) (x : Ω → ℝ≥0), (∀ n ω j, f n ω ≤ j ↔ x ω ≤ p n j) →
      (∀ ω, t ≤ x ω) → ∀ ω, Tendsto (fun n => p n (f n ω)) atTop (𝓝 (x ω)) := by
    intro f x hf htx ω
    have hlow : ∀ n, x ω ≤ p n (f n ω) := fun n => (hf n ω _).1 le_rfl
    have hup : ∀ n, (p n (f n ω) : ℝ) ≤ x ω + ((T : ℝ) - t) / (n + 1) := by
      intro n
      rcases Nat.eq_zero_or_pos (f n ω) with h0 | hpos
      · rw [h0]
        have : p n 0 = t := Grid.gp_zero
        rw [this]
        have h2 : (0 : ℝ) ≤ ((T : ℝ) - t) / (n + 1) :=
          div_nonneg (sub_nonneg.2 (by exact_mod_cast ht)) (by positivity)
        have h3 : (t : ℝ) ≤ x ω := by exact_mod_cast htx ω
        linarith
      · obtain ⟨k, hk⟩ : ∃ k, f n ω = k + 1 := ⟨f n ω - 1, by omega⟩
        have hnot : ¬ x ω ≤ p n k := fun h => by
          have := (hf n ω k).2 h; omega
        have h1 : (p n k : ℝ) < x ω := by exact_mod_cast not_le.1 hnot
        rw [hk]
        have h2 := Grid.gp_succ (N := n + 1) ht k
        simp only [hp]
        push_cast at h2 ⊢
        rw [h2]
        linarith
    have hlim : Tendsto (fun n : ℕ => (x ω : ℝ) + ((T : ℝ) - t) / (n + 1)) atTop (𝓝 (x ω)) := by
      have h1 : Tendsto (fun n : ℕ => ((T : ℝ) - t) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((T : ℝ) - t)
      have h2 := (tendsto_const_nhds (x := (x ω : ℝ))).add h1
      simp only [add_zero] at h2
      refine h2.congr fun n => ?_
      ring
    rw [← NNReal.tendsto_coe]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => by exact_mod_cast hlow n) hup
  have hσlim := hgrid σN σ hσle htσ
  have hρlim := hgrid ρN ρ hρle (fun ω => (htσ ω).trans (hσρ ω))
  -- convergence of the integrands
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => D ω * E (p n (σN n ω)) (p n (ρN n ω)) ω) atTop
      (𝓝 (D ω * E (σ ω) (ρ ω) ω)) := by
    filter_upwards [hJc, hgi] with ω hJω hgω
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by rw [hD]; exact ENNReal.ofReal_ne_top))
    have hmem : ∀ n j, j ≤ n + 1 → p n j ∈ Icc t T := fun n j hj =>
      ⟨Grid.le_gp _, Grid.gp_le ht hj⟩
    have hJσ : Tendsto (fun n => J (p n (σN n ω)) ω) atTop (𝓝 (J (σ ω) ω)) :=
      ((hJω (σ ω) ⟨htσ ω, (hσρ ω).trans (hρT ω)⟩).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨hσlim ω, Eventually.of_forall fun n =>
          hmem n _ ((hσρN n ω).trans (hρNle n ω))⟩)
    have hJρ : Tendsto (fun n => J (p n (ρN n ω)) ω) atTop (𝓝 (J (ρ ω) ω)) :=
      ((hJω (ρ ω) ⟨(htσ ω).trans (hσρ ω), hρT ω⟩).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨hρlim ω, Eventually.of_forall fun n => hmem n _ (hρNle n ω)⟩)
    have hint := int_tendsto (g := fun r => g r.toNNReal ω) hgω
      (a := fun n => (p n (σN n ω) : ℝ)) (b := fun n => (p n (ρN n ω) : ℝ))
      (fun n => NNReal.coe_le_coe.2 (Grid.le_gp _))
      (fun n => NNReal.coe_le_coe.2 (hpmono n (hσρN n ω)))
      (fun n => NNReal.coe_le_coe.2 (Grid.gp_le ht (hρNle n ω)))
      (NNReal.tendsto_coe.2 (hσlim ω)) (NNReal.tendsto_coe.2 (hρlim ω))
      (NNReal.coe_le_coe.2 (htσ ω)) (NNReal.coe_le_coe.2 (hσρ ω)) (NNReal.coe_le_coe.2 (hρT ω))
    have hexp := ((hJρ.sub hJσ).const_mul (-l)).add (hint.const_mul l)
    rw [hE]
    exact ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp hexp)
  -- Fatou
  calc ∫⁻ ω in A, D ω * E (σ ω) (ρ ω) ω ∂P
      = ∫⁻ ω in A, liminf (fun n => D ω * E (p n (σN n ω)) (p n (ρN n ω)) ω) atTop ∂P := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hconv] with ω hω
        exact hω.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω in A, D ω * E (p n (σN n ω)) (p n (ρN n ω)) ω ∂P) atTop :=
        lintegral_liminf_le' fun n => (hFm n).aemeasurable
    _ ≤ ∫⁻ ω in A, D ω ∂P := liminf_le_of_frequently_le' (Frequently.of_forall hn)

end Q61c
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (α Z g I J : ℝ≥0 → Ω → ℝ) (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hJc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t T))
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (hgp : IsStronglyProgressive (S.filt t) (startAt t g))
    (σ ρ : Ω → ℝ≥0) (htσ : ∀ ω, t ≤ σ ω) (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ T)
    (hσm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | σ ω ≤ s})
    (hρm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | ρ ω ≤ s})
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω ≤ s})) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J (ρ ω) ω - J (σ ω) ω) +
        l * ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω)) ∂S.P ≤
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) ∂S.P :=
  DynPrincipalAgent.HJB.Q61c.opt_cont S t T ht α Z g I J Ka Kz l hKa hKz hα hZ hI hJ hJc hg hgi hgp σ ρ htσ hσρ hρT hσm hρm A hA
