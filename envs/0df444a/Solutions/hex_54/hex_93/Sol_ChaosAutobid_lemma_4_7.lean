-- Prove2me | solution 1 for ChaosAutobid.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:38:54.433997+00:00
-- url     : https://prove2.me/submissions/77f4ca8c-d354-4db3-8c13-4cda257dfea6

import Mathlib
import Definitions.hex_0f.hex_52.Def_ChaosAutobid_Model

namespace ChaosAutobid.E47
open ChaosAutobid MeasureTheory Filter Topology Set

section
variable (h : ℝ → ℝ) (hd : DifferentiableOn ℝ h (Set.Ici 0))
    (hinc : MonotoneOn h (Set.Ico 0 1)) (hdec : AntitoneOn h (Set.Ioi 1))
    (h2 : DifferentiableAt ℝ (deriv h) 1)
include hd

lemma hda (p : ℝ) (hp : 0 < p) : HasDerivAt h (deriv h p) p :=
  ((hd p (le_of_lt hp)).differentiableAt (Ici_mem_nhds hp)).hasDerivAt

include hinc in
lemma dnonneg (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : 0 ≤ deriv h p := by
  have := (hinc.mono Ioo_subset_Ico_self).derivWithin_nonneg (x := p)
  rwa [derivWithin_of_isOpen isOpen_Ioo hp] at this

include hdec in
lemma dnonpos (p : ℝ) (hp : 1 < p) : deriv h p ≤ 0 := by
  have := hdec.derivWithin_nonpos (x := p)
  rwa [derivWithin_of_isOpen isOpen_Ioi hp] at this

include hinc hdec h2 in
lemma d1 : deriv h 1 = 0 := by
  have hc : Tendsto (deriv h) (𝓝 1) (𝓝 (deriv h 1)) := h2.continuousAt.tendsto
  apply le_antisymm
  · apply le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
    exact Filter.eventually_of_mem self_mem_nhdsWithin (fun p hp => dnonpos h hd hdec p hp)
  · apply ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
    exact Filter.eventually_of_mem (Ioo_mem_nhdsLT one_pos) (fun p hp => dnonneg h hd hinc p hp)

include hinc hdec in
lemma dint (b : ℝ) : IntegrableOn (deriv h) (Icc 0 b) := by
  set B := max b 1
  have hB : 1 ≤ B := le_max_right _ _
  apply IntegrableOn.mono_set _ (Icc_subset_Icc_right (le_max_left b 1))
  have hsub : Icc (0 : ℝ) B ⊆ Icc 0 1 ∪ Icc 1 B := by
    intro x hx
    rcases le_total x 1 with h1 | h1
    · exact Or.inl ⟨hx.1, h1⟩
    · exact Or.inr ⟨h1, hx.2⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact intervalIntegral.integrableOn_deriv_of_nonneg (hd.continuousOn.mono Icc_subset_Ici_self)
      (fun x hx => hda h hd x hx.1) (fun x hx => dnonneg h hd hinc x hx)
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    have := intervalIntegral.integrableOn_deriv_of_nonneg (g := fun x => -h x) (g' := fun x => -deriv h x)
      (a := 1) (b := B)
      ((hd.continuousOn.mono (Icc_subset_Ici_iff (by linarith) |>.2 (by norm_num))).neg)
      (fun x hx => (hda h hd x (by linarith [hx.1])).neg)
      (fun x hx => by have := dnonpos h hd hdec x hx.1; linarith)
    simpa using this.neg
end

/-- the density -/
noncomputable def rho (h : ℝ → ℝ) (p : ℝ) : ℝ :=
  if 0 < p ∧ p ≠ 1 then deriv h p / (1 - p) else 0

end ChaosAutobid.E47

open ChaosAutobid MeasureTheory Filter Topology Set ChaosAutobid.E47 in
theorem solution (h : ℝ → ℝ) (hd : DifferentiableOn ℝ h (Set.Ici 0))
    (hinc : MonotoneOn h (Set.Ico 0 1)) (hdec : AntitoneOn h (Set.Ioi 1)) (h0 : h 0 = 0)
    (h2 : DifferentiableAt ℝ (deriv h) 1) :
    ∃ S : System 1, ∀ m : ℝ, 0 ≤ m → S.utility (fun _ => m) 0 = h m := by
  have hd1 := d1 h hd hinc hdec h2
  -- nonnegativity
  have hnn : ∀ p, 0 ≤ rho h p := by
    intro p; unfold rho
    split_ifs with hp
    · rcases lt_or_gt_of_ne hp.2 with h1 | h1
      · exact div_nonneg (dnonneg h hd hinc p ⟨hp.1, h1⟩) (by linarith)
      · exact div_nonneg_of_nonpos (dnonpos h hd hdec p h1) (by linarith)
    · exact le_rfl
  -- bound near 1
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ p, dist p 1 < ε → p ≠ 1 →
      |deriv h p / (1 - p)| ≤ |deriv (deriv h) 1| + 1 := by
    have ht := (hasDerivAt_iff_tendsto_slope.1 h2.hasDerivAt).norm
    have := ht.eventually (gt_mem_nhds (lt_add_one ‖deriv (deriv h) 1‖))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨ε, hε, hb⟩ := this
    refine ⟨ε, hε, fun p hp hp1 => ?_⟩
    have := hb hp hp1
    rw [slope_def_field, hd1, sub_zero, Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs] at this
    have he : deriv h p / (1 - p) = -(deriv h p / (p - 1)) := by
      have : (1 - p) = -(p - 1) := by ring
      rw [this, div_neg]
    rw [he, abs_neg]; linarith
  set M := |deriv (deriv h) 1| + 1
  set δ := min ε (1 / 2) with hδ
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hbound : ∀ p, |rho h p| ≤ M + |deriv h p| / δ := by
    intro p; unfold rho
    split_ifs with hp
    · by_cases hpd : dist p 1 < ε
      · have := hball p hpd hp.2
        have : 0 ≤ |deriv h p| / δ := by positivity
        linarith
      · have hge : δ ≤ |1 - p| := by
          rw [Real.dist_eq, not_lt] at hpd
          rw [abs_sub_comm]; exact le_trans (min_le_left _ _) hpd
        rw [abs_div]
        have h1 : |deriv h p| / |1 - p| ≤ |deriv h p| / δ :=
          div_le_div_of_nonneg_left (abs_nonneg _) hδpos hge
        have : 0 ≤ M := by positivity
        linarith
    · simp only [abs_zero]; positivity
  have hmeas : Measurable (rho h) := by
    unfold rho
    refine Measurable.ite ?_ ((measurable_deriv h).div (measurable_const.sub measurable_id))
      measurable_const
    exact (measurableSet_Ioi).inter (measurableSet_singleton 1).compl
  have hint : ∀ b : ℝ, IntegrableOn (rho h) (Icc 0 b) := by
    intro b
    have hg : IntegrableOn (fun p => M + |deriv h p| / δ) (Icc 0 b) :=
      (integrableOn_const (by simp)).add ((dint h hd hinc hdec b).abs.div_const δ)
    refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun p => by rw [Real.norm_eq_abs]; exact hbound p)
  let C : Continuum 1 :=
    { owner := 0, density := rho h, density_nonneg := hnn, integrableOn := hint }
  let I : Instance 1 0 :=
    { val := fun _ => Fin.elim0, val_nonneg := fun _ j => Fin.elim0 j,
      reserve := Fin.elim0, reserve_nonneg := fun j => Fin.elim0 j }
  refine ⟨⟨0, I, 1, fun _ => C⟩, fun m hm => ?_⟩
  unfold System.utility
  have hI : I.utility (fun _ => m) 0 = 0 := Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
  simp only [Fin.sum_univ_one]
  rw [hI, zero_add]
  show (if (0 : Fin 1) = 0 then ∫ p in Set.Ico 0 m, (1 - p) * rho h p else 0) = h m
  rw [if_pos rfl, integral_Ico_eq_integral_Ioo]
  have hcongr : ∫ p in Ioo 0 m, (1 - p) * rho h p = ∫ p in Ioo 0 m, deriv h p := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    simp only
    unfold rho
    by_cases hp1 : p = 1
    · rw [hp1, hd1]; simp
    · rw [if_pos ⟨hp.1, hp1⟩]
      have : (1 - p) ≠ 0 := sub_ne_zero.2 (Ne.symm hp1)
      field_simp
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm
    (hd.continuousOn.mono Icc_subset_Ici_self) (fun x hx => hda h hd x hx.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm).2
      ((dint h hd hinc hdec m).mono_set Ioc_subset_Icc_self)), h0, sub_zero]
