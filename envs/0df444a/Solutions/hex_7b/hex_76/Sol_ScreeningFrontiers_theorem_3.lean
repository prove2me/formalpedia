-- Prove2me | solution 1 for ScreeningFrontiers.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:59:34.325484+00:00
-- url     : https://prove2.me/submissions/fe319a3f-bbb3-4365-8219-c2cbccf28c58

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Theorems.hex_0b.hex_7d.Thm_ScreeningFrontiers_core_det
import Theorems.hex_ad.hex_e8.Thm_ScreeningFrontiers_core_stoch
import Theorems.hex_46.hex_da.Thm_ScreeningFrontiers_adj_lotteries_total
import Theorems.hex_ee.hex_a8.Thm_ScreeningFrontiers_oie_facts
import Theorems.hex_cd.hex_58.Thm_ScreeningFrontiers_oie_cover
import Theorems.hex_5d.hex_34.Thm_ScreeningFrontiers_density_type_dist

open MeasureTheory Set ScreeningFrontiers

lemma sf1_Ioo_dense (tl th : ℝ) (htl : tl < th) :
    ∀ t ∈ Icc tl th, ∀ ε > 0, ∃ s ∈ Ioo tl th, |s - t| < ε := by
  intro t ht ε hε
  obtain ⟨κ, hκ0, hκ1, hκε⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ * (th - tl) < ε := by
    refine ⟨min 1 (ε / (2 * (th - tl))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc min 1 (ε / (2 * (th - tl))) * (th - tl) ≤ ε / (2 * (th - tl)) * (th - tl) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = ε / 2 := by have : th - tl ≠ 0 := by linarith
                      field_simp
      _ < ε := by linarith
  refine ⟨(1 - κ) * t + κ * ((tl + th) / 2), ⟨?_, ?_⟩, ?_⟩
  · nlinarith [ht.1, ht.2]
  · nlinarith [ht.1, ht.2]
  · have : (1 - κ) * t + κ * ((tl + th) / 2) - t = κ * ((tl + th) / 2 - t) := by ring
    rw [this, abs_mul, abs_of_pos hκ0]
    have h2 : |(tl + th) / 2 - t| ≤ th - tl := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    calc κ * |(tl + th) / 2 - t| ≤ κ * (th - tl) := mul_le_mul_of_nonneg_left h2 hκ0.le
      _ < ε := hκε

lemma sf1_vmono {X : Type*} [TopologicalSpace X] (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ)
    (hM : IsScreeningModel tl th o v vt) : ∀ x, MonotoneOn (v x) (Icc tl th) := by
  intro x
  by_cases hx : x = o
  · subst hx; intro a _ b _ _; simp [hM.2.2.1]
  · exact (hM.2.2.2.2.2.2 x hx).monotoneOn

lemma sf3_GF_core {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (x0 : X) (v : X → ℝ → ℝ) (tl th : ℝ) (htl : tl ≤ th) (Xs : Set X) (r : X → X → Prop)
    (A : Set (ProbabilityMeasure X)) (hGF : IsGeneralizedFrontierWith v tl th Xs r A) :
    Xs.Nonempty ∧ (∀ a ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A, IsLotteryOn Xs a) ∧
    (∀ a ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A,
      ∀ b ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A, stLE r Xs a b ∨ stLE r Xs b a) ∧
    (∀ x : X, ∀ t ∈ Icc tl th, ∃ a ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A,
      lotteryValue v a t = v x t ∧ ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s) := by
  obtain ⟨hcpt, htot, hAc, hAY, hAtot, hcov, hsid⟩ := hGF
  have hcov' : ∀ x : X, ∀ t ∈ Icc tl th, ∃ a ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A,
      lotteryValue v a t = v x t ∧ ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s := by
    intro x t ht
    obtain ⟨a, ha, hsc⟩ := hcov x t ht
    exact ⟨a, ⟨a, ha, rfl⟩, le_antisymm ((hsc t ht).1 le_rfl) ((hsc t ht).2 le_rfl),
      fun s hs hts => (hsc s hs).1 hts⟩
  refine ⟨?_, ?_, ?_, hcov'⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨a, ⟨a', ha', rfl⟩, -⟩ := hcov' x0 tl ⟨le_rfl, htl⟩
    have h0 := hAY a' ha'
    rw [hne, Set.compl_empty] at h0
    simp at h0
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨inferInstance, hAY a ha⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hAtot a ha b hb

theorem solution {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (Xs : Set X) (hXs : IsGeneralizedFrontier v tl th Xs)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam) :
    OptimalMenu v (Icc tl th) univ (densityMeasure tl th f) lam (insert o Xs) ∧
      (HasOIE v vt tl th (insert o Xs) →
        OptimalAmongStochastic v (Icc tl th) univ (densityMeasure tl th f) lam (insert o Xs)) := by
  obtain ⟨r, A, hGF⟩ := hXs
  have hGF' := hGF
  obtain ⟨hcpt, htot, hAc, hAY, hAtot, hcov, hsid⟩ := hGF'
  obtain ⟨hne, hlotA, htotA, hcovA⟩ := sf3_GF_core o v tl th hM.1.le Xs r A hGF
  obtain ⟨hμ, hμ0⟩ := density_type_dist tl th f hf
  constructor
  · obtain ⟨m, hm, hopt⟩ := core_det tl th hM.1 v hM.2.2.2.1 (sf1_vmono tl th o v vt hM) Xs hcpt
      hne r htot hsid _ hlotA htotA (Icc tl th) subset_rfl
      (fun t ht ε hε => ⟨t, ht, by simpa using hε⟩) hcovA _ hμ (by simp) lam hlam
    refine ⟨m, ?_, hopt⟩
    obtain ⟨h1, h2, h3, h4⟩ := hm
    exact ⟨h1, fun t ht => ⟨Or.inr (h2 t ht).1, trivial⟩, h3, h4⟩
  · intro hOIE
    have hcptY : IsCompact (insert o Xs) := hcpt.insert o
    obtain ⟨htotY, -, hsidY⟩ := oie_facts tl th o v vt hM (insert o Xs) (mem_insert _ _) hOIE
    obtain ⟨hlot, hAtot2⟩ := adj_lotteries_total (surplusLE v tl th) (insert o Xs) htotY
    refine core_stoch tl th hM.1 v hM.2.2.2.1 (sf1_vmono tl th o v vt hM) (insert o Xs) hcptY
      ⟨o, mem_insert _ _⟩ (surplusLE v tl th) htotY hsidY _ hlot hAtot2 (Ioo tl th)
      Ioo_subset_Icc_self (sf1_Ioo_dense tl th hM.1) ?_ _ hμ hμ0 lam hlam
    intro c hc t ht
    refine oie_cover tl th o v vt hM (insert o Xs) hcptY (mem_insert _ _) hOIE t ht c hc ?_
    intro x
    obtain ⟨a, ha, h1, h2⟩ := hcovA x t (Ioo_subset_Icc_self ht)
    obtain ⟨hlp, hY0⟩ := hlotA a ha
    refine ⟨a, ⟨hlp, ?_⟩, h1, h2⟩
    exact measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_insert o Xs)) hY0
