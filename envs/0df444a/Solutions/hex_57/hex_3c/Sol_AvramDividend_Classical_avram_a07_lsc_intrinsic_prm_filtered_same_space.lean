-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_intrinsic_prm_filtered_same_space
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:38:30.123068+00:00
-- url     : https://prove2.me/submissions/61b24987-933d-4204-bc3c-b0018a581978

import Theorems.hex_fb.hex_f7.Thm_AvramDividend_Classical_avram_a07_lsc_intrinsic_jump_measure_real_time_kernel
import Theorems.hex_98.hex_cd.Thm_AvramDividend_Classical_avram_a07_lsc_real_kernel_support
import Theorems.hex_35.hex_37.Thm_AvramDividend_Classical_avram_wave7_06_original_separated_negative_band_count_finite_every_path
import Theorems.hex_40.hex_08.Thm_AvramDividend_Classical_avram_a20_original_borel_past_count_raw_measurable
import Theorems.hex_c8.hex_fa.Thm_AvramDividend_Classical_avram_ja18h_original_future_path_indep_rightcont
import Theorems.hex_d9.hex_b9.Thm_AvramDividend_Classical_avram_wave7_01_original_intrinsic_marked_future_extractor_and_levy_rate
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_79.hex_75.Def_LevyStochCalc_Poisson_Filtered_F000
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory MeasurableSpace Set
open scoped NNReal ENNReal
noncomputable section

open AvramDividend.Classical
/-- Extend prefix evaluations to the finite rectangular restriction. -/
private theorem a07_finite_rectangle {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure (ℝ × ℝ)) (s t : ℝ) (B : Set ℝ)
    (hB : MeasurableSet B)
    (hf : ∀ ω, M ω (Ioc s t ×ˢ B) < ⊤)
    (hRect : ∀ u : ℝ, u ≤ t → ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun ω => M ω (Ioc s u ×ˢ A))) :
    Measurable (fun ω => (M ω).restrict (Ioc s t ×ˢ B)) := by
  let C : Set (Set ℝ) := range Iic
  let D : Set (Set ℝ) := {A | MeasurableSet A}
  let S : Set (Set (ℝ × ℝ)) := image2 (· ×ˢ ·) C D
  have hspan : IsCountablySpanning C := by
    refine ⟨fun n : ℕ => Iic (n : ℝ), fun n => ⟨(n : ℝ),rfl⟩, ?_⟩
    ext r
    simp only [mem_iUnion,mem_Iic,mem_univ,iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨n,hn.le⟩
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) = generateFrom S :=
    (generateFrom_eq_prod (borel_eq_generateFrom_Iic ℝ).symm
      generateFrom_measurableSet hspan isCountablySpanning_measurableSet).symm
  have hpi : IsPiSystem S := isPiSystem_Iic.prod isPiSystem_measurableSet
  let (ω : Ω) : IsFiniteMeasure ((M ω).restrict (Ioc s t ×ˢ B)) :=
    ⟨by simpa using hf ω⟩
  apply Measurable.measure_of_isPiSystem hgen hpi
  · rintro _ ⟨L,⟨u,rfl⟩,A,hA,rfl⟩
    change MeasurableSet A at hA
    simp only [Measure.restrict_apply (measurableSet_Iic.prod hA),prod_inter_prod]
    have heq : Iic u ∩ Ioc s t = Ioc s (min u t) := by
      ext r
      simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
      tauto
    rw [heq]
    exact hRect (min u t) (min_le_right _ _) (A ∩ B) (hA.inter hB)
  · simpa using hRect t le_rfl B hB

private theorem a07_window {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure (ℝ × ℝ)) (s : ℝ) (T : ℕ → ℝ)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hTmono : Monotone T) (hBmono : Monotone B)
    (hf : ∀ n ω, M ω (Ioc s (T n) ×ˢ B n) < ⊤)
    (hRect : ∀ n (u : ℝ), u ≤ T n → ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun ω => M ω (Ioc s u ×ˢ A))) :
    Measurable (fun ω => (M ω).restrict (⋃ n, Ioc s (T n) ×ˢ B n)) := by
  let W : ℕ → Set (ℝ × ℝ) := fun n => Ioc s (T n) ×ˢ B n
  have hWm (n : ℕ) : MeasurableSet (W n) := measurableSet_Ioc.prod (hB n)
  have hWmono : Monotone W := fun i j hij =>
    Set.prod_mono (Ioc_subset_Ioc_right (hTmono hij)) (hBmono hij)
  have hRestr (n : ℕ) : Measurable (fun ω => (M ω).restrict (W n)) :=
    a07_finite_rectangle M s (T n) (B n) (hB n) (hf n) (hRect n)
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hMon : Monotone (fun n => A ∩ W n) :=
    fun i j hij => inter_subset_inter_right _ (hWmono hij)
  have heq : (fun ω => (M ω).restrict (⋃ n, W n) A) =
      fun ω => ⨆ n, (M ω).restrict (W n) A := by
    funext ω
    simp only [Measure.restrict_apply hA,inter_iUnion]
    rw [hMon.measure_iUnion]
  change Measurable (fun ω => (M ω).restrict (⋃ n, W n) A)
  rw [heq]
  exact Measurable.iSup fun n => (Measure.measurable_coe hA).comp (hRestr n)

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) [SigmaFinite X.ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P X.ν)
    (hN : ∀ ω, N.N ω =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))).map
        (fun p : ℝ≥0 × ℝ => ((p.1 : ℝ), p.2)))) :
    ∃ Fr : Filtration ℝ mΩ,
      (∀ t : ℝ, Fr t = 𝓕.rightCont t.toNNReal) ∧
      LevyStochCalc.Poisson.IsPoissonFiltration N Fr := by
  classical
  obtain ⟨κ,hκfinite,hκeq,hκrect⟩ :=
    avram_a07_lsc_intrinsic_jump_measure_real_time_kernel X
  have hκN (ω : Ω) : N.N ω = κ ω := (hN ω).trans (hκeq ω).symm
  have hSupport (ω : Ω) :
      N.N ω (Iic (0 : ℝ) ×ˢ univ) = 0 ∧
      N.N ω (univ ×ˢ Ici (0 : ℝ)) = 0 := by
    rw [hN]
    exact avram_a07_lsc_real_kernel_support X ω
  let B : ℕ → Set ℝ := fun n => Iic (-(1 / ((n : ℝ)+1)))
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_Iic
  have hBmono : Monotone B := by
    intro i j hij
    apply Iic_subset_Iic.mpr
    have hh : (i : ℝ)+1 ≤ (j : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hij
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) hh)
  have hBcover : (⋃ n, B n) = Iio (0 : ℝ) := by
    ext y
    simp only [mem_iUnion, B, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (neg_lt_zero.mpr (by positivity))
    · intro hy
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hy)
      exact ⟨n,by linarith⟩
  have hfinite (s t : ℝ≥0) (n : ℕ) (ω : Ω) :
      N.N ω (Ioc (s : ℝ) (t : ℝ) ×ˢ B n) < ⊤ := by
    rw [hκN, hκrect s t (B n) (hB n)]
    have hh := avram_wave7_06_original_separated_negative_band_count_finite_every_path
      X ω t n
    exact (measure_mono (Set.prod_mono (Ioc_subset_Ioc_left (by positivity : 0 ≤ s))
      (Subset.rfl))).trans_lt hh
  have hreal (s : ℝ≥0) (u : ℝ) :
      Ioc (s : ℝ) u = Ioc (s : ℝ) (u.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal']
    ext r
    simp only [mem_Ioc]
    by_cases hu : 0 ≤ u
    · rw [max_eq_left hu]
    · rw [max_eq_right (le_of_not_ge hu)]
      have hs := NNReal.coe_nonneg s
      constructor <;> intro h <;> exfalso <;> linarith [h.1,h.2]
  have hPastPrefix (t : ℝ≥0) (u : ℝ) (hu : u ≤ (t : ℝ))
      (A : Set ℝ) (hA : MeasurableSet A) :
      Measurable[𝓕.rightCont t] (fun ω => N.N ω (Ioc 0 u ×ˢ A)) := by
    have ht : u.toNNReal ≤ t := by
      exact_mod_cast (max_le hu (NNReal.coe_nonneg t) :
        max u 0 ≤ (t : ℝ))
    have heq : (fun ω => N.N ω (Ioc 0 u ×ˢ A)) =
        (fun ω => ((Measure.count.restrict {v : ℝ≥0 |
          0 < v ∧ X.X v ω - Function.leftLim (fun w : ℝ≥0 => X.X w ω) v ≠ 0}).map
          (fun v : ℝ≥0 => (v, X.X v ω -
            Function.leftLim (fun w : ℝ≥0 => X.X w ω) v))) (Ioc 0 u.toNNReal ×ˢ A)) := by
      funext ω
      rw [hκN,show Ioc (0 : ℝ) u = Ioc ((0 : ℝ≥0) : ℝ) (u.toNNReal : ℝ) from hreal 0 u]
      exact hκrect 0 u.toNNReal A hA ω
    rw [heq]
    exact (avram_a20_original_borel_past_count_raw_measurable X u.toNNReal A hA).mono
      ((𝓕.mono ht).trans (𝓕.le_rightCont t)) le_rfl
  let Fr : Filtration ℝ mΩ := {
    seq := fun t => 𝓕.rightCont t.toNNReal
    mono' := fun s t hst => 𝓕.rightCont.mono (Real.toNNReal_le_toNNReal hst)
    le' := fun t => 𝓕.rightCont.le _
  }
  refine ⟨Fr, fun _ => rfl, ⟨?_,?_⟩⟩
  · intro t A hSub hA
    change Measurable[𝓕.rightCont t.toNNReal] (fun ω => N.N ω A)
    by_cases ht : 0 ≤ t
    · have ht' : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
      have hF (n : ℕ) (ω : Ω) : N.N ω (Ioc 0 t ×ˢ B n) < ⊤ := by
        simpa only [NNReal.coe_zero, ht'] using hfinite 0 t.toNNReal n ω
      have hm := @a07_window Ω (𝓕.rightCont t.toNNReal) N.N 0
        (fun _ => t) B hB (fun _ _ _ => le_rfl) hBmono hF
        (fun _ u hu A hA => hPastPrefix t.toNNReal u (by rw [ht']; exact hu) A hA)
      have hUnion : (⋃ n, Ioc (0 : ℝ) t ×ˢ B n) =
          Ioc (0 : ℝ) t ×ˢ Iio (0 : ℝ) := by rw [← prod_iUnion,hBcover]
      rw [hUnion] at hm
      have hEq : (fun ω => N.N ω A) =
          (fun ω => (N.N ω).restrict (Ioc (0 : ℝ) t ×ˢ Iio (0 : ℝ)) A) := by
        funext ω
        rw [Measure.restrict_apply hA]
        let W := Ioc (0 : ℝ) t ×ˢ Iio (0 : ℝ)
        let Bad := (Iic (0 : ℝ) ×ˢ (univ : Set ℝ)) ∪
          ((univ : Set ℝ) ×ˢ Ici (0 : ℝ))
        have hBad : N.N ω Bad = 0 := by
          apply le_antisymm _ bot_le
          calc
            _ ≤ N.N ω (Iic (0 : ℝ) ×ˢ univ) + N.N ω (univ ×ˢ Ici (0 : ℝ)) :=
              measure_union_le _ _
            _ = 0 := by rw [(hSupport ω).1,(hSupport ω).2,add_zero]
        have hCover : A ⊆ (A ∩ W) ∪ Bad := by
          intro p hp
          have hh := hSub hp
          change p.1 ≤ t ∧ p.2 ∈ (univ : Set ℝ) at hh
          by_cases htime : 0 < p.1
          · by_cases hmark : p.2 < 0
            · exact Or.inl ⟨hp,⟨⟨htime,hh.1⟩,hmark⟩⟩
            · exact Or.inr (Or.inr ⟨mem_univ _,le_of_not_gt hmark⟩)
          · exact Or.inr (Or.inl ⟨le_of_not_gt htime,mem_univ _⟩)
        change N.N ω A = N.N ω (A ∩ W)
        apply le_antisymm _ (measure_mono inter_subset_left)
        calc
          _ ≤ N.N ω ((A ∩ W) ∪ Bad) := measure_mono hCover
          _ ≤ N.N ω (A ∩ W) + N.N ω Bad := measure_union_le _ _
          _ = _ := by rw [hBad,add_zero]
      rw [hEq]
      exact (Measure.measurable_coe hA).comp hm
    · have hz : ∀ ω, N.N ω A = 0 := by
        intro ω
        have hSub' : A ⊆ Iic (0 : ℝ) ×ˢ univ :=
          hSub.trans (Set.prod_mono (Iic_subset_Iic.mpr (le_of_not_ge ht)) Subset.rfl)
        exact le_antisymm ((measure_mono hSub').trans_eq (hSupport ω).1) bot_le
      simp only [hz]
      exact measurable_const
  · intro s hs
    let r := s.toNNReal
    have hr : (r : ℝ) = s := Real.coe_toNNReal s hs
    let F : Ω → ℝ≥0 → ℝ := fun ω u => X.X (r+u) ω-X.X r ω
    have hind : Indep (𝓕.rightCont r) (MeasurableSpace.comap F inferInstance) P :=
      avram_ja18h_original_future_path_indep_rightcont X r
    have hFm : Measurable[(MeasurableSpace.comap F inferInstance)] F := Measurable.of_comap_le le_rfl
    have hFuturePrefix (u : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
        Measurable[(MeasurableSpace.comap F inferInstance)] (fun ω => N.N ω (Ioc s u ×ˢ A)) := by
      by_cases hu : r ≤ u.toNNReal
      · obtain ⟨G,hG,hEq,_⟩ :=
          avram_wave7_01_original_intrinsic_marked_future_extractor_and_levy_rate
            X r u.toNNReal hu A hA
        have hh : (fun ω => N.N ω (Ioc s u ×ˢ A)) = G ∘ F := by
          funext ω
          rw [hκN,← hr,hreal,hκrect r u.toNNReal A hA]
          exact hEq ω
        rw [hh]
        exact hG.comp hFm
      · have hle : u ≤ s := by
          have hh : (u.toNNReal : ℝ) ≤ (r : ℝ) :=
            NNReal.coe_le_coe.mpr (le_of_not_ge hu)
          rw [Real.coe_toNNReal',hr] at hh
          exact (le_max_left _ _).trans hh
        have hEmpty : Ioc s u = ∅ := Ioc_eq_empty (not_lt.mpr hle)
        simp [hEmpty]
    let T : ℕ → ℝ := fun n => s+(n : ℝ)+1
    have hTmono : Monotone T := by
      intro i j hij
      dsimp [T]
      have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    have hFin (n : ℕ) (ω : Ω) : N.N ω (Ioc s (T n) ×ˢ B n) < ⊤ := by
      have ht : 0 ≤ T n := by dsimp [T]; positivity
      simpa only [hr, Real.coe_toNNReal (T n) ht] using hfinite r (T n).toNNReal n ω
    have hm := @a07_window Ω (MeasurableSpace.comap F inferInstance) N.N s T B hB hTmono hBmono hFin
      (fun _ u _ A hA => hFuturePrefix u A hA)
    have hUnion : (⋃ n, Ioc s (T n) ×ˢ B n) =
        Ioi s ×ˢ Iio (0 : ℝ) := by
      ext p
      simp only [mem_iUnion,mem_prod,mem_Ioc,mem_Ioi,mem_Iio]
      constructor
      · rintro ⟨n,hn,hmark⟩
        have hm' : p.2 ∈ Iio (0 : ℝ) := by
          rw [← hBcover]
          exact mem_iUnion.mpr ⟨n,hmark⟩
        exact ⟨hn.1,hm'⟩
      · rintro ⟨ht,hmark⟩
        obtain ⟨i,hi⟩ := exists_nat_gt (p.1-s)
        have hh : p.2 ∈ ⋃ n, B n := by rw [hBcover]; exact hmark
        obtain ⟨j,hj⟩ := mem_iUnion.mp hh
        refine ⟨max i j,⟨ht,?_⟩,hBmono (le_max_right _ _) hj⟩
        have ht' : p.1 ≤ T i := by dsimp [T]; linarith
        exact ht'.trans (hTmono (le_max_left _ _))
    rw [hUnion] at hm
    change Indep (𝓕.rightCont r) _ P
    apply indep_of_indep_of_le_right hind
    refine iSup_le fun A => iSup_le fun hA => ?_
    obtain ⟨hSub,hAm⟩ := hA
    have hEq : (fun ω => N.N ω A) =
        (fun ω => (N.N ω).restrict (Ioi s ×ˢ Iio (0 : ℝ)) A) := by
      funext ω
      rw [Measure.restrict_apply hAm]
      let W := Ioi s ×ˢ Iio (0 : ℝ)
      have hCover : A ⊆ (A ∩ W) ∪ (univ ×ˢ Ici (0 : ℝ)) := by
        intro p hp
        have htime := (hSub hp).1
        by_cases hmark : p.2 < 0
        · exact Or.inl ⟨hp,⟨htime,hmark⟩⟩
        · exact Or.inr ⟨mem_univ _,le_of_not_gt hmark⟩
      change N.N ω A = N.N ω (A ∩ W)
      apply le_antisymm _ (measure_mono inter_subset_left)
      calc
        _ ≤ N.N ω ((A ∩ W) ∪ (univ ×ˢ Ici (0 : ℝ))) := measure_mono hCover
        _ ≤ N.N ω (A ∩ W) + N.N ω (univ ×ˢ Ici (0 : ℝ)) := measure_union_le _ _
        _ = _ := by rw [(hSupport ω).2,add_zero]
    apply Measurable.comap_le
    rw [hEq]
    exact (Measure.measurable_coe hAm).comp hm
