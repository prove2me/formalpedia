-- Prove2me | solution 1 for PacketRouting.CongDil.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T03:44:35.187157+00:00
-- url     : https://prove2.me/submissions/c29bea8d-a26d-4063-9248-0efe501a4f85

import Definitions.hex_07.hex_18.Def_PacketRouting_CongDil_Dependence

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (A : Fin m → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (p : ℝ) (b : ℕ) (hp : ∀ i, μ.real (A i) ≤ p)
    (hdep : PacketRouting.CongDil.HasDependenceAtMost μ A b)
    (hb : 1 ≤ b) (h4 : 4 * p * b < 1) :
    0 < μ (⋂ i, (A i)ᶜ) := by
  classical
  let q : ℝ := 1 / (2 * (b : ℝ))
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hq : 0 ≤ q := by positivity
  have hbq : (b : ℝ) * q = 1 / 2 := by
    dsimp [q]
    field_simp
  have hqhalf : q ≤ 1 / 2 := by
    calc
      q = 1 * q := (one_mul _).symm
      _ ≤ (b : ℝ) * q := mul_le_mul_of_nonneg_right hbR hq
      _ = 1 / 2 := hbq
  have hpq : p ≤ q * (1 / 2) := by
    have hmul : (p * 2) * (2 * (b : ℝ)) < 1 := by linarith only [h4]
    have h := (lt_div_iff₀ (show 0 < 2 * (b : ℝ) by positivity)).2 hmul
    dsimp [q]
    linarith
  let avoid (T : Finset (Fin m)) : Set Ω := ⋂ i ∈ T, (A i)ᶜ
  have avoid_meas (T : Finset (Fin m)) : MeasurableSet (avoid T) :=
    T.measurableSet_biInter fun i _ => (hA i).compl
  have avoid_anti {U T : Finset (Fin m)} (h : U ⊆ T) : avoid T ⊆ avoid U := by
    intro x hx
    simp only [avoid, Set.mem_iInter, Set.mem_compl_iff] at hx ⊢
    exact fun i hi => hx i (h hi)
  have whole (T : Finset (Fin m)) : 0 < μ.real (avoid T) ∧
      ∀ i ∉ T, μ.real (A i ∩ avoid T) ≤ q * μ.real (avoid T) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have hTpos : 0 < μ.real (avoid T) := by
        rcases T.eq_empty_or_nonempty with hT | ⟨i, hi⟩
        · simp [hT, avoid]
        · let U := T.erase i
          have hU : U ⊂ T := Finset.erase_ssubset hi
          have hiU : i ∉ U := Finset.notMem_erase i T
          have heq : avoid T = avoid U \ (A i ∩ avoid U) := by
            ext x
            simp only [avoid, Set.mem_iInter, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_inter_iff]
            simp only [U, Finset.mem_erase]
            grind
          rw [heq, measureReal_sdiff Set.inter_subset_right ((hA i).inter (avoid_meas U))]
          have hloss := (ih U hU).2 i hiU
          have hpos := (ih U hU).1
          have hstrict := mul_lt_mul_of_pos_right (show q < 1 by linarith) hpos
          linarith
      refine ⟨hTpos, ?_⟩
      intro i hi
      obtain ⟨S, hiS, hS, hind⟩ := hdep i
      let U := T ∩ S
      let V := T \ S
      have hUT : U ⊆ T := Finset.inter_subset_left
      have hU : U ⊆ S := Finset.inter_subset_right
      have hVcard : V.card ≤ b := by
        have hV : V ⊆ (Finset.univ.erase i) \ S := by
          intro j hj
          simp only [V, Finset.mem_sdiff] at hj
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => hi (h ▸ hj.1), hj.2⟩
        have hSU : S ⊆ Finset.univ.erase i := by
          intro j hj
          exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hj), Finset.mem_univ _⟩
        have hh := Finset.card_le_card hV
        rw [Finset.card_sdiff_of_subset hSU] at hh
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hh
        omega
      have hmeasure : μ.real (A i ∩ avoid U) = μ.real (A i) * μ.real (avoid U) := by
        have hgen : MeasurableSet[MeasurableSpace.generateFrom (A '' (S : Set (Fin m)))]
            (avoid U) := by
          let _ : MeasurableSpace Ω := MeasurableSpace.generateFrom (A '' (S : Set (Fin m)))
          refine U.measurableSet_biInter fun j hj => ?_
          have hmem : A j ∈ A '' (S : Set (Fin m)) := ⟨j, hU hj, rfl⟩
          exact (MeasurableSpace.measurableSet_generateFrom hmem).compl
        have h := (Indep_iff _ _ μ).mp hind _ _
          (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)) hgen
        simpa only [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal h
      have hhalf : (1 / 2 : ℝ) * μ.real (avoid U) ≤ μ.real (avoid T) := by
        by_cases hTU : T ⊆ U
        · rw [Finset.Subset.antisymm hUT hTU]
          linarith [measureReal_nonneg (μ := μ) (s := avoid T)]
        · have hs : U ⊂ T := lt_of_le_not_ge hUT hTU
          let lost := ⋃ j ∈ V, (A j ∩ avoid U)
          have hmeas : MeasurableSet lost := V.measurableSet_biUnion fun j _ =>
            (hA j).inter (avoid_meas U)
          have hsub : lost ⊆ avoid U := by simp [lost, Set.iUnion_subset_iff]
          have heq : avoid T = avoid U \ lost := by
            ext x
            simp only [avoid, lost, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff,
              Set.mem_sdiff, Set.mem_inter_iff, V, U, Finset.mem_sdiff, Finset.mem_inter]
            grind
          have hsum : μ.real lost ≤ (V.card : ℝ) * (q * μ.real (avoid U)) := by
            calc
              _ ≤ ∑ j ∈ V, μ.real (A j ∩ avoid U) := measureReal_biUnion_finset_le _ _
              _ ≤ ∑ _j ∈ V, q * μ.real (avoid U) := by
                refine Finset.sum_le_sum fun j hj => (ih U hs).2 j ?_
                exact fun h => (Finset.mem_sdiff.mp hj).2 (hU h)
              _ = _ := by simp [nsmul_eq_mul]
          have hVr : (V.card : ℝ) ≤ b := by exact_mod_cast hVcard
          have hbig : μ.real lost ≤ (1 / 2 : ℝ) * μ.real (avoid U) := by
            calc
              _ ≤ (V.card : ℝ) * (q * μ.real (avoid U)) := hsum
              _ ≤ (b : ℝ) * (q * μ.real (avoid U)) :=
                mul_le_mul_of_nonneg_right hVr (mul_nonneg hq measureReal_nonneg)
              _ = _ := by rw [← mul_assoc, hbq]
          rw [heq, measureReal_sdiff hsub hmeas]
          linarith
      calc
        μ.real (A i ∩ avoid T) ≤ μ.real (A i ∩ avoid U) :=
          measureReal_mono (Set.inter_subset_inter_right _ (avoid_anti hUT))
        _ = μ.real (A i) * μ.real (avoid U) := hmeasure
        _ ≤ (q * (1 / 2)) * μ.real (avoid U) :=
          mul_le_mul_of_nonneg_right ((hp i).trans hpq) measureReal_nonneg
        _ ≤ q * μ.real (avoid T) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hhalf hq
  have hpos : 0 < μ.real (⋂ i, (A i)ᶜ) := by
    simpa [avoid] using (whole Finset.univ).1
  exact pos_iff_ne_zero.mpr fun h => by simp [Measure.real, h] at hpos
