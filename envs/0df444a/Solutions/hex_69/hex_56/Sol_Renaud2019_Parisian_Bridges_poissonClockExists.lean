-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.poissonClockExists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:04:09.489826+00:00
-- url     : https://prove2.me/submissions/d9406234-e479-43a9-99b8-09ebbddfca9a

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_c2.hex_ed.Thm_Kyprianou_Ch02_pointFamilyFinitePRMCoreCh02V1
import Theorems.hex_22.hex_1c.Thm_Kyprianou_Ch02_pointFamilyInfiniteCountTopV3
import Theorems.hex_39.hex_d6.Thm_Renaud2019_Parisian_Bridges_poissonRawCount
import Theorems.hex_e5.hex_52.Thm_Renaud2019_Parisian_Bridges_poissonClockOfRawPoints
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (p : ℝ) (hp : 0 < p) :
    ∃ (R : Measure (ℕ → ℝ≥0)) (T : ℕ → (ℕ → ℝ≥0) → ℝ≥0), IsPoissonClock R p T := by
  let m := p.toNNReal • (volume.restrict (Ioi (0 : ℝ)))
  letI : SigmaFinite m := by dsimp [m]; infer_instance
  obtain ⟨Ξ,mΞ,Q,K,X,hQ,hd⟩ := ProbabilityTheory.exists_isPoissonPointFamily m
  letI : MeasurableSpace Ξ := mΞ
  letI : IsProbabilityMeasure Q := hQ
  let N := poissonRandomMeasure K X
  obtain ⟨hNm,hLaw,hf⟩ := Kyprianou.Ch02.pointFamilyFinitePRMCoreCh02V1 Q m K X hd
  let I (a : ℝ) := Ioc (0 : ℝ) a
  have hm (B : Set ℝ) (hB : MeasurableSet B) (h₀ : B ⊆ Ioi 0) :
      m B = ENNReal.ofReal p * volume B := by
    simp [m, Measure.smul_apply, Measure.restrict_apply hB, inter_eq_left.mpr h₀]
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hp.le]
  have hmf (a : ℝ) : m (I a) < ⊤ := by
    rw [hm _ measurableSet_Ioc Ioc_subset_Ioi_self, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hmi : m (Ioi (0 : ℝ)) = ⊤ := by
    rw [hm _ measurableSet_Ioi Subset.rfl, Real.volume_Ioi]
    simp [ENNReal.ofReal_eq_zero, hp.not_ge]
  let G := {η | N η (Ioi 0) = ⊤ ∧ ∀ n : ℕ, N η (I (n : ℝ)) < ⊤}
  have hG : MeasurableSet G := by
    have hset : G = {η | N η (Ioi 0) = ⊤} ∩
        ⋂ n : ℕ, {η | N η (I (n : ℝ)) < ⊤} := by ext η; simp [G]
    rw [hset]
    exact (measurableSet_eq_fun (hNm _ measurableSet_Ioi) measurable_const).inter
      (MeasurableSet.iInter (fun n : ℕ => measurableSet_lt
        (hNm (I (n : ℝ)) measurableSet_Ioc) measurable_const))
  have hga : ∀ᵐ η ∂Q, η ∈ G := by
    have hh := Kyprianou.Ch02.pointFamilyInfiniteCountTopV3 Q m K X hd _ measurableSet_Ioi hmi
    have hfs : ∀ᵐ η ∂Q, ∀ n : ℕ, N η (I (n : ℝ)) < ⊤ :=
      ae_all_iff.mpr (fun n => hf (I (n : ℝ)) measurableSet_Ioc (hmf n))
    filter_upwards [hh,hfs] with η he hh'
    exact ⟨he,hh'⟩
  let Y (i : ℕ) (η : Ξ) := (X (Nat.unpair i).1 (Nat.unpair i).2 η).toNNReal
  let A (i : ℕ) : Set Ξ := {η | (Nat.unpair i).2 < K (Nat.unpair i).1 η ∧
     0 < X (Nat.unpair i).1 (Nat.unpair i).2 η}
  have hY (i : ℕ) : Measurable (Y i) :=
    measurable_real_toNNReal.comp (hd.measurable_point _ _)
  have hA (i : ℕ) : MeasurableSet (A i) :=
    (measurableSet_lt measurable_const (hd.measurable_count _)).inter
      (measurableSet_lt measurable_const (hd.measurable_point _ _))
  let C (η : Ξ) (B : Set ℝ) : Set (ℕ × ℕ) :=
    {i | i.2 < K i.1 η ∧ X i.1 i.2 η ∈ B}
  have hC (η : Ξ) (B : Set ℝ) (hB : MeasurableSet B) :
      N η B = (Measure.count : Measure (ℕ × ℕ)) (C η B) :=
    Bridges.poissonRawCount K X η B hB
  apply Bridges.poissonClockOfRawPoints Q p Y A G hY hA hG hga
  · intro η hη
    let S : Set ℝ≥0 := {s | ∃ i, η ∈ A i ∧ Y i η = s}
    have hG' : N η (Ioi 0) = ⊤ ∧ ∀ n : ℕ, N η (I (n : ℝ)) < ⊤ := hη
    have hpos : S ⊆ Ioi 0 := by
      rintro s ⟨i,hi,rfl⟩
      change 0 < (X (Nat.unpair i).1 (Nat.unpair i).2 η).toNNReal
      exact Real.toNNReal_pos.mpr hi.2
    have hImage (B : Set ℝ) (hB : B ⊆ Ioi 0) :
        (fun i : ℕ × ℕ => (X i.1 i.2 η).toNNReal) '' C η B =
          {s ∈ S | (s : ℝ) ∈ B} := by
      ext s
      constructor
      · rintro ⟨i,hi,rfl⟩
        have h₀ : 0 < X i.1 i.2 η := hB hi.2
        refine ⟨⟨Nat.pair i.1 i.2, ?_, ?_⟩, ?_⟩
        · simpa [A, Nat.unpair_pair] using And.intro hi.1 h₀
        · simp [Y, Nat.unpair_pair]
        · simpa [Real.coe_toNNReal _ h₀.le] using hi.2
      · rintro ⟨⟨i,hAi,rfl⟩,hs⟩
        refine ⟨Nat.unpair i, ⟨hAi.1, ?_⟩, rfl⟩
        simpa [Y, Real.coe_toNNReal _ (le_of_lt hAi.2)] using hs
    refine ⟨hpos, ?_, ?_⟩
    · intro t
      obtain ⟨j,hj⟩ := exists_nat_ge (t : ℝ)
      have hfC : (C η (I (j : ℝ))).Finite := by
        apply Measure.count_apply_lt_top.mp
        rw [← hC _ _ measurableSet_Ioc]
        exact hG'.2 j
      refine (hfC.image (fun i : ℕ × ℕ => (X i.1 i.2 η).toNNReal)).subset ?_
      rw [hImage _ Ioc_subset_Ioi_self]
      intro s hs
      exact ⟨hs.1, ⟨by exact_mod_cast hpos hs.1, (show (s : ℝ) ≤ t from hs.2).trans hj⟩⟩
    · intro t
      by_contra hn
      obtain ⟨j,hj⟩ := exists_nat_ge (t : ℝ)
      have he : C η (Ioi 0) = C η (I (j : ℝ)) := by
        apply Subset.antisymm
        · intro i hi
          have h₀ : 0 < X i.1 i.2 η := hi.2
          have hz : (X i.1 i.2 η).toNNReal ∈ S :=
            ⟨Nat.pair i.1 i.2, by simpa [A, Nat.unpair_pair] using And.intro hi.1 h₀,
              by simp [Y, Nat.unpair_pair]⟩
          have hh : (X i.1 i.2 η).toNNReal ≤ t := le_of_not_gt (fun h => hn ⟨_,hz,h⟩)
          have hreal : X i.1 i.2 η ≤ t := by
            simpa [Real.coe_toNNReal _ h₀.le] using
              (show ((X i.1 i.2 η).toNNReal : ℝ) ≤ t from hh)
          exact ⟨hi.1,h₀,hreal.trans hj⟩
        · intro i hi
          exact ⟨hi.1,hi.2.1⟩
      have hh := hG'.2 j
      rw [hC _ _ measurableSet_Ioc, ← he, ← hC _ _ measurableSet_Ioi, hG'.1] at hh
      exact (lt_irrefl _) hh
  · intro B hB h₀ hfin
    have hmfin : m B < ⊤ := by
      rw [hm B hB h₀]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    have hMeas := hNm B hB
    have hv : Q {η | N η B = 0} =
        ENNReal.ofReal (Real.exp (-p*(volume B).toReal)) := by
      have hl := congrArg (fun μ : Measure ℝ≥0∞ => μ {0}) (hLaw B hB hmfin)
      rw [Measure.map_apply hMeas (measurableSet_singleton _),
        Measure.map_apply (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)) (measurableSet_singleton _)] at hl
      rw [show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} by ext n; simp] at hl
      change Q {η | N η B = 0} = poissonMeasure (m B).toNNReal {0} at hl
      rw [hl, poissonMeasure_singleton, hm B hB h₀]
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      change ENNReal.ofReal (Real.exp (-(ENNReal.ofReal p * volume B).toReal)) = _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, neg_mul]
    rw [← hv]
    congr 1
    ext η
    change (∀ i, η ∈ A i → (Y i η : ℝ) ∉ B) ↔ N η B = 0
    rw [hC _ _ hB, Measure.count_eq_zero_iff]
    constructor
    · intro hh
      apply Set.eq_empty_iff_forall_notMem.2
      intro i hi
      have hn : η ∈ A (Nat.pair i.1 i.2) := by
        simpa [A, Nat.unpair_pair] using And.intro hi.1 (h₀ hi.2)
      exact hh (Nat.pair i.1 i.2) hn (by
        simpa [Y, Nat.unpair_pair, Real.coe_toNNReal _ (le_of_lt (h₀ hi.2))] using hi.2)
    · intro hh i hi hYi
      have hraw : X (Nat.unpair i).1 (Nat.unpair i).2 η ∈ B := by
        simpa [Y, Real.coe_toNNReal _ (le_of_lt hi.2)] using hYi
      exact Set.eq_empty_iff_forall_notMem.1 hh (Nat.unpair i) ⟨hi.1,hraw⟩
