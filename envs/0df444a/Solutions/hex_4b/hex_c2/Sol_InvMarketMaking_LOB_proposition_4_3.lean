-- Prove2me | solution 1 for InvMarketMaking.LOB.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-18T14:31:18.664188+00:00
-- url     : https://prove2.me/submissions/5bca68c4-1315-40e2-aecf-ebacf1372788

import Mathlib
import Definitions.hex_79.hex_b4.Def_InvMarketMaking_LOB_J
import Definitions.hex_9f.hex_06.Def_InvMarketMaking_LOB_grid

open MeasureTheory ProbabilityTheory

open InvMarketMaking InvMarketMaking.LOB

namespace P2MHole01_7a23ba8c
theorem solution (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (b b' : ℝ) (h : b ≤ b') :
  sellCdf V b ≤ sellCdf V b' := by
  have hsub : {p : ℝ × ℝ | p.1 ≤ b} ⊆ {p : ℝ × ℝ | p.1 ≤ b'} := by
    rintro ⟨x, y⟩ hx
    exact hx.trans h
  have hmeas : V {p : ℝ × ℝ | p.1 ≤ b} ≤ V {p : ℝ × ℝ | p.1 ≤ b'} :=
    OuterMeasureClass.measure_mono V hsub
  have hm1 : V {p : ℝ × ℝ | p.1 ≤ b} ≤ 1 := by
    calc
      V {p : ℝ × ℝ | p.1 ≤ b} ≤ V Set.univ := OuterMeasureClass.measure_mono V (Set.subset_univ _)
      _ = 1 := inst.measure_univ
  have hm2 : V {p : ℝ × ℝ | p.1 ≤ b'} ≤ 1 := by
    calc
      V {p : ℝ × ℝ | p.1 ≤ b'} ≤ V Set.univ := OuterMeasureClass.measure_mono V (Set.subset_univ _)
      _ = 1 := inst.measure_univ
  have hnb : V {p : ℝ × ℝ | p.1 ≤ b} ≠ ⊤ := by
    intro htop
    have hlt : (1 : ENNReal) < 1 := lt_of_lt_of_le ENNReal.one_lt_top (by simpa [htop] using hm1)
    exact lt_irrefl 1 hlt
  have hnb' : V {p : ℝ × ℝ | p.1 ≤ b'} ≠ ⊤ := by
    intro htop
    have hlt : (1 : ENNReal) < 1 := lt_of_lt_of_le ENNReal.one_lt_top (by simpa [htop] using hm2)
    exact lt_irrefl 1 hlt
  have hreal : (V {p : ℝ × ℝ | p.1 ≤ b}).toReal ≤ (V {p : ℝ × ℝ | p.1 ≤ b'}).toReal :=
    (ENNReal.toReal_le_toReal hnb hnb').mpr hmeas
  dsimp only [sellCdf]
  exact hreal
end P2MHole01_7a23ba8c

/-- F is nondecreasing. -/
lemma sellCdf_mono (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (b b' : ℝ) (h : b ≤ b') :
    sellCdf V b ≤ sellCdf V b' := by
  (first | exact P2MHole01_7a23ba8c.solution V b b' h | (apply P2MHole01_7a23ba8c.solution <;> assumption))

namespace P2MHole02_81811b25
theorem solution (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (a a' : ℝ) (h : a ≤ a') :
  buySurv V a' ≤ buySurv V a := by
  have h₁ : {p : ℝ × ℝ | a' ≤ p.2} ⊆ {p | a ≤ p.2} := by
    intro p hp
    exact le_trans h hp
  have h₂ : (V {p : ℝ × ℝ | a' ≤ p.2}).toReal ≤ (V {p | a ≤ p.2}).toReal := by
    exact measureReal_mono h₁
  simpa [buySurv] using h₂
end P2MHole02_81811b25

/-- S is nonincreasing. -/
lemma buySurv_antitone (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (a a' : ℝ) (h : a ≤ a') :
    buySurv V a' ≤ buySurv V a := by
  (first | exact P2MHole02_81811b25.solution V a a' h | (apply P2MHole02_81811b25.solution <;> assumption))

namespace P2MHole03_a872fbf2
theorem solution (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (b : ℝ) :
  (0 : ℝ) ≤ sellCdf V b ∧ sellCdf V b ≤ (1 : ℝ) := by
  have hsub : V {p : ℝ × ℝ | p.1 ≤ b} ≤ V Set.univ := by
    apply measure_mono
    exact Set.subset_univ _
  have htop : V Set.univ ≠ ⊤ := by
    rw [inst.measure_univ]
    exact ENNReal.one_ne_top
  have hnot : V {p : ℝ × ℝ | p.1 ≤ b} ≠ ⊤ := by
    by_contra h
    rw [h] at hsub
    have htop' : V Set.univ = ⊤ := by
      simpa [le_top] using le_antisymm hsub le_top
    rw [inst.measure_univ] at htop'
    exact ENNReal.one_ne_top htop'
  have hle : (V {p : ℝ × ℝ | p.1 ≤ b}).toReal ≤ (V Set.univ).toReal :=
    (ENNReal.toReal_le_toReal hnot htop).mpr hsub
  constructor
  · exact ENNReal.toReal_nonneg
  · simpa [sellCdf, inst.measure_univ, ENNReal.toReal_one] using hle
end P2MHole03_a872fbf2

/-- F is [0,1]-valued. -/
lemma sellCdf_bounds (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (b : ℝ) :
    (0 : ℝ) ≤ sellCdf V b ∧ sellCdf V b ≤ (1 : ℝ) := by
  (first | exact P2MHole03_a872fbf2.solution V b | (apply P2MHole03_a872fbf2.solution <;> assumption))

namespace P2MHole04_80fc5fdf
theorem solution (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (a : ℝ) :
  (0 : ℝ) ≤ buySurv V a ∧ buySurv V a ≤ (1 : ℝ) := by
  dsimp [buySurv]
  have hs : V {p | a ≤ p.2} ≤ 1 := by
    calc
      _ ≤ V (Set.univ : Set (ℝ × ℝ)) := measure_mono (Set.subset_univ _)
      _ = 1 := inst.measure_univ
  constructor
  · exact ENNReal.toReal_nonneg
  · have htop : V {p | a ≤ p.2} ≠ ⊤ := measure_ne_top V _
    exact (ENNReal.toReal_le_toReal htop ENNReal.one_ne_top).mpr hs
end P2MHole04_80fc5fdf

/-- S is [0,1]-valued. -/
lemma buySurv_bounds (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (a : ℝ) :
    (0 : ℝ) ≤ buySurv V a ∧ buySurv V a ≤ (1 : ℝ) := by
  (first | exact P2MHole04_80fc5fdf.solution V a | (apply P2MHole04_80fc5fdf.solution <;> assumption))

namespace P2MHole05_344e8524
theorem solution (N : ℕ) (hN : (0 : ℕ) < N) (x : ℝ) (hx : (0 : ℝ) ≤ x) (hx1 : x ≤ (1 : ℝ)) :
  ∃ g ∈ grid N, x ≤ g ∧ g ≤ x + (1 : ℝ) / ↑N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNx_nonneg : (0 : ℝ) ≤ (N : ℝ) * x := by
    nlinarith
  have hNx_le_N : (N : ℝ) * x ≤ (N : ℝ) := by
    nlinarith
  have hceil_lt : (N : ℝ) * x ≤ ⌈(N : ℝ) * x⌉ := by
    exact Int.le_ceil _
  have hceil_le_N : (⌈(N : ℝ) * x⌉ : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Int.ceil_le.mpr hNx_le_N)
  set n : ℕ := ⌈(N : ℝ) * x⌉.toNat with hn_def
  have hceil_nonneg : (0 : ℤ) ≤ ⌈(N : ℝ) * x⌉ := by
    have : (0 : ℝ) ≤ ⌈(N : ℝ) * x⌉ := by nlinarith
    exact_mod_cast this
  have htoNat : (n : ℝ) = ⌈(N : ℝ) * x⌉ := by
    have : (n : ℤ) = ⌈(N : ℝ) * x⌉ := by exact Int.toNat_of_nonneg hceil_nonneg
    exact_mod_cast this
  have hn_le_N : n ≤ N := by
    have : (n : ℝ) ≤ (N : ℝ) := by nlinarith [htoNat, hceil_le_N]
    exact Nat.cast_le.mp this
  have hmem : n ∈ Finset.range (N + 1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le_N)
  have hgrid : (n : ℝ) / N ∈ grid N := by
    exact Finset.mem_image.mpr ⟨n, hmem, rfl⟩
  have hlower : x ≤ (n : ℝ) / N := by
    refine (le_div_iff₀' hNr).mpr ?_
    nlinarith [htoNat, hceil_lt]
  have hupper : (n : ℝ) / N ≤ x + (1 : ℝ) / ↑N := by
    have hceil_bound : (⌈(N : ℝ) * x⌉ : ℝ) ≤ (N : ℝ) * x + 1 := by
      have hlt : (⌈(N : ℝ) * x⌉ : ℝ) - 1 < (N : ℝ) * x := (Int.ceil_eq_iff.mp rfl).1
      nlinarith
    have h : (n : ℝ) ≤ (N : ℝ) * x + 1 := by
      nlinarith [htoNat, hceil_bound]
    refine (div_le_iff₀' hNr).mpr ?_
    have hgoal : (N : ℝ) * (x + 1 / (N : ℝ)) = (N : ℝ) * x + 1 := by
      field_simp [hNr.ne']
    nlinarith [h, hgoal]
  exact ⟨(n : ℝ) / N, hgrid, hlower, hupper⟩
end P2MHole05_344e8524

/-- Every x ∈ [0,1] has a grid point g with x ≤ g ≤ x + 1/N (round up). -/
lemma grid_step_up (N : ℕ) (hN : (0 : ℕ) < N) (x : ℝ) (hx : (0 : ℝ) ≤ x) (hx1 : x ≤ (1 : ℝ)) :
    ∃ g ∈ grid N, x ≤ g ∧ g ≤ x + (1 : ℝ) / ↑N := by
  (first | exact P2MHole05_344e8524.solution N hN x hx hx1 | (apply P2MHole05_344e8524.solution <;> assumption))

namespace P2MHole06_00c5083d
theorem solution (N : ℕ) (hN : (0 : ℕ) < N) (x : ℝ) (hx : (0 : ℝ) ≤ x) (hx1 : x ≤ (1 : ℝ)) :
  ∃ g ∈ grid N, x - (1 : ℝ) / ↑N ≤ g ∧ g ≤ x := by
  have hNpos : (0 : ℝ) < N := by simpa using hN
  have hy0 : 0 ≤ x * (N : ℝ) := mul_nonneg hx (Nat.cast_nonneg N)
  set n : ℕ := (Int.floor (x * (N : ℝ))).toNat with hn
  have hfn0 : 0 ≤ Int.floor (x * (N : ℝ)) := Int.floor_nonneg.mpr hy0
  have hne : (n : ℝ) = Int.floor (x * (N : ℝ)) := by
    rw [← Int.toNat_of_nonneg hfn0]
    rfl
  have hfloor : (n : ℝ) ≤ x * (N : ℝ) := by rw [hne]; exact Int.floor_le (x * (N : ℝ))
  have hceil : x * (N : ℝ) < (n : ℝ) + 1 := by rw [hne]; exact Int.lt_floor_add_one (x * (N : ℝ))
  have hyn : x * (N : ℝ) ≤ (N : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg N)]
  have hnn : n ≤ N := by
    have : (n : ℝ) ≤ (N : ℝ) := le_trans hfloor hyn
    exact_mod_cast this
  refine ⟨(n : ℝ) / N, ?_, ?_, ?_⟩
  · rw [grid]
    exact Finset.mem_image_of_mem (fun (n : ℕ) => (n : ℝ) / N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnn))
  · rw [sub_le_iff_le_add]
    field_simp [hNpos]
    linarith [hceil]
  · rw [div_le_iff₀ hNpos]
    exact hfloor
end P2MHole06_00c5083d

/-- Every x ∈ [0,1] has a grid point g with x − 1/N ≤ g ≤ x (round down). -/
lemma grid_step_down (N : ℕ) (hN : (0 : ℕ) < N) (x : ℝ) (hx : (0 : ℝ) ≤ x) (hx1 : x ≤ (1 : ℝ)) :
    ∃ g ∈ grid N, x - (1 : ℝ) / ↑N ≤ g ∧ g ≤ x := by
  (first | exact P2MHole06_00c5083d.solution N hN x hx hx1 | (apply P2MHole06_00c5083d.solution <;> assumption))

namespace P2MHole07_6bcc742f
/-- For a probability measure `V` and any set `s`, `V s ≤ 1`. -/
lemma prob_le_one (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (s : Set (ℝ × ℝ)) :
    V s ≤ 1 := by
  have hm : V s ≤ V Set.univ := measure_mono (Set.subset_univ s)
  simpa using hm

/-- For a probability measure, `(V s).toReal ≤ 1`. -/
lemma prob_toReal_le_one (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (s : Set (ℝ × ℝ)) :
    (V s).toReal ≤ 1 := by
  have hV : V s ≤ V Set.univ := by simpa using prob_le_one V s
  have hne : V Set.univ ≠ ⊤ := by simpa using ENNReal.one_lt_top.ne
  simpa [inst.measure_univ] using ENNReal.toReal_mono hne hV

/-- For a probability measure, `(V s).toReal ≥ 0`. -/
lemma prob_toReal_nonneg (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (s : Set (ℝ × ℝ)) :
    0 ≤ (V s).toReal :=
  ENNReal.toReal_nonneg

/-- The seller c.d.f. of a probability law is `[0, 1]`-valued. -/
lemma sellCdf_bounds (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (b : ℝ) :
    0 ≤ sellCdf V b ∧ sellCdf V b ≤ 1 := by
  constructor
  · simpa [sellCdf] using prob_toReal_nonneg V {p | p.1 ≤ b}
  · simpa [sellCdf] using prob_toReal_le_one V {p | p.1 ≤ b}

/-- The buyer survival function of a probability law is `[0, 1]`-valued. -/
lemma buySurv_bounds (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (a : ℝ) :
    0 ≤ buySurv V a ∧ buySurv V a ≤ 1 := by
  constructor
  · simpa [buySurv] using prob_toReal_nonneg V {p | a ≤ p.2}
  · simpa [buySurv] using prob_toReal_le_one V {p | a ≤ p.2}

/-- The seller c.d.f. is nondecreasing. -/
lemma sellCdf_mono (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (b b' : ℝ) (h : b ≤ b') :
    sellCdf V b ≤ sellCdf V b' := by
  have hsub : {p : ℝ × ℝ | p.1 ≤ b} ⊆ {p | p.1 ≤ b'} := fun p hp => hp.trans h
  have hV : V {p : ℝ × ℝ | p.1 ≤ b} ≤ V {p | p.1 ≤ b'} := measure_mono hsub
  have hne : V {p | p.1 ≤ b'} ≠ ⊤ := by
    have hlt : V {p | p.1 ≤ b'} < ⊤ := lt_of_le_of_lt (prob_le_one V {p | p.1 ≤ b'}) ENNReal.one_lt_top
    exact hlt.ne
  simpa [sellCdf] using ENNReal.toReal_mono hne hV

/-- The buyer survival function is nonincreasing. -/
lemma buySurv_anti (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (a a' : ℝ) (h : a' ≤ a) :
    buySurv V a ≤ buySurv V a' := by
  have hsub : {p : ℝ × ℝ | a ≤ p.2} ⊆ {p | a' ≤ p.2} := fun p hp => le_trans h hp
  have hV : V {p : ℝ × ℝ | a ≤ p.2} ≤ V {p | a' ≤ p.2} := measure_mono hsub
  have hne : V {p | a' ≤ p.2} ≠ ⊤ := by
    have hlt : V {p | a' ≤ p.2} < ⊤ := lt_of_le_of_lt (prob_le_one V {p | a' ≤ p.2}) ENNReal.one_lt_top
    exact hlt.ne
  simpa [buySurv] using ENNReal.toReal_mono hne hV

theorem solution (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (N : ℕ) (hN : (0 : ℕ) < N)
  (b a b' a' : ℝ) (hb : (0 : ℝ) ≤ b) (hb1 : b ≤ (1 : ℝ)) (ha : (0 : ℝ) ≤ a) (ha1 : a ≤ (1 : ℝ)) (hba : a ≥ b)
  (hb' : b ≤ b') (hb'1 : b' ≤ b + (1 : ℝ) / ↑N) (ha' : a - (1 : ℝ) / ↑N ≤ a') (ha'1 : a' ≤ a) :
  J V b a - (2 : ℝ) / ↑N ≤ J V b' a' := by
  unfold J
  have hF : sellCdf V b ≤ sellCdf V b' := sellCdf_mono V b b' hb'
  have hS : buySurv V a ≤ buySurv V a' := buySurv_anti V a a' ha'1
  have hm : min (sellCdf V b) (buySurv V a) ≤ min (sellCdf V b') (buySurv V a') := min_le_min hF hS
  have hm'0 : 0 ≤ min (sellCdf V b') (buySurv V a') := by
    rcases (le_total (sellCdf V b') (buySurv V a')) with (h | h)
    · simpa [h] using (sellCdf_bounds V b').1
    · simpa [h] using (buySurv_bounds V a').1
  have hm'1 : min (sellCdf V b') (buySurv V a') ≤ 1 := by
    simpa using min_le_left (sellCdf V b') (buySurv V a') |>.trans (sellCdf_bounds V b').2
  have hd : 0 ≤ a - b := sub_nonneg.mpr hba
  have hN0 : (↑N : ℝ) ≠ 0 := (by positivity : 0 < (↑N : ℝ)).ne'
  have htwo : (2 : ℝ) / ↑N = (1 : ℝ) / ↑N + (1 : ℝ) / ↑N := by
    field_simp [hN0]
    ring
  have hdd : (a - b) - (a' - b') ≤ (2 : ℝ) / ↑N := by
    rw [htwo]
    nlinarith
  have h2N : 0 ≤ (2 : ℝ) / ↑N := by positivity
  have hprod : ((a - b) - (a' - b')) * min (sellCdf V b') (buySurv V a') ≤ (2 : ℝ) / ↑N := by
    by_cases h : (a - b) - (a' - b') < 0
    ·
      have hp : ((a - b) - (a' - b')) * min (sellCdf V b') (buySurv V a') ≤ 0 := by
        simpa [mul_comm] using mul_nonpos_of_nonneg_of_nonpos hm'0 (le_of_lt h)
      nlinarith
    ·
      have hx : 0 ≤ (a - b) - (a' - b') := by by_contra! hx2; exact h hx2
      have hp : ((a - b) - (a' - b')) * min (sellCdf V b') (buySurv V a') ≤ (a - b) - (a' - b') := by
        simpa using mul_le_mul_of_nonneg_left hm'1 hx
      nlinarith
  have hstep1 : (a - b) * min (sellCdf V b) (buySurv V a) ≤ (a - b) * min (sellCdf V b') (buySurv V a') :=
    mul_le_mul_of_nonneg_left hm hd
  have hstep2 : (a - b) * min (sellCdf V b') (buySurv V a') - (2 : ℝ) / ↑N ≤ (a' - b') * min (sellCdf V b') (buySurv V a') := by
    nlinarith
  nlinarith
end P2MHole07_6bcc742f

/-- Key step: moving (b,a) to (b',a') with b ≤ b' ≤ b + 1/N and a − 1/N ≤ a' ≤ a (and a ≥ b)
loses at most 2/N of J. -/
-- riskiest
lemma J_step (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (N : ℕ) (hN : (0 : ℕ) < N)
    (b a b' a' : ℝ) (hb : (0 : ℝ) ≤ b) (hb1 : b ≤ (1 : ℝ)) (ha : (0 : ℝ) ≤ a) (ha1 : a ≤ (1 : ℝ))
    (hba : a ≥ b) (hb' : b ≤ b') (hb'1 : b' ≤ b + (1 : ℝ) / ↑N) (ha' : a - (1 : ℝ) / ↑N ≤ a')
    (ha'1 : a' ≤ a) :
    J V b a - (2 : ℝ) / ↑N ≤ J V b' a' := by
  (first | exact P2MHole07_6bcc742f.solution V N hN b a b' a' hb hb1 ha ha1 hba hb' hb'1 ha' ha'1 | (apply P2MHole07_6bcc742f.solution <;> assumption))

namespace P2MHole08_07e4c5b3
theorem solution (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (N : ℕ) (hN : (0 : ℕ) < N) (b a : ℝ)
  (hb : (0 : ℝ) ≤ b) (hb1 : b ≤ (1 : ℝ)) (ha : (0 : ℝ) ≤ a) (ha1 : a ≤ (1 : ℝ)) (hab : a < b) :
  J V b a - (2 : ℝ) / ↑N ≤ J V (0 : ℝ) (1 : ℝ) := by
  -- Since a < b, the price gap a - b is negative, while min(F(b), S(a)) is a
  -- probability and hence nonnegative: J V b a = (a - b) * min(F(b), S(a)) ≤ 0.
  have hF : 0 ≤ sellCdf V b := by
    dsimp [sellCdf]
    positivity
  have hS : 0 ≤ buySurv V a := by
    dsimp [buySurv]
    positivity
  have hJ : J V b a ≤ 0 := by
    dsimp [J]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (sub_neg.mpr hab)) (le_min hF hS)
  -- At (b, a) = (0, 1) the price gap is 1 ≥ 0 and the probability is nonnegative,
  -- so J V 0 1 = min(F(0), S(1)) ≥ 0.
  have hJ01 : 0 ≤ J V (0 : ℝ) (1 : ℝ) := by
    dsimp [J]
    rw [sub_zero, one_mul]
    have hF0 : 0 ≤ sellCdf V (0 : ℝ) := by
      dsimp [sellCdf]
      positivity
    have hS1 : 0 ≤ buySurv V (1 : ℝ) := by
      dsimp [buySurv]
      positivity
    exact le_min hF0 hS1
  -- Then J V b a - 2/N ≤ J V b a ≤ 0 ≤ J V 0 1.
  calc
    J V b a - (2 : ℝ) / ↑N ≤ J V b a := sub_le_self _ (by positivity)
    _ ≤ 0 := hJ
    _ ≤ J V (0 : ℝ) (1 : ℝ) := hJ01
end P2MHole08_07e4c5b3

/-- For a suboptimal pair with a < b, the grid pair (0,1) attains J(b,a) − 2/N. -/
lemma J_below_diagonal (V : Measure (ℝ × ℝ)) [inst : IsProbabilityMeasure V] (N : ℕ) (hN : (0 : ℕ) < N)
    (b a : ℝ) (hb : (0 : ℝ) ≤ b) (hb1 : b ≤ (1 : ℝ)) (ha : (0 : ℝ) ≤ a) (ha1 : a ≤ (1 : ℝ))
    (hab : a < b) :
    J V b a - (2 : ℝ) / ↑N ≤ J V (0 : ℝ) (1 : ℝ) := by
  (first | exact P2MHole08_07e4c5b3.solution V N hN b a hb hb1 ha ha1 hab | (apply P2MHole08_07e4c5b3.solution <;> assumption))

/-- **Proposition 4.3** (Maran, Restelli, Stradi, No-Regret Revenue Maximization in Sequential
Market Making Under Inventory Constraints, arXiv:2610.24562v1, p. 19). For `N ≥ 1` and the uniform
grid `𝒢_N = {n/N : n = 0, …, N}`, `max_{(b,a) ∈ 𝒢_N²} J(b, a) ≥ sup_{(b,a) ∈ [0,1]²} J(b, a) − 2/N`.

**Formalization Note** The maximum over the finite grid is stated as the existence of a grid pair
attaining the bound. `V` is any probability law on `ℝ²`: the proof uses only that `F` is
nondecreasing, `S` nonincreasing and both `[0,1]`-valued, so the standing assumptions of Sec. 3 are
not needed. -/
theorem solution (V : Measure (ℝ × ℝ)) [IsProbabilityMeasure V] (N : ℕ) (hN : 0 < N) :
    ∃ b ∈ grid N, ∃ a ∈ grid N, Jstar V - 2 / N ≤ J V b a := by
  set G := (Finset.product (grid N) (grid N) : Finset (ℝ × ℝ)) with hG
  have h0 : (0 : ℝ) ∈ grid N := by
    simp [grid]
    exact ⟨0, Nat.zero_le N, Or.inl rfl⟩
  have h1 : (1 : ℝ) ∈ grid N := by
    simp [grid]
    exact ⟨N, le_rfl, div_self (show (N : ℝ) ≠ 0 from by positivity)⟩
  -- the set of values J takes on the finite grid, and its maximum (attained)
  set S : Finset ℝ := G.image (fun q : ℝ × ℝ => J V q.1 q.2) with hS
  have hS0 : J V (0 : ℝ) 1 ∈ S := by
    apply Finset.mem_image.mpr
    refine ⟨⟨0, 1⟩, ?_, rfl⟩
    exact Finset.mk_mem_product h0 h1
  obtain ⟨m, hm⟩ : ∃ m : ℝ, S.max = m := Finset.max_of_nonempty ⟨J V (0 : ℝ) 1, hS0⟩
  have hm0 : m ∈ S := Finset.mem_of_max hm
  obtain ⟨qm, hqm, hmj⟩ : ∃ qm : ℝ × ℝ, qm ∈ G ∧ J V qm.1 qm.2 = m := Finset.mem_image.mp hm0
  have hmax : ∀ (q : ℝ × ℝ), q ∈ G → J V q.1 q.2 ≤ m := by
    intro q hq
    exact Finset.le_max_of_eq (Finset.mem_image.mpr ⟨q, hq, rfl⟩) hm
  -- rounding any p ∈ [0,1]² to the grid loses at most 2/N of J, hence at most up to m
  have hrnd : ∀ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, J V p.1 p.2 - 2 / ↑N ≤ m := by
    intro p
    by_cases hab : p.2 < p.1
    · have hbd : J V p.1 p.2 - 2 / ↑N ≤ J V 0 1 :=
        J_below_diagonal V N hN p.1 p.2 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2 hab
      exact le_trans hbd (hmax ⟨0, 1⟩ (Finset.mk_mem_product h0 h1))
    · have hab' : p.1 ≤ p.2 := by
        by_contra hn
        exact hab (not_le.mp hn)
      obtain ⟨b1, hb1, hb1a, hb1b⟩ := grid_step_up N hN p.1 p.1.2.1 p.1.2.2
      obtain ⟨a1, ha1, ha1a, ha1b⟩ := grid_step_down N hN p.2 p.2.2.1 p.2.2.2
      have hstep : J V p.1 p.2 - 2 / ↑N ≤ J V b1 a1 :=
        J_step V N hN p.1 p.2 b1 a1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2 hab' hb1a hb1b ha1a ha1b
      exact le_trans hstep (hmax ⟨b1, a1⟩ (Finset.mk_mem_product hb1 ha1))
  -- therefore the sup of J over [0,1]² is at most m + 2/N
  haveI : Nonempty (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    ⟨⟨⟨(0 : ℝ), by norm_num⟩, ⟨1, by norm_num⟩⟩⟩
  have hjm : Jstar V ≤ m + 2 / ↑N := by
    rw [Jstar]
    apply ciSup_le
    intro p
    linarith [hrnd p]
  refine ⟨qm.1, ?_, qm.2, ?_, ?_⟩
  · exact Finset.mem_product.mp hqm |>.1
  · exact Finset.mem_product.mp hqm |>.2
  · linarith [hjm, hmj]
