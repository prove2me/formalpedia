-- Prove2me | solution 1 for ReverseLogisticsNEBS.theorem_4
-- status  : ACCEPTED   (disprove)
-- author  : @fl-39
-- created : 2026-12-04T20:58:34.204477+00:00
-- url     : https://prove2.me/submissions/ad23a770-7ae3-42d4-8467-12b09d959c4e

import Mathlib
import Definitions.hex_7f.hex_9c.Def_ReverseLogisticsNEBS_Sched
import Definitions.hex_e5.hex_10.Def_ReverseLogisticsNEBS_comps
import Definitions.hex_3c.hex_db.Def_ReverseLogisticsNEBS_nebsE

open MeasureTheory ProbabilityTheory ReverseLogisticsNEBS

private noncomputable def ceMu0 : Measure (ℝ × PUnit.{1}) :=
  Measure.dirac ((0 : ℝ), PUnit.unit)

private noncomputable def ceMu1 : Measure (ℝ × PUnit.{1}) :=
  (1 / 2 : ENNReal) • Measure.dirac ((0 : ℝ), PUnit.unit) +
    (1 / 2 : ENNReal) • Measure.dirac ((2 : ℝ), PUnit.unit)

private lemma ceMu1_isProb : IsProbabilityMeasure ceMu1 := by
  constructor
  simp only [ceMu1, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma half_ne_top : (1 / 2 : ENNReal) ≠ ⊤ := by
  exact ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)

private lemma ceMu1_integrable (F : ℝ × PUnit.{1} → ℝ) : Integrable F ceMu1 := by
  unfold ceMu1
  exact ((integrable_dirac (by simp)).smul_measure half_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure half_ne_top)

private lemma ceMu1_integral (F : ℝ × PUnit.{1} → ℝ) :
    ∫ z, F z ∂ceMu1 = (1 / 2 : ℝ) * F (0, PUnit.unit) + (1 / 2 : ℝ) * F (2, PUnit.unit) := by
  unfold ceMu1
  have h1 : Integrable F ((1 / 2 : ENNReal) • Measure.dirac ((0 : ℝ), PUnit.unit)) :=
    (integrable_dirac (by simp)).smul_measure half_ne_top
  have h2 : Integrable F ((1 / 2 : ENNReal) • Measure.dirac ((2 : ℝ), PUnit.unit)) :=
    (integrable_dirac (by simp)).smul_measure half_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

private noncomputable def ceModel4 : Model 1 PUnit.{1} where
  H := fun _ => 8
  p := 20
  k := fun _ => 1
  kE := fun _ => 4
  kR := fun _ => 10
  α := 1 / 2
  κ := fun t => Kernel.const PUnit.{1} (if t = 1 then ceMu1 else ceMu0)

private def ceFT4 : Fin 1 → PUnit.{1} → ℝ → ℝ :=
  fun _ _ y => 1000 * |y + 1|

private lemma ceModel4_standing : (ceModel4).Standing := by
  have : IsProbabilityMeasure ceMu1 := ceMu1_isProb
  have : IsProbabilityMeasure ceMu0 := by unfold ceMu0; infer_instance
  refine ⟨by omega, fun _ => by norm_num [ceModel4], fun _ => by norm_num [ceModel4],
    fun j hj => by omega, fun _ _ => by norm_num [ceModel4], by norm_num [ceModel4],
    fun _ => by norm_num [ceModel4], by norm_num [ceModel4], by norm_num [ceModel4],
    ?_, ?_, ?_⟩
  · intro t
    change IsMarkovKernel (Kernel.const PUnit.{1} (if t = 1 then ceMu1 else ceMu0))
    split_ifs <;> infer_instance
  · intro t _
    simp only [ceModel4, Kernel.const_apply]
    split_ifs
    · have hs : MeasurableSet {z : ℝ × PUnit.{1} | z.1 < 0} :=
        measurableSet_lt measurable_fst measurable_const
      simp [ceMu1, Measure.dirac_apply' _ hs]
    · have hs : MeasurableSet {z : ℝ × PUnit.{1} | z.1 < 0} :=
        measurableSet_lt measurable_fst measurable_const
      simp [ceMu0, Measure.dirac_apply' _ hs]
  · intro t _
    simp only [ceModel4, Kernel.const_apply]
    split_ifs
    · exact ceMu1_integrable _
    · exact integrable_dirac (by simp)

private lemma ceFT4_convex : ∀ j ω, ConvexOn ℝ Set.univ (ceFT4 j ω) := by
  intro _ _
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [ceFT4, smul_eq_mul]
  have hrew : a * x + b * y + 1 = a * (x + 1) + b * (y + 1) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [hrew]
  have htri : |a * (x + 1) + b * (y + 1)| ≤ |a * (x + 1)| + |b * (y + 1)| := abs_add_le _ _
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  linarith

private lemma ce4_g2_eq (Y : ℝ) :
    (ceModel4).gT 2 ceFT4 2 0 PUnit.unit Y = Y + 500 * |Y + 1| := by
  unfold Model.gT Model.gF Model.comps Model.compsAux Model.c
  simp only [ceModel4, ceMu0, Kernel.const_apply, OfNat.ofNat_ne_one, ↓reduceIte,
    integral_dirac, sub_zero]
  unfold ceFT4
  linarith

private lemma ce4_fPlus_g2 (Y : ℝ) :
    fPlus ((ceModel4).gT 2 ceFT4 2 0 PUnit.unit) Y =
      if Y ≤ -1 then -1 else 501 * Y + 500 := by
  unfold fPlus
  have hmin : ∀ z, -1 ≤ (ceModel4).gT 2 ceFT4 2 0 PUnit.unit z := fun z => by
    rw [ce4_g2_eq]
    rcases le_total (z + 1) 0 with h | h
    · rw [abs_of_nonpos h]; linarith
    · rw [abs_of_nonneg h]; linarith
  have hm1 : (ceModel4).gT 2 ceFT4 2 0 PUnit.unit (-1) = -1 := by
    rw [ce4_g2_eq]; norm_num
  split_ifs with hY
  · apply le_antisymm
    · refine csInf_le ⟨-1, ?_⟩ ⟨-1, hY, hm1⟩
      rintro _ ⟨z, _, rfl⟩; exact hmin z
    · refine le_csInf ⟨-1, -1, hY, hm1⟩ ?_
      rintro _ ⟨z, _, rfl⟩; exact hmin z
  · push Not at hY
    have hval : (ceModel4).gT 2 ceFT4 2 0 PUnit.unit Y = 501 * Y + 500 := by
      rw [ce4_g2_eq, abs_of_nonneg (by linarith)]; ring
    have hlb : ∀ z, Y ≤ z → 501 * Y + 500 ≤ (ceModel4).gT 2 ceFT4 2 0 PUnit.unit z := fun z hz => by
      rw [ce4_g2_eq, abs_of_nonneg (by linarith)]; linarith
    apply le_antisymm
    · refine csInf_le ⟨501 * Y + 500, ?_⟩ ⟨Y, Set.mem_Ici.mpr le_rfl, hval⟩
      rintro _ ⟨z, hz, rfl⟩; exact hlb z hz
    · refine le_csInf ⟨501 * Y + 500, Y, Set.mem_Ici.mpr le_rfl, hval⟩ ?_
      rintro _ ⟨z, hz, rfl⟩; exact hlb z hz

private lemma ce4_u2_eq (Y : ℝ) :
    (ceModel4).uT 2 ceFT4 2 0 PUnit.unit Y =
      if Y ≤ -1 then -31 * Y - 1 else if Y ≤ 0 then 470 * Y + 500 else 498 * Y + 500 := by
  have hg : (ceModel4).gamma 2 PUnit.unit Y = 28 * max (-Y) 0 := by
    unfold Model.gamma Model.Hext
    simp only [ceModel4, ceMu0, Kernel.const_apply, OfNat.ofNat_ne_one, ↓reduceIte,
      Nat.zero_lt_one, ↓reduceDIte, integral_dirac, zero_sub, mul_zero, sub_zero]
    ring
  have hcR : (ceModel4).cR 0 = 3 := by
    simp [Model.cR, Model.h, Model.Hext, ceModel4]; norm_num
  unfold Model.uT Model.uF
  simp only [Fin.val_zero, ↓reduceDIte, hg, hcR]
  change 28 * max (-Y) 0 - 3 * Y + fPlus ((ceModel4).gT 2 ceFT4 2 0 PUnit.unit) Y = _
  rw [ce4_fPlus_g2]
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring

private lemma ce4_fPlus_u2 (z : ℝ) :
    fPlus ((ceModel4).uT 2 ceFT4 2 0 PUnit.unit) z =
      if z ≤ -1 then 30 else if z ≤ 0 then 470 * z + 500 else 498 * z + 500 := by
  unfold fPlus
  have hmin : ∀ w, 30 ≤ (ceModel4).uT 2 ceFT4 2 0 PUnit.unit w := fun w => by
    rw [ce4_u2_eq]; split_ifs <;> linarith
  have hm1 : (ceModel4).uT 2 ceFT4 2 0 PUnit.unit (-1) = 30 := by
    rw [ce4_u2_eq]; norm_num
  split_ifs with h1 h2
  · apply le_antisymm
    · refine csInf_le ⟨30, ?_⟩ ⟨-1, h1, hm1⟩
      rintro _ ⟨w, _, rfl⟩; exact hmin w
    · refine le_csInf ⟨30, -1, h1, hm1⟩ ?_
      rintro _ ⟨w, _, rfl⟩; exact hmin w
  · push Not at h1
    have hval : (ceModel4).uT 2 ceFT4 2 0 PUnit.unit z = 470 * z + 500 := by
      rw [ce4_u2_eq, if_neg (by linarith), if_pos h2]
    have hlb : ∀ w, z ≤ w → 470 * z + 500 ≤ (ceModel4).uT 2 ceFT4 2 0 PUnit.unit w := fun w hw => by
      rw [ce4_u2_eq]; split_ifs <;> linarith
    apply le_antisymm
    · refine csInf_le ⟨470 * z + 500, ?_⟩ ⟨z, Set.mem_Ici.mpr le_rfl, hval⟩
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
    · refine le_csInf ⟨470 * z + 500, z, Set.mem_Ici.mpr le_rfl, hval⟩ ?_
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
  · push Not at h1 h2
    have hval : (ceModel4).uT 2 ceFT4 2 0 PUnit.unit z = 498 * z + 500 := by
      rw [ce4_u2_eq, if_neg (by linarith), if_neg (by linarith)]
    have hlb : ∀ w, z ≤ w → 498 * z + 500 ≤ (ceModel4).uT 2 ceFT4 2 0 PUnit.unit w := fun w hw => by
      rw [ce4_u2_eq]; split_ifs <;> linarith
    apply le_antisymm
    · refine csInf_le ⟨498 * z + 500, ?_⟩ ⟨z, Set.mem_Ici.mpr le_rfl, hval⟩
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
    · refine le_csInf ⟨498 * z + 500, z, Set.mem_Ici.mpr le_rfl, hval⟩ ?_
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw

private lemma ce4_fMinus_u2 (Y : ℝ) :
    fMinus ((ceModel4).uT 2 ceFT4 2 0 PUnit.unit) Y =
      if Y ≤ -1 then -31 * Y - 31 else 0 := by
  unfold fMinus
  have hmin : ∀ w, 30 ≤ (ceModel4).uT 2 ceFT4 2 0 PUnit.unit w := fun w => by
    rw [ce4_u2_eq]; split_ifs <;> linarith
  have hm1 : (ceModel4).uT 2 ceFT4 2 0 PUnit.unit (-1) = 30 := by
    rw [ce4_u2_eq]; norm_num
  have hrange : sInf (Set.range ((ceModel4).uT 2 ceFT4 2 0 PUnit.unit)) = 30 := by
    apply le_antisymm
    · refine csInf_le ⟨30, ?_⟩ ⟨-1, hm1⟩; rintro _ ⟨w, rfl⟩; exact hmin w
    · refine le_csInf ⟨30, -1, hm1⟩ ?_; rintro _ ⟨w, rfl⟩; exact hmin w
  rw [hrange]
  split_ifs with hY
  · have hval : (ceModel4).uT 2 ceFT4 2 0 PUnit.unit Y = -31 * Y - 1 := by
      rw [ce4_u2_eq, if_pos hY]
    have hlb : ∀ w, w ≤ Y → -31 * Y - 1 ≤ (ceModel4).uT 2 ceFT4 2 0 PUnit.unit w := fun w hw => by
      rw [ce4_u2_eq, if_pos (hw.trans hY)]; linarith
    have hs : sInf ((ceModel4).uT 2 ceFT4 2 0 PUnit.unit '' Set.Iic Y) = -31 * Y - 1 := by
      apply le_antisymm
      · refine csInf_le ⟨-31 * Y - 1, ?_⟩ ⟨Y, Set.mem_Iic.mpr le_rfl, hval⟩
        rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
      · refine le_csInf ⟨-31 * Y - 1, Y, Set.mem_Iic.mpr le_rfl, hval⟩ ?_
        rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
    rw [hs]; ring
  · push Not at hY
    have hs : sInf ((ceModel4).uT 2 ceFT4 2 0 PUnit.unit '' Set.Iic Y) = 30 := by
      apply le_antisymm
      · refine csInf_le ⟨30, ?_⟩ ⟨-1, le_of_lt hY, hm1⟩
        rintro _ ⟨w, _, rfl⟩; exact hmin w
      · refine le_csInf ⟨30, -1, le_of_lt hY, hm1⟩ ?_
        rintro _ ⟨w, _, rfl⟩; exact hmin w
    rw [hs]; ring

private lemma ce4_w2_eq (Y : ℝ) :
    (ceModel4).wT 2 ceFT4 2 0 PUnit.unit Y =
      if Y ≤ -1 then -17 * Y - 1 else if Y ≤ 0 then 484 * Y + 500 else 14 * Y + 500 := by
  have hcE : (ceModel4).cE 0 = 14 := by simp [Model.cE, ceModel4]; norm_num
  have hv : (ceModel4).wT 2 ceFT4 2 0 PUnit.unit Y =
      14 * Y + fPlus ((ceModel4).uT 2 ceFT4 2 0 PUnit.unit) (min Y 0) +
        fMinus ((ceModel4).uT 2 ceFT4 2 0 PUnit.unit) Y := by
    simp [Model.wT, Model.wF, karushW, Model.vF, Model.uT, negPartMin, hcE]
  rw [hv, ce4_fPlus_u2, ce4_fMinus_u2]
  by_cases h1 : Y ≤ -1
  · rw [if_pos h1, if_pos h1, min_eq_left (by linarith), if_pos h1]; ring
  · by_cases h2 : Y ≤ 0
    · rw [if_neg h1, if_neg h1, if_pos h2, min_eq_left h2, if_neg h1, if_pos h2]; ring
    · rw [if_neg h1, if_neg h1, if_neg h2, min_eq_right (by linarith : (0 : ℝ) ≤ Y),
        if_neg (by norm_num), if_pos (by norm_num)]; ring

private lemma ce4_comps2_eq (y : ℝ) :
    (ceModel4).comps 2 ceFT4 2 0 PUnit.unit y =
      if y ≤ -1 then -4 * y + 16 else if y ≤ 0 then 480 * y + 500 else 10 * y + 500 := by
  have hfp : fPlus ((ceModel4).wT 2 ceFT4 2 0 PUnit.unit) y =
      if y ≤ -1 then 16 else if y ≤ 0 then 484 * y + 500 else 14 * y + 500 := by
    unfold fPlus
    have hmin : ∀ w, 16 ≤ (ceModel4).wT 2 ceFT4 2 0 PUnit.unit w := fun w => by
      rw [ce4_w2_eq]; split_ifs <;> linarith
    have hm1 : (ceModel4).wT 2 ceFT4 2 0 PUnit.unit (-1) = 16 := by
      rw [ce4_w2_eq]; norm_num
    split_ifs with h1 h2
    · apply le_antisymm
      · refine csInf_le ⟨16, ?_⟩ ⟨-1, h1, hm1⟩; rintro _ ⟨w, _, rfl⟩; exact hmin w
      · refine le_csInf ⟨16, -1, h1, hm1⟩ ?_; rintro _ ⟨w, _, rfl⟩; exact hmin w
    · push Not at h1
      have hval : (ceModel4).wT 2 ceFT4 2 0 PUnit.unit y = 484 * y + 500 := by
        rw [ce4_w2_eq, if_neg (by linarith), if_pos h2]
      have hlb : ∀ w, y ≤ w → 484 * y + 500 ≤ (ceModel4).wT 2 ceFT4 2 0 PUnit.unit w := fun w hw => by
        rw [ce4_w2_eq]; split_ifs <;> linarith
      apply le_antisymm
      · refine csInf_le ⟨484 * y + 500, ?_⟩ ⟨y, Set.mem_Ici.mpr le_rfl, hval⟩
        rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
      · refine le_csInf ⟨484 * y + 500, y, Set.mem_Ici.mpr le_rfl, hval⟩ ?_
        rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
    · push Not at h1 h2
      have hval : (ceModel4).wT 2 ceFT4 2 0 PUnit.unit y = 14 * y + 500 := by
        rw [ce4_w2_eq, if_neg (by linarith), if_neg (by linarith)]
      have hlb : ∀ w, y ≤ w → 14 * y + 500 ≤ (ceModel4).wT 2 ceFT4 2 0 PUnit.unit w := fun w hw => by
        rw [ce4_w2_eq]; split_ifs <;> linarith
      apply le_antisymm
      · refine csInf_le ⟨14 * y + 500, ?_⟩ ⟨y, Set.mem_Ici.mpr le_rfl, hval⟩
        rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
      · refine le_csInf ⟨14 * y + 500, y, Set.mem_Ici.mpr le_rfl, hval⟩ ?_
        rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
  have hcomp : (ceModel4).comps 2 ceFT4 2 0 PUnit.unit y =
      -4 * y + fPlus ((ceModel4).wT 2 ceFT4 2 0 PUnit.unit) y := by
    simp [Model.comps, Model.compsAux, Model.compStep, Model.wT, ceModel4]
  rw [hcomp, hfp]
  split_ifs <;> ring

private lemma ce4_g1_eq (Y : ℝ) :
    (ceModel4).gT 2 ceFT4 1 0 PUnit.unit Y =
      if Y ≤ -1 then -Y + 10
      else if Y ≤ 0 then 120 * Y + 131
      else if Y ≤ 1 then (5 / 2) * Y + 131
      else if Y ≤ 2 then (247 / 2) * Y + 10
      else 6 * Y + 245 := by
  have hg : (ceModel4).gT 2 ceFT4 1 0 PUnit.unit Y =
      Y + (1 / 4 : ℝ) * (ceModel4).comps 2 ceFT4 2 0 PUnit.unit Y +
        (1 / 4 : ℝ) * (ceModel4).comps 2 ceFT4 2 0 PUnit.unit (Y - 2) := by
    unfold Model.gT Model.gF Model.c
    simp only [ceModel4, Kernel.const_apply, ↓reduceIte]
    rw [ceMu1_integral]
    simp only [sub_zero]
    ring
  rw [hg, ce4_comps2_eq Y, ce4_comps2_eq (Y - 2)]
  split_ifs <;> linarith

private lemma ce4_g1_argmin :
    argminSet ((ceModel4).gT 2 ceFT4 1 0 PUnit.unit) = {-1} := by
  ext z
  simp only [argminSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  have hm1 : (ceModel4).gT 2 ceFT4 1 0 PUnit.unit (-1) = 11 := by
    rw [ce4_g1_eq]; norm_num
  constructor
  · intro hz
    have hle := hz (-1)
    rw [hm1, ce4_g1_eq] at hle
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · split_ifs at hle <;> linarith
    · split_ifs at hle <;> linarith
  · rintro rfl w
    rw [hm1, ce4_g1_eq]
    split_ifs <;> linarith

private lemma ce4_fPlus_g1 (Y : ℝ) :
    fPlus ((ceModel4).gT 2 ceFT4 1 0 PUnit.unit) Y =
      if Y ≤ -1 then 11 else (ceModel4).gT 2 ceFT4 1 0 PUnit.unit Y := by
  unfold fPlus
  have hmin : ∀ w, 11 ≤ (ceModel4).gT 2 ceFT4 1 0 PUnit.unit w := fun w => by
    rw [ce4_g1_eq]; split_ifs <;> linarith
  have hm1 : (ceModel4).gT 2 ceFT4 1 0 PUnit.unit (-1) = 11 := by
    rw [ce4_g1_eq]; norm_num
  split_ifs with hY
  · apply le_antisymm
    · refine csInf_le ⟨11, ?_⟩ ⟨-1, hY, hm1⟩; rintro _ ⟨w, _, rfl⟩; exact hmin w
    · refine le_csInf ⟨11, -1, hY, hm1⟩ ?_; rintro _ ⟨w, _, rfl⟩; exact hmin w
  · push Not at hY
    have hlb : ∀ w, Y ≤ w →
        (ceModel4).gT 2 ceFT4 1 0 PUnit.unit Y ≤
        (ceModel4).gT 2 ceFT4 1 0 PUnit.unit w := fun w hw => by
      rw [ce4_g1_eq, ce4_g1_eq]
      split_ifs <;> linarith
    apply le_antisymm
    · refine csInf_le ⟨(ceModel4).gT 2 ceFT4 1 0 PUnit.unit Y, ?_⟩ ⟨Y, Set.mem_Ici.mpr le_rfl, rfl⟩
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
    · refine le_csInf ⟨(ceModel4).gT 2 ceFT4 1 0 PUnit.unit Y, Y, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw

private lemma ce4_gamma1_eq (Y : ℝ) :
    (ceModel4).gamma 1 PUnit.unit Y =
      if Y ≤ 0 then -28 * Y + 20 else if Y ≤ 2 then -14 * Y + 20 else -8 := by
  unfold Model.gamma Model.Hext
  simp only [ceModel4, Kernel.const_apply, ↓reduceIte, Nat.zero_lt_one, ↓reduceDIte]
  rw [ceMu1_integral, ceMu1_integral]
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

private lemma ce4_u1_eq (Y : ℝ) :
    (ceModel4).uT 2 ceFT4 1 0 PUnit.unit Y =
      if Y ≤ -1 then -31 * Y + 31
      else if Y ≤ 0 then 89 * Y + 151
      else if Y ≤ 1 then -(29 / 2) * Y + 151
      else if Y ≤ 2 then (213 / 2) * Y + 30
      else 3 * Y + 237 := by
  have hcR : (ceModel4).cR 0 = 3 := by
    simp [Model.cR, Model.h, Model.Hext, ceModel4]; norm_num
  unfold Model.uT Model.uF
  simp only [Fin.val_zero, ↓reduceDIte, hcR]
  change (ceModel4).gamma 1 PUnit.unit Y - 3 * Y +
      fPlus ((ceModel4).gT 2 ceFT4 1 0 PUnit.unit) Y = _
  rw [ce4_gamma1_eq, ce4_fPlus_g1, ce4_g1_eq]
  split_ifs <;> linarith

private lemma ce4_u1_ge62 (Y : ℝ) : 62 ≤ (ceModel4).uT 2 ceFT4 1 0 PUnit.unit Y := by
  rw [ce4_u1_eq]; split_ifs <;> linarith

private lemma ce4_u1_m1 : (ceModel4).uT 2 ceFT4 1 0 PUnit.unit (-1) = 62 := by
  rw [ce4_u1_eq]; norm_num

private lemma ce4_w1_eq_def (Y : ℝ) :
    (ceModel4).wT 2 ceFT4 1 0 PUnit.unit Y =
      14 * Y + fPlus ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit) (min Y 0) +
        fMinus ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit) Y := by
  have hcE : (ceModel4).cE 0 = 14 := by simp [Model.cE, ceModel4]; norm_num
  simp [Model.wT, Model.wF, karushW, Model.vF, Model.uT, negPartMin, hcE]

private lemma ce4_fPlus_u1_ge62 (z : ℝ) :
    62 ≤ fPlus ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit) z := by
  unfold fPlus
  refine le_csInf ⟨(ceModel4).uT 2 ceFT4 1 0 PUnit.unit z, z, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨w, _, rfl⟩; exact ce4_u1_ge62 w

private lemma ce4_fPlus_u1_le_m1 {z : ℝ} (hz : z ≤ -1) :
    fPlus ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit) z = 62 := by
  apply le_antisymm
  · refine csInf_le ⟨62, ?_⟩ ⟨-1, hz, ce4_u1_m1⟩
    rintro _ ⟨w, _, rfl⟩; exact ce4_u1_ge62 w
  · exact ce4_fPlus_u1_ge62 z

private lemma ce4_fMinus_u1_nonneg (Y : ℝ) :
    0 ≤ fMinus ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit) Y := by
  unfold fMinus
  have hrange : sInf (Set.range ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit)) = 62 := by
    apply le_antisymm
    · refine csInf_le ⟨62, ?_⟩ ⟨-1, ce4_u1_m1⟩; rintro _ ⟨w, rfl⟩; exact ce4_u1_ge62 w
    · refine le_csInf ⟨62, -1, ce4_u1_m1⟩ ?_; rintro _ ⟨w, rfl⟩; exact ce4_u1_ge62 w
  rw [hrange]
  have hle : 62 ≤ sInf ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit '' Set.Iic Y) := by
    refine le_csInf ⟨(ceModel4).uT 2 ceFT4 1 0 PUnit.unit Y, Y, Set.mem_Iic.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨w, _, rfl⟩; exact ce4_u1_ge62 w
  linarith

private lemma ce4_fMinus_u1_le_m1 {Y : ℝ} (hY : Y ≤ -1) :
    fMinus ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit) Y = -31 * Y - 31 := by
  unfold fMinus
  have hrange : sInf (Set.range ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit)) = 62 := by
    apply le_antisymm
    · refine csInf_le ⟨62, ?_⟩ ⟨-1, ce4_u1_m1⟩; rintro _ ⟨w, rfl⟩; exact ce4_u1_ge62 w
    · refine le_csInf ⟨62, -1, ce4_u1_m1⟩ ?_; rintro _ ⟨w, rfl⟩; exact ce4_u1_ge62 w
  rw [hrange]
  have hval : (ceModel4).uT 2 ceFT4 1 0 PUnit.unit Y = -31 * Y + 31 := by
    rw [ce4_u1_eq, if_pos hY]
  have hlb : ∀ w, w ≤ Y → -31 * Y + 31 ≤ (ceModel4).uT 2 ceFT4 1 0 PUnit.unit w := fun w hw => by
    rw [ce4_u1_eq, if_pos (hw.trans hY)]; linarith
  have hs : sInf ((ceModel4).uT 2 ceFT4 1 0 PUnit.unit '' Set.Iic Y) = -31 * Y + 31 := by
    apply le_antisymm
    · refine csInf_le ⟨-31 * Y + 31, ?_⟩ ⟨Y, Set.mem_Iic.mpr le_rfl, hval⟩
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
    · refine le_csInf ⟨-31 * Y + 31, Y, Set.mem_Iic.mpr le_rfl, hval⟩ ?_
      rintro _ ⟨w, hw, rfl⟩; exact hlb w hw
  rw [hs]; ring

private lemma ce4_w1_min : (-1 : ℝ) ∈ argminSet ((ceModel4).wT 2 ceFT4 1 0 PUnit.unit) := by
  intro Y
  have hm1 : (ceModel4).wT 2 ceFT4 1 0 PUnit.unit (-1) = 48 := by
    rw [ce4_w1_eq_def, min_eq_left (by norm_num), ce4_fPlus_u1_le_m1 le_rfl,
      ce4_fMinus_u1_le_m1 le_rfl]
    ring
  rw [hm1, ce4_w1_eq_def]
  rcases le_total Y (-1) with hY | hY
  · rw [min_eq_left (by linarith), ce4_fPlus_u1_le_m1 hY, ce4_fMinus_u1_le_m1 hY]
    linarith
  · have hfp := ce4_fPlus_u1_ge62 (min Y 0)
    have hfm := ce4_fMinus_u1_nonneg Y
    linarith

private lemma ce4_nondeg : (ceModel4).Nondeg 2 ceFT4 1 := by
  intro s hs1 hs2 j ω
  have hj : j = 0 := Fin.ext (by omega)
  cases ω
  subst hj
  have hs_cases : s = 1 ∨ s = 2 := by omega
  rcases hs_cases with rfl | rfl
  · refine ⟨⟨-1, fun x => ?_⟩, ⟨-1, fun x => ?_⟩, ⟨-1, ce4_w1_min⟩, fun Y => ?_⟩
    · rw [ce4_g1_eq, ce4_g1_eq]; norm_num; split_ifs <;> linarith
    · rw [ce4_u1_m1]; exact ce4_u1_ge62 x
    · simp only [ceModel4, Kernel.const_apply, ↓reduceIte]
      exact ceMu1_integrable _
  · refine ⟨⟨-1, fun x => ?_⟩, ⟨-1, fun x => ?_⟩, ⟨-1, fun x => ?_⟩, fun Y => ?_⟩
    · rw [ce4_g2_eq, ce4_g2_eq]; norm_num
      rcases le_total (x + 1) 0 with h | h
      · rw [abs_of_nonpos h]; linarith
      · rw [abs_of_nonneg h]; linarith
    · rw [ce4_u2_eq, ce4_u2_eq]; norm_num; split_ifs <;> linarith
    · rw [ce4_w2_eq, ce4_w2_eq]; norm_num; split_ifs <;> linarith
    · simp only [ceModel4, ceMu0, Kernel.const_apply, OfNat.ofNat_ne_one, ↓reduceIte]
      exact integrable_dirac (by simp)

theorem solution : ¬ (∀ {N : ℕ} {Ω : Type} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (M : Model N Ω) (hM : M.Standing) (T : ℕ)
    (fT : Fin N → Ω → ℝ → ℝ) (hfT : ∀ j ω, ConvexOn ℝ Set.univ (fT j ω)) (t : ℕ) (ht : 1 ≤ t)
    (htT : t ≤ T) (hnd : M.Nondeg T fT t)
    (hgN : ∀ j : Fin N, j.val + 1 = N → ∀ ω, BddAbove (argminSet (M.gT T fT t j ω))),
    ∀ ω (y : Fin N → ℝ), Monotone y → ∃ s : Sched N,
      (∀ j, (s.YE j : EReal) = nebsE (M.SEt T fT t ω) (fun i => (y i : EReal)) j) ∧
      (∀ j, (s.YR j : EReal) =
        nebsR (M.SEt T fT t ω) (M.SRt T fT t ω) (fun i => (y i : EReal)) j) ∧
      (∀ j, (s.Y j : EReal) =
        nebsY (M.SEt T fT t ω) (M.SRt T fT t ω) (M.St T fT t ω) (fun i => (y i : EReal)) j) ∧
      M.IsOptimalDecision t (fun ω' y' => ∑ j, M.comps T fT (t + 1) j ω' (y' j))
        (Sched.FeasRelax y) ω s ∧
      (M.RevRegNonneg →
        M.IsOptimalDecision t (fun ω' y' => ∑ j, M.comps T fT (t + 1) j ω' (y' j))
          (Sched.FeasOrig y) ω s)) := by
  intro h
  have hgN : ∀ j : Fin 1, j.val + 1 = 1 → ∀ ω,
      BddAbove (argminSet ((ceModel4).gT 2 ceFT4 1 j ω)) := by
    intro j _ ω
    have hj : j = 0 := Fin.ext (by omega)
    cases ω; subst hj
    rw [ce4_g1_argmin]
    exact bddAbove_singleton
  have hres := h (N := 1) (Ω := PUnit.{1})
    ceModel4 ceModel4_standing 2 ceFT4 ceFT4_convex 1 le_rfl (by omega)
    ce4_nondeg hgN PUnit.unit (fun _ => 0) (fun _ _ _ => le_rfl)
  rcases hres with ⟨s, hsYE, hsYR, hsY, hsOpt, _⟩
  have hSE_le : (ceModel4).SEt 2 ceFT4 1 PUnit.unit 0 ≤ (0 : EReal) := by
    unfold Model.SEt infArgmin
    have hm1_le : sInf ((fun x : ℝ => (x : EReal)) '' argminSet ((ceModel4).wT 2 ceFT4 1 0 PUnit.unit)) ≤
        ((-1 : ℝ) : EReal) := sInf_le ⟨-1, ce4_w1_min, rfl⟩
    exact hm1_le.trans (EReal.coe_le_coe_iff.mpr (by norm_num))
  have hS_le : (ceModel4).St 2 ceFT4 1 PUnit.unit 0 ≤ (0 : EReal) := by
    unfold Model.St supArgmin
    rw [ce4_g1_argmin]
    simp only [Set.image_singleton, sSup_singleton]
    exact EReal.coe_le_coe_iff.mpr (by norm_num)
  have hYE0 : s.YE 0 = 0 := by
    have h1 := hsYE 0
    rw [nebsE] at h1
    simp only [Fin.val_zero, zero_add, lt_self_iff_false, ↓reduceDIte, EReal.coe_zero] at h1
    rw [max_eq_left hSE_le] at h1
    exact EReal.coe_eq_coe_iff.mp (h1.trans EReal.coe_zero.symm)
  have hYR0 : s.YR 0 = 0 := by
    have h1 := hsYR 0
    unfold nebsR at h1
    simp only [Fin.val_zero, ↓reduceDIte] at h1
    have hne : nebsE ((ceModel4).SEt 2 ceFT4 1 PUnit.unit) (fun _ => ((0 : ℝ) : EReal)) 0 = (0 : EReal) := by
      rw [← hsYE 0, hYE0, EReal.coe_zero]
    rw [hne, min_self] at h1
    have hmax : max (0 : EReal) (min ((ceModel4).SRt 2 ceFT4 1 PUnit.unit 0) 0) = 0 :=
      max_eq_left (min_le_right _ _)
    rw [hmax] at h1
    exact EReal.coe_eq_coe_iff.mp (h1.trans EReal.coe_zero.symm)
  have hY0 : s.Y 0 = 0 := by
    have h1 := hsY 0
    unfold nebsY at h1
    simp only [Fin.val_zero, zero_add, lt_self_iff_false, ↓reduceDIte] at h1
    have hnr : nebsR ((ceModel4).SEt 2 ceFT4 1 PUnit.unit) ((ceModel4).SRt 2 ceFT4 1 PUnit.unit)
        (fun _ => ((0 : ℝ) : EReal)) 0 = (0 : EReal) := by
      rw [← hsYR 0, hYR0, EReal.coe_zero]
    rw [hnr, max_eq_left hS_le] at h1
    exact EReal.coe_eq_coe_iff.mp (h1.trans EReal.coe_zero.symm)
  let s' : Sched 1 := ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩
  have hs'_feas : Sched.FeasRelax (fun _ => 0) s' := by
    refine ⟨⟨fun _ => by norm_num [s'], fun i j hij => by omega,
      fun _ _ => by simp [s', negPartMin], fun i j hij => by omega,
      fun _ => le_rfl, fun _ => le_rfl⟩, fun i j hij => by omega⟩
  have hs'_ci : (ceModel4).ContIntegrable 1
      (fun ω' y' => ∑ j, (ceModel4).comps 2 ceFT4 2 j ω' (y' j)) PUnit.unit s' := by
    unfold Model.ContIntegrable
    simp only [ceModel4, Kernel.const_apply, ↓reduceIte]
    exact ceMu1_integrable _
  have hopt_le := hsOpt.2.2 s' hs'_feas hs'_ci
  have hcE : (ceModel4).cE 0 = 14 := by simp [Model.cE, ceModel4]; norm_num
  have hcR : (ceModel4).cR 0 = 3 := by simp [Model.cR, Model.h, Model.Hext, ceModel4]; norm_num
  have hc : (ceModel4).c 0 = 1 := by simp [Model.c, ceModel4]
  have hobj_s : (ceModel4).stageObj 1
      (fun ω' y' => ∑ j, (ceModel4).comps 2 ceFT4 2 j ω' (y' j)) PUnit.unit s = 151 := by
    have hfl0 : firstLoc s.YR = 0 := by
      unfold firstLoc
      simp only [Nat.zero_lt_one, ↓reduceDIte]
      exact hYR0
    unfold Model.stageObj
    rw [hfl0]
    simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hYE0, hYR0, hY0, hcE, hcR, hc, Model.nextState]
    rw [ce4_gamma1_eq]
    have hκ : (ceModel4).κ 1 PUnit.unit = ceMu1 := by simp [ceModel4]
    have hα : (ceModel4).α = 1 / 2 := rfl
    rw [hκ, hα, ceMu1_integral]
    simp only [sub_zero, zero_sub, ce4_comps2_eq]
    norm_num
  have hobj_s' : (ceModel4).stageObj 1
      (fun ω' y' => ∑ j, (ceModel4).comps 2 ceFT4 2 j ω' (y' j)) PUnit.unit s' = 301 / 2 := by
    unfold Model.stageObj firstLoc
    simp only [Nat.zero_lt_one, ↓reduceDIte, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, s', hcE, hcR, hc, Model.nextState]
    rw [ce4_gamma1_eq]
    have hκ : (ceModel4).κ 1 PUnit.unit = ceMu1 := by simp [ceModel4]
    have hα : (ceModel4).α = 1 / 2 := rfl
    rw [hκ, hα, ceMu1_integral]
    simp only [sub_zero, ce4_comps2_eq]
    norm_num
  rw [hobj_s, hobj_s'] at hopt_le
  linarith
