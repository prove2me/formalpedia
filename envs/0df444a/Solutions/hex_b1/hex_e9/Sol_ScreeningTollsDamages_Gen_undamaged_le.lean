-- Prove2me | solution 1 for ScreeningTollsDamages.Gen.undamaged_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:09:50.477499+00:00
-- url     : https://prove2.me/submissions/ce0426fd-5b91-4de6-8e7e-c9211fdc34aa

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory ScreeningTollsDamages ScreeningTollsDamages.Mechanism

namespace INFUD

theorem choice_A (cA cB : ℝ) (q : ℝ × ℝ) :
    tollChoice cA cB q = some Good.A ↔ (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) := by
  unfold tollChoice; split_ifs with h1 h2 <;> simp_all

theorem choice_B (cA cB : ℝ) (q : ℝ × ℝ) :
    tollChoice cA cB q = some Good.B ↔
      (¬ (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) ∧ (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB)) := by
  unfold tollChoice; split_ifs with h1 h2 <;> simp_all

theorem utilA {M : Mechanism} {q : ℝ × ℝ} (p : ℝ × ℝ) (h : M.good q = some Good.A) :
    M.util p q = M.qual q * p.1 - M.toll q := by
  simp [Mechanism.util, h, value]

theorem utilB {M : Mechanism} {q : ℝ × ℝ} (p : ℝ × ℝ) (h : M.good q = some Good.B) :
    M.util p q = M.qual q * p.2 - M.toll q := by
  simp [Mechanism.util, h, value]

theorem utilN {M : Mechanism} {q : ℝ × ℝ} (p : ℝ × ℝ) (h : M.good q = none) :
    M.util p q = 0 := by
  simp [Mechanism.util, h]

/-- Abstract counting contradiction: a set `S` squeezed between `Y` and `X` that also contains a
positive-mass set `K` disjoint from `Y` forces `μ X > μ Y`. -/
theorem mass_contra {μ : Measure (ℝ × ℝ)} {X S Y K : Set (ℝ × ℝ)}
    (hSX : S ⊆ X) (hYS : Y ⊆ S) (hKS : K ⊆ S) (hKY : Disjoint K Y) (hK : MeasurableSet K)
    (hpos : 0 < μ K) (hXY : μ X ≤ μ Y) (hYfin : μ Y ≠ ⊤) : False := by
  have h1 : μ Y + μ K ≤ μ Y := by
    rw [← measure_union hKY.symm hK]
    exact (measure_mono (Set.union_subset hYS hKS)).trans ((measure_mono hSX).trans hXY)
  exact absurd h1 (not_le.mpr (ENNReal.lt_add_right hYfin hpos.ne'))

/-- A closed box strictly inside `(0, L)²` has positive mass under a density that is continuous
on `[0, L]²` and positive on `(0, L)²`. -/
theorem box_pos {L : ℝ} (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    {a1 a2 b1 b2 : ℝ} (ha1 : 0 < a1) (ha : a1 < a2) (ha2 : a2 < L)
    (hb1 : 0 < b1) (hb : b1 < b2) (hb2 : b2 < L) :
    0 < densityMeasure L g (Set.Icc a1 a2 ×ˢ Set.Icc b1 b2) := by
  set K := Set.Icc a1 a2 ×ˢ Set.Icc b1 b2 with hKdef
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hKO : K ⊆ Set.Ioo 0 L ×ˢ Set.Ioo 0 L := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨⟨by simp only at *; linarith, by simp only at *; linarith⟩,
      ⟨by simp only at *; linarith, by simp only at *; linarith⟩⟩
  have hKT : K ⊆ typeSquare L := fun p hp => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hKO hp
    exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(a1, b1), ⟨⟨le_rfl, ha.le⟩, ⟨le_rfl, hb.le⟩⟩⟩
  obtain ⟨p0, hp0, hmin⟩ := hKc.exists_isMinOn hKne (hgc.mono hKT)
  have hm : 0 < g p0.1 p0.2 := hgpos p0 (hKO hp0)
  have hvol : 0 < volume K := by
    rw [hKdef, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have e : (volume.restrict (typeSquare L)) K = volume K := by
    rw [Measure.restrict_apply hKm, Set.inter_eq_left.mpr hKT]
  have hlow : ∫⁻ _ in K, ENNReal.ofReal (g p0.1 p0.2) ∂(volume.restrict (typeSquare L)) ≤
      ∫⁻ p in K, ENNReal.ofReal (g p.1 p.2) ∂(volume.restrict (typeSquare L)) := by
    refine lintegral_mono_ae ((ae_restrict_iff' hKm).2 (Filter.Eventually.of_forall fun p hp => ?_))
    exact ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin p hp)
  rw [setLIntegral_const, e] at hlow
  unfold densityMeasure
  rw [withDensity_apply _ hKm]
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' hvol.ne') hlow

end INFUD

open INFUD in
theorem solution {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    (sA sB cA cB : ℝ) (hsA : 0 < sA) (hsB : 0 < sB)
    (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (M : Mechanism) (hM : M.Feasible (typeSquare L) (densityMeasure L g) sA sB)
    (hND : NoDamage (typeSquare L) M) :
    ∀ q ∈ typeSquare L, M.util q q ≤ max (max (q.1 - cA) 0) (max (q.2 - cB) 0) := by
  set T := typeSquare L with hTdef
  set μ := densityMeasure L g with hμ
  obtain ⟨⟨hW1, hWt, hWq, hWA, hWB⟩, hIC, hIR, hSA, hSB⟩ := hM
  obtain ⟨hcA, hcB, hmA, hmB⟩ := hmc
  set Aset : Set (ℝ × ℝ) := {q | q ∈ T ∧ M.good q = some Good.A} with hAset
  set Bset : Set (ℝ × ℝ) := {q | q ∈ T ∧ M.good q = some Good.B} with hBset
  set TA : Set (ℝ × ℝ) := {q | q ∈ T ∧ (tollMech cA cB).good q = some Good.A} with hTAdef
  set TB : Set (ℝ × ℝ) := {q | q ∈ T ∧ (tollMech cA cB).good q = some Good.B} with hTBdef
  have hTA : μ TA = ENNReal.ofReal sA := hmA
  have hTB : μ TB = ENNReal.ofReal sB := hmB
  have hAle : μ Aset ≤ μ TA := by rw [hTA]; exact hSA
  have hBle : μ Bset ≤ μ TB := by rw [hTB]; exact hSB
  have memTA : ∀ q, q ∈ TA → q ∈ T ∧ 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA := fun q hq =>
    ⟨hq.1, (choice_A cA cB q).1 hq.2⟩
  have memTB : ∀ q, q ∈ TB → q ∈ T ∧ 0 < q.2 - cB ∧ q.1 - cA < q.2 - cB := fun q hq =>
    ⟨hq.1, ((choice_B cA cB q).1 hq.2).2⟩
  have hTBm : MeasurableSet TB := by
    have e : TB = T ∩ ({q : ℝ × ℝ | 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA}ᶜ ∩
        ({q : ℝ × ℝ | 0 < q.2 - cB} ∩ {q : ℝ × ℝ | q.1 - cA < q.2 - cB})) := by
      ext q
      constructor
      · intro hq
        have := (choice_B cA cB q).1 hq.2
        exact ⟨hq.1, this.1, this.2.1, this.2.2⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, (choice_B cA cB q).2 ⟨h2, h3, h4⟩⟩
    rw [e]
    refine (measurableSet_Icc.prod measurableSet_Icc).inter (MeasurableSet.inter ?_ ?_)
    · exact ((measurableSet_lt measurable_const (measurable_fst.sub_const _)).inter
        (measurableSet_le (measurable_snd.sub_const _) (measurable_fst.sub_const _))).compl
    · exact (measurableSet_lt measurable_const (measurable_snd.sub_const _)).inter
        (measurableSet_lt (measurable_fst.sub_const _) (measurable_snd.sub_const _))
  have hTAB : Disjoint TA TB := by
    rw [Set.disjoint_left]
    intro q h1 h2
    have := h1.2.symm.trans h2.2
    cases this
  have hcAL : cA < L := by
    by_contra h
    push Not at h
    have hE : TA = ∅ := Set.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨⟨⟨_, h2⟩, _⟩, h3, _⟩ := memTA q hq
      linarith
    have h0 : μ TA = 0 := by rw [hE, measure_empty]
    rw [hTA] at h0
    exact (ENNReal.ofReal_pos.mpr hsA).ne' h0
  have hcBL : cB < L := by
    by_contra h
    push Not at h
    have hE : TB = ∅ := Set.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨⟨_, ⟨_, h2⟩⟩, h3, _⟩ := memTB q hq
      linarith
    have h0 : μ TB = 0 := by rw [hE, measure_empty]
    rw [hTB] at h0
    exact (ENNReal.ofReal_pos.mpr hsB).ne' h0
  -- qualities of allocated types are one
  have hq1 : ∀ q ∈ T, M.good q ≠ none → M.qual q = 1 := hND
  -- a cheap A option lower-bounds every utility
  have lowA : ∀ q0 ∈ T, M.good q0 = some Good.A → ∀ q ∈ T, q.1 - M.toll q0 ≤ M.util q q := by
    intro q0 h0 hg q hq
    have := hIC q hq q0 h0
    rw [utilA q hg, hq1 q0 h0 (by rw [hg]; simp)] at this
    linarith
  have lowB : ∀ q0 ∈ T, M.good q0 = some Good.B → ∀ q ∈ T, q.2 - M.toll q0 ≤ M.util q q := by
    intro q0 h0 hg q hq
    have := hIC q hq q0 h0
    rw [utilB q hg, hq1 q0 h0 (by rw [hg]; simp)] at this
    linarith
  have alloc : ∀ q, 0 < M.util q q → M.good q = some Good.A ∨ M.good q = some Good.B := by
    intro q hq
    rcases h : M.good q with _ | g
    · rw [utilN q h] at hq; exact absurd hq (lt_irrefl 0)
    · cases g
      · exact Or.inl rfl
      · exact Or.inr rfl
  have ownA : ∀ q ∈ T, M.good q = some Good.A → M.util q q = q.1 - M.toll q := by
    intro q hq hg
    rw [utilA q hg, hq1 q hq (by rw [hg]; simp)]; ring
  have ownB : ∀ q ∈ T, M.good q = some Good.B → M.util q q = q.2 - M.toll q := by
    intro q hq hg
    rw [utilB q hg, hq1 q hq (by rw [hg]; simp)]; ring
  have inT : ∀ {a1 a2 b1 b2 : ℝ}, 0 < a1 → a2 < L → 0 < b1 → b2 < L →
      Set.Icc a1 a2 ×ˢ Set.Icc b1 b2 ⊆ T := by
    intro a1 a2 b1 b2 h1 h2 h3 h4 q hq
    obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ := hq
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- both goods offered below the market-clearing tolls
  have both : ∀ q0 ∈ T, M.good q0 = some Good.A → M.toll q0 < cA →
      ∀ q1 ∈ T, M.good q1 = some Good.B → M.toll q1 < cB → False := by
    intro q0 h0 hg0 ht0 q1 h1 hg1 ht1
    have t0 := (hW1 q0 h0).1
    have t1 := (hW1 q1 h1).1
    set t := M.toll q0
    set t' := M.toll q1
    set d := (cA - t) / 3 with hd
    set e := min cB L with he
    have hdp : 0 < d := by rw [hd]; linarith
    have hep : 0 < e := lt_min (by linarith) hL
    have heB : e ≤ cB := min_le_left _ _
    have heL : e ≤ L := min_le_right _ _
    refine mass_contra (μ := μ) (X := Aset ∪ Bset)
      (S := {q | q ∈ T ∧ (0 < q.1 - t ∨ 0 < q.2 - t')}) (Y := TA ∪ TB)
      (K := Set.Icc (t + d) (t + 2 * d) ×ˢ Set.Icc (e / 3) (e / 2)) ?_ ?_ ?_ ?_
      (measurableSet_Icc.prod measurableSet_Icc) ?_ ?_ ?_
    · rintro q ⟨hq, hpos⟩
      have hu : 0 < M.util q q := by
        rcases hpos with h | h
        · linarith [lowA q0 h0 hg0 q hq]
        · linarith [lowB q1 h1 hg1 q hq]
      rcases alloc q hu with h | h
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, h⟩
    · rintro q (hq | hq)
      · obtain ⟨hT, h1, _⟩ := memTA q hq
        exact ⟨hT, Or.inl (by linarith)⟩
      · obtain ⟨hT, h1, _⟩ := memTB q hq
        exact ⟨hT, Or.inr (by linarith)⟩
    · intro q hq
      refine ⟨inT (by linarith) (by linarith) (by positivity) (by linarith) hq, Or.inl ?_⟩
      obtain ⟨⟨x1, _⟩, _⟩ := hq
      linarith
    · rw [Set.disjoint_left]
      rintro q ⟨⟨_, x2⟩, ⟨_, y2⟩⟩ (hq | hq)
      · obtain ⟨_, h1, _⟩ := memTA q hq; linarith
      · obtain ⟨_, h1, _⟩ := memTB q hq; linarith
    · exact box_pos g hgc hgpos (by linarith) (by linarith) (by linarith) (by positivity)
        (by linarith) (by linarith)
    · calc μ (Aset ∪ Bset) ≤ μ Aset + μ Bset := measure_union_le _ _
        _ ≤ μ TA + μ TB := add_le_add hAle hBle
        _ = μ (TA ∪ TB) := (measure_union hTAB hTBm).symm
    · rw [measure_union hTAB hTBm, hTA, hTB]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  -- only good A offered below its market-clearing toll
  have onlyA : ∀ q0 ∈ T, M.good q0 = some Good.A → M.toll q0 < cA →
      (∀ q ∈ T, M.good q = some Good.B → cB ≤ M.toll q) → False := by
    intro q0 h0 hg0 ht0 hB
    have t0 := (hW1 q0 h0).1
    set t := M.toll q0
    set d := (cA - t) / 3 with hd
    set e := min d L with he
    have hdp : 0 < d := by rw [hd]; linarith
    have hep : 0 < e := lt_min hdp hL
    have hed : e ≤ d := min_le_left _ _
    have heL : e ≤ L := min_le_right _ _
    refine mass_contra (μ := μ) (X := Aset)
      (S := {q | q ∈ T ∧ 0 < q.1 - t ∧ q.2 - cB < q.1 - t}) (Y := TA)
      (K := Set.Icc (t + d) (t + 2 * d) ×ˢ Set.Icc (e / 3) (e / 2)) ?_ ?_ ?_ ?_
      (measurableSet_Icc.prod measurableSet_Icc) ?_ hAle ?_
    · rintro q ⟨hq, hpos, hlt⟩
      have hl := lowA q0 h0 hg0 q hq
      rcases alloc q (by linarith) with h | h
      · exact ⟨hq, h⟩
      · have := ownB q hq h
        have := hB q hq h
        linarith
    · intro q hq
      obtain ⟨hT, h1, h2⟩ := memTA q hq
      exact ⟨hT, by linarith, by linarith⟩
    · intro q hq
      refine ⟨inT (by linarith) (by linarith) (by positivity) (by linarith) hq, ?_, ?_⟩
      · obtain ⟨⟨x1, _⟩, _⟩ := hq; linarith
      · obtain ⟨⟨x1, _⟩, ⟨_, y2⟩⟩ := hq; linarith
    · rw [Set.disjoint_left]
      rintro q ⟨⟨_, x2⟩, _⟩ hq
      obtain ⟨_, h1, _⟩ := memTA q hq; linarith
    · exact box_pos g hgc hgpos (by linarith) (by linarith) (by linarith) (by positivity)
        (by linarith) (by linarith)
    · rw [hTA]; exact ENNReal.ofReal_ne_top
  -- only good B offered below its market-clearing toll
  have onlyB : ∀ q1 ∈ T, M.good q1 = some Good.B → M.toll q1 < cB →
      (∀ q ∈ T, M.good q = some Good.A → cA ≤ M.toll q) → False := by
    intro q1 h1 hg1 ht1 hA
    have t1 := (hW1 q1 h1).1
    set t' := M.toll q1
    set d := (cB - t') / 3 with hd
    set e := min d L with he
    have hdp : 0 < d := by rw [hd]; linarith
    have hep : 0 < e := lt_min hdp hL
    have hed : e ≤ d := min_le_left _ _
    have heL : e ≤ L := min_le_right _ _
    refine mass_contra (μ := μ) (X := Bset)
      (S := {q | q ∈ T ∧ 0 < q.2 - t' ∧ q.1 - cA < q.2 - t'}) (Y := TB)
      (K := Set.Icc (e / 3) (e / 2) ×ˢ Set.Icc (t' + d) (t' + 2 * d)) ?_ ?_ ?_ ?_
      (measurableSet_Icc.prod measurableSet_Icc) ?_ hBle ?_
    · rintro q ⟨hq, hpos, hlt⟩
      have hl := lowB q1 h1 hg1 q hq
      rcases alloc q (by linarith) with h | h
      · have := ownA q hq h
        have := hA q hq h
        linarith
      · exact ⟨hq, h⟩
    · intro q hq
      obtain ⟨hT, h1, h2⟩ := memTB q hq
      exact ⟨hT, by linarith, by linarith⟩
    · intro q hq
      refine ⟨inT (by positivity) (by linarith) (by linarith) (by linarith) hq, ?_, ?_⟩
      · obtain ⟨_, ⟨y1, _⟩⟩ := hq; linarith
      · obtain ⟨⟨_, x2⟩, ⟨y1, _⟩⟩ := hq; linarith
    · rw [Set.disjoint_left]
      rintro q ⟨_, ⟨_, y2⟩⟩ hq
      obtain ⟨_, h1, _⟩ := memTB q hq; linarith
    · exact box_pos g hgc hgpos (by positivity) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)
    · rw [hTB]; exact ENNReal.ofReal_ne_top
  have noA : ∀ q0 ∈ T, M.good q0 = some Good.A → cA ≤ M.toll q0 := by
    intro q0 h0 hg
    by_contra hlt
    push Not at hlt
    by_cases hB : ∀ q ∈ T, M.good q = some Good.B → cB ≤ M.toll q
    · exact onlyA q0 h0 hg hlt hB
    · push Not at hB
      obtain ⟨q1, h1, hg1, hlt1⟩ := hB
      exact both q0 h0 hg hlt q1 h1 hg1 hlt1
  have noB : ∀ q1 ∈ T, M.good q1 = some Good.B → cB ≤ M.toll q1 := by
    intro q1 h1 hg
    by_contra hlt
    push Not at hlt
    by_cases hA : ∀ q ∈ T, M.good q = some Good.A → cA ≤ M.toll q
    · exact onlyB q1 h1 hg hlt hA
    · push Not at hA
      obtain ⟨q0, h0, hg0, hlt0⟩ := hA
      exact both q0 h0 hg0 hlt0 q1 h1 hg hlt
  intro q hq
  rcases h : M.good q with _ | g
  · rw [utilN q h]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  · cases g
    · rw [ownA q hq h]
      have := noA q hq h
      exact le_trans (le_trans (by linarith) (le_max_left _ _)) (le_max_left _ _)
    · rw [ownB q hq h]
      have := noB q hq h
      exact le_trans (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _)
