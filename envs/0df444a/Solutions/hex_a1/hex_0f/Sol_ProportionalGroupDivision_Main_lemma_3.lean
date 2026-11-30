-- Prove2me | solution 1 for ProportionalGroupDivision.Main.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:25:06.169761+00:00
-- url     : https://prove2.me/submissions/0f52399d-f089-4245-b9a5-a95dcf43b543

import Mathlib
import Definitions.hex_c3.hex_95.Def_ProportionalGroupDivision_Main_Model
import Definitions.hex_54.hex_ae.Def_ProportionalGroupDivision_Main_Discrepancy

open scoped BigOperators ENNReal

namespace ProportionalGroupDivision.Main
namespace L3aux

theorem exists_top {α : Type} [DecidableEq α] (f : α → ℝ) :
    ∀ (h : ℕ) (R : Finset α), h ≤ R.card →
      ∃ C ⊆ R, C.card = h ∧ ∀ g ∈ R, g ∉ C → ∀ t ∈ C, f g ≤ f t := by
  intro h
  induction h with
  | zero => intro R _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ h ih =>
    intro R hR
    have hne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmax⟩ := R.exists_max_image f hne
    have hc : h ≤ (R.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨C, hCs, hCc, hCp⟩ := ih (R.erase a) hc
    have haC : a ∉ C := fun h' => by simpa using hCs h'
    refine ⟨insert a C, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact Finset.mem_of_mem_erase (hCs hx)
    · rw [Finset.card_insert_of_notMem haC, hCc]
    · intro g hg hgC t ht
      have hga : g ≠ a := fun e => hgC (e ▸ Finset.mem_insert_self _ _)
      have hgC' : g ∉ C := fun e => hgC (Finset.mem_insert_of_mem e)
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hmax g hg
      · exact hCp g (Finset.mem_erase.mpr ⟨hga, hg⟩) hgC' t ht

theorem avg_top {α : Type} [DecidableEq α] (f : α → ℝ) (R C : Finset α) (hCR : C ⊆ R)
    (hdom : ∀ g ∈ R, g ∉ C → ∀ t ∈ C, f g ≤ f t) :
    (C.card : ℝ) * ∑ g ∈ R, f g ≤ (R.card : ℝ) * ∑ g ∈ C, f g := by
  rcases C.eq_empty_or_nonempty with hC | hC
  · subst hC; simp
  set τ := C.inf' hC f
  have h1 : (C.card : ℝ) * τ ≤ ∑ g ∈ C, f g := by
    have := Finset.card_nsmul_le_sum C f τ (fun t ht => Finset.inf'_le f ht)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ g ∈ R \ C, f g ≤ ((R \ C).card : ℝ) * τ := by
    have := Finset.sum_le_card_nsmul (R \ C) f τ (fun g hg => by
      rw [Finset.mem_sdiff] at hg
      exact (Finset.le_inf'_iff hC f).mpr (fun t ht => hdom g hg.1 hg.2 t ht))
    simpa [nsmul_eq_mul] using this
  have hsplit : ∑ g ∈ R, f g = ∑ g ∈ R \ C, f g + ∑ g ∈ C, f g :=
    (Finset.sum_sdiff hCR).symm
  have hcard : ((R \ C).card : ℝ) = R.card - C.card := by
    rw [Finset.card_sdiff_of_subset hCR, Nat.cast_sub (Finset.card_le_card hCR)]
  rw [hcard] at h2
  have hle : (C.card : ℝ) ≤ R.card := by exact_mod_cast Finset.card_le_card hCR
  rw [hsplit]
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h1),
    mul_nonneg (Nat.cast_nonneg C.card : (0:ℝ) ≤ C.card) (sub_nonneg.mpr h2)]

/-- The core of the upper bound: a uniform one-sided discrepancy guarantee `H ≥ 1` for every
`[0,1]` instance with these row counts gives PROP-`2H`. -/
theorem achievable_of_disc {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hD : ∀ (m : ℕ), 0 < m → ∀ A : GroupMatrices n m, IsUnitEntries A →
      ∃ σ : Fin m → Fin k, ∀ i j, rowShare A i j - rowGain A σ i j ≤ H) :
    PROPAchievable n (2 * H) := by
  classical
  intro m μ hμ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hsmall : m ≤ k * H
  · -- every partition is PROP-H
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro i j
    set σ : Fin m → Fin k := fun _ => ⟨0, by omega⟩
    set B := bundle σ i
    set R : Finset (Fin m) := Finset.univ.filter (fun g => σ g ≠ i)
    have hBR : B = Finset.univ \ R := by
      ext g; simp [B, R, bundle]
    have hsum : value μ i j Finset.univ = value μ i j B + value μ i j R := by
      simp only [value]
      rw [hBR, Finset.sum_sdiff (Finset.subset_univ R)]
    have hRnn : 0 ≤ value μ i j R := Finset.sum_nonneg (fun g _ => hμ i j g)
    have hBnn : 0 ≤ value μ i j B := Finset.sum_nonneg (fun g _ => hμ i j g)
    by_cases hRc : R.card ≤ H
    · refine ⟨R, fun g hg => (Finset.mem_filter.mp hg).2, by omega, ?_⟩
      have : value μ i j Finset.univ / k ≤ value μ i j Finset.univ := by
        rw [div_le_iff₀ hk0]; nlinarith
      linarith
    · obtain ⟨C, hCR, hCc, hdom⟩ := exists_top (μ i j) H R (by omega)
      refine ⟨C, fun g hg => (Finset.mem_filter.mp (hCR hg)).2, by omega, ?_⟩
      have havg := avg_top (μ i j) R C hCR hdom
      rw [hCc] at havg
      have hRm : (R.card : ℝ) ≤ k * H := by
        have : R.card ≤ m := by simpa using Finset.card_le_univ R
        exact_mod_cast this.trans hsmall
      have hRpos : (0 : ℝ) < R.card := by
        have : 0 < R.card := by omega
        exact_mod_cast this
      -- value C ≥ value R / k
      have hC : value μ i j R / k ≤ value μ i j C := by
        rw [div_le_iff₀ hk0]
        have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
        -- R.card * vC ≥ H * vR and R.card ≤ k H
        have h3 : (H : ℝ) * value μ i j R ≤ R.card * value μ i j C := havg
        have hCnn : 0 ≤ value μ i j C := Finset.sum_nonneg (fun g _ => hμ i j g)
        nlinarith [mul_le_mul_of_nonneg_right hRm hCnn]
      have : value μ i j Finset.univ / k = value μ i j B / k + value μ i j R / k := by
        rw [hsum]; ring
      have hB : value μ i j B / k ≤ value μ i j B := by
        rw [div_le_iff₀ hk0]; nlinarith
      linarith
  · push Not at hsmall
    have hm : 0 < m := by
      have : 1 ≤ k * H := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    -- top kH set of every agent
    have htop : ∀ (i : Fin k) (j : Fin (n i)), ∃ T : Finset (Fin m), T.card = k * H ∧
        ∀ g, g ∉ T → ∀ t ∈ T, μ i j g ≤ μ i j t := by
      intro i j
      obtain ⟨C, -, hCc, hdom⟩ := exists_top (μ i j) (k * H) Finset.univ (by simpa using hsmall.le)
      exact ⟨C, hCc, fun g hg t ht => hdom g (Finset.mem_univ g) hg t ht⟩
    choose T hTc hTdom using htop
    have hTne : ∀ i j, (T i j).Nonempty := fun i j => by
      apply Finset.card_pos.mp; rw [hTc]; positivity
    set τ : (i : Fin k) → Fin (n i) → ℝ := fun i j => (T i j).inf' (hTne i j) (μ i j)
    have hτT : ∀ i j, ∀ t ∈ T i j, τ i j ≤ μ i j t := fun i j t ht => Finset.inf'_le _ ht
    have hτout : ∀ i j g, g ∉ T i j → μ i j g ≤ τ i j := fun i j g hg =>
      (Finset.le_inf'_iff (hTne i j) (μ i j)).mpr (fun t ht => hTdom i j g hg t ht)
    have hτnn : ∀ i j, 0 ≤ τ i j := fun i j => by
      obtain ⟨t, ht⟩ := hTne i j
      exact (Finset.le_inf'_iff (hTne i j) (μ i j)).mpr (fun t _ => hμ i j t)
    set Ah : GroupMatrices n m := fun i j g =>
      if g ∉ T i j ∧ 0 < τ i j then μ i j g / τ i j else 0
    have hAh : IsUnitEntries Ah := by
      intro i j g
      simp only [Ah]
      split_ifs with h
      · exact ⟨div_nonneg (hμ i j g) h.2.le, (div_le_one h.2).mpr (hτout i j g h.1)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨σ, hσ⟩ := hD m hm Ah hAh
    refine ⟨σ, ?_⟩
    intro i j
    set B := bundle σ i
    set f := μ i j
    set Tij := T i j
    set t := τ i j
    have hHr : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    -- (9): f(B \ T) ≥ f(G \ T)/k - H t
    have h9 : (∑ g ∈ Finset.univ \ Tij, f g) / k - H * t ≤ ∑ g ∈ B \ Tij, f g := by
      have hs := hσ i j
      simp only [rowShare, rowGain] at hs
      by_cases htp : 0 < t
      · have e1 : ∑ g, Ah i j g = (∑ g ∈ Finset.univ \ Tij, f g) / t := by
          rw [Finset.sum_div]
          rw [← Finset.sum_sdiff (Finset.subset_univ Tij)]
          have : ∑ g ∈ Tij, Ah i j g = 0 := Finset.sum_eq_zero (fun g hg => by
            simp [Ah, Tij] at hg ⊢; simp [hg])
          rw [this, add_zero]
          refine Finset.sum_congr rfl (fun g hg => ?_)
          have hg' : g ∉ T i j := (Finset.mem_sdiff.mp hg).2
          simp [Ah, hg', htp, f, t]
        have e2 : ∑ g ∈ B, Ah i j g = (∑ g ∈ B \ Tij, f g) / t := by
          rw [Finset.sum_div]
          rw [← Finset.sum_sdiff (Finset.inter_subset_left : B ∩ Tij ⊆ B)]
          have : ∑ g ∈ B ∩ Tij, Ah i j g = 0 := Finset.sum_eq_zero (fun g hg => by
            have : g ∈ T i j := (Finset.mem_inter.mp hg).2
            simp [Ah, this])
          rw [this, add_zero, Finset.sdiff_inter_self_left]
          refine Finset.sum_congr rfl (fun g hg => ?_)
          have hg' : g ∉ T i j := (Finset.mem_sdiff.mp hg).2
          simp [Ah, hg', htp, f, t]
        rw [e1, e2] at hs
        have key : (∑ g ∈ Finset.univ \ Tij, f g) / t / k - (∑ g ∈ B \ Tij, f g) / t ≤ H := hs
        have : ((∑ g ∈ Finset.univ \ Tij, f g) / k - ∑ g ∈ B \ Tij, f g) / t ≤ H := by
          have : ((∑ g ∈ Finset.univ \ Tij, f g) / k - ∑ g ∈ B \ Tij, f g) / t =
              (∑ g ∈ Finset.univ \ Tij, f g) / t / k - (∑ g ∈ B \ Tij, f g) / t := by
            field_simp
          rw [this]; exact key
        rw [div_le_iff₀ htp] at this
        linarith
      · have ht0 : t = 0 := le_antisymm (not_lt.mp htp) (hτnn i j)
        have hz : ∀ g ∈ Finset.univ \ Tij, f g = 0 := fun g hg =>
          le_antisymm (ht0 ▸ hτout i j g (Finset.mem_sdiff.mp hg).2) (hμ i j g)
        have hz' : ∀ g ∈ B \ Tij, f g = 0 := fun g hg =>
          le_antisymm (ht0 ▸ hτout i j g (Finset.mem_sdiff.mp hg).2) (hμ i j g)
        rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero hz', ht0]; simp
    -- (10): C ⊆ T \ B, |C| ≤ 2H, f(B ∩ T) + f(C) ≥ f(T)/k + H t
    have hfT : (k : ℝ) * H * t ≤ ∑ g ∈ Tij, f g := by
      have := Finset.card_nsmul_le_sum Tij f t (fun g hg => hτT i j g hg)
      simp only [nsmul_eq_mul, Tij, hTc, Nat.cast_mul] at this
      exact this
    have hsplitT : ∑ g ∈ Tij, f g = ∑ g ∈ B ∩ Tij, f g + ∑ g ∈ Tij \ B, f g := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_right : B ∩ Tij ⊆ Tij)]
      rw [show Tij \ (B ∩ Tij) = Tij \ B by ext; simp]; ring
    have hBTnn : 0 ≤ ∑ g ∈ B ∩ Tij, f g := Finset.sum_nonneg (fun g _ => hμ i j g)
    have hTBnn : 0 ≤ ∑ g ∈ Tij \ B, f g := Finset.sum_nonneg (fun g _ => hμ i j g)
    have h10 : ∃ C ⊆ Tij \ B, C.card ≤ 2 * H ∧
        (∑ g ∈ Tij, f g) / k + H * t ≤ ∑ g ∈ B ∩ Tij, f g + ∑ g ∈ C, f g := by
      by_cases hq : (Tij \ B).card ≤ 2 * H
      · refine ⟨Tij \ B, le_rfl, hq, ?_⟩
        rw [← hsplitT]
        have hTnn : 0 ≤ ∑ g ∈ Tij, f g := by linarith
        have : (∑ g ∈ Tij, f g) / k ≤ (∑ g ∈ Tij, f g) / 2 :=
          div_le_div_of_nonneg_left hTnn (by norm_num) hk2
        have ht0 := hτnn i j
        nlinarith [mul_le_mul_of_nonneg_right hk2 (mul_nonneg hHr ht0)]
      · push Not at hq
        obtain ⟨C1, hC1s, hC1c, hC1d⟩ := exists_top f H (Tij \ B) (by omega)
        have hc2 : H ≤ ((Tij \ B) \ C1).card := by
          rw [Finset.card_sdiff_of_subset hC1s]; omega
        obtain ⟨C2, hC2s, hC2c, -⟩ := exists_top f H ((Tij \ B) \ C1) hc2
        have hdisj : Disjoint C1 C2 := by
          rw [Finset.disjoint_left]; intro a ha hb
          exact (Finset.mem_sdiff.mp (hC2s hb)).2 ha
        refine ⟨C1 ∪ C2, Finset.union_subset hC1s (hC2s.trans Finset.sdiff_subset),
          (Finset.card_union_le _ _).trans (by omega), ?_⟩
        rw [Finset.sum_union hdisj]
        have havg := avg_top f (Tij \ B) C1 hC1s hC1d
        rw [hC1c] at havg
        have hqle : ((Tij \ B).card : ℝ) ≤ k * H := by
          have : (Tij \ B).card ≤ Tij.card := Finset.card_le_card Finset.sdiff_subset
          rw [hTc] at this; exact_mod_cast this
        have hqpos : (0 : ℝ) < (Tij \ B).card := by
          have : 0 < (Tij \ B).card := by omega
          exact_mod_cast this
        have hC1nn : 0 ≤ ∑ g ∈ C1, f g := Finset.sum_nonneg (fun g _ => hμ i j g)
        have hC1 : (∑ g ∈ Tij \ B, f g) / k ≤ ∑ g ∈ C1, f g := by
          rw [div_le_iff₀ hk0]
          have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
          nlinarith [mul_le_mul_of_nonneg_right hqle hC1nn]
        have hC2 : (H : ℝ) * t ≤ ∑ g ∈ C2, f g := by
          have := Finset.card_nsmul_le_sum C2 f t (fun g hg => hτT i j g
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hC2s hg)).1).1)
          simpa [nsmul_eq_mul, hC2c] using this
        have hBk : (∑ g ∈ B ∩ Tij, f g) / k ≤ ∑ g ∈ B ∩ Tij, f g := by
          rw [div_le_iff₀ hk0]; nlinarith
        have : (∑ g ∈ Tij, f g) / k = (∑ g ∈ B ∩ Tij, f g) / k + (∑ g ∈ Tij \ B, f g) / k := by
          rw [hsplitT]; ring
        linarith
    obtain ⟨C, hCs, hCc, hC⟩ := h10
    refine ⟨C, fun g hg => ?_, hCc, ?_⟩
    · have := (Finset.mem_sdiff.mp (hCs hg)).2
      intro he; exact this (by simp [B, bundle, he])
    · simp only [value]
      have e1 : ∑ g, f g = ∑ g ∈ Finset.univ \ Tij, f g + ∑ g ∈ Tij, f g :=
        (Finset.sum_sdiff (Finset.subset_univ Tij)).symm
      have e2 : ∑ g ∈ B, f g = ∑ g ∈ B \ Tij, f g + ∑ g ∈ B ∩ Tij, f g := by
        rw [← Finset.sum_sdiff (Finset.inter_subset_left : B ∩ Tij ⊆ B),
          Finset.sdiff_inter_self_left]
      rw [e1, e2, add_div]
      linarith

/-- The lower bound direction: a PROP-`c` guarantee gives one-sided discrepancy `≤ c`. -/
theorem disc_le_of_achievable {k : ℕ} (n : Fin k → ℕ) (c : ℕ) (hc : PROPAchievable n c) :
    discOne n ≤ (c : ℝ≥0∞) := by
  refine iSup₂_le fun m _ => iSup₂_le fun A hA => ?_
  obtain ⟨σ, hσ⟩ := hc m (fun i j g => A i j g) (fun i j g => (hA i j g).1)
  refine iInf_le_of_le σ (iSup₂_le fun i j => ?_)
  obtain ⟨C, -, hCc, hC⟩ := hσ i j
  have hvC : value (fun i j g => A i j g) i j C ≤ c := by
    simp only [value]
    calc ∑ g ∈ C, A i j g ≤ ∑ _g ∈ C, (1 : ℝ) := Finset.sum_le_sum (fun g _ => (hA i j g).2)
      _ = C.card := by simp
      _ ≤ c := by exact_mod_cast hCc
  have : rowShare A i j - rowGain A σ i j ≤ c := by
    simp only [rowShare, rowGain]; simp only [value] at hC hvC; linarith
  calc ENNReal.ofReal (rowShare A i j - rowGain A σ i j) ≤ ENNReal.ofReal c :=
        ENNReal.ofReal_le_ofReal this
    _ = (c : ℝ≥0∞) := ENNReal.ofReal_natCast c

theorem l14 (k : ℕ) (hk : 2 ≤ k) (n : Fin k → ℕ) (hpos : ∀ i, 0 < n i) :
    ENNReal.ofReal (((k : ℝ) - 1) / k) ≤ discOne n := by
  have hm : 0 < k - 1 := by omega
  let A : GroupMatrices n (k - 1) := fun _ _ _ => 1
  have hA : IsUnitEntries A := fun _ _ _ => ⟨zero_le_one, le_rfl⟩
  have key : ENNReal.ofReal (((k : ℝ) - 1) / k) ≤ instanceDisc A := by
    refine le_iInf fun σ => ?_
    have hns : ¬ Function.Surjective σ := by
      intro hs
      have := Fintype.card_le_of_surjective σ hs
      simp at this; omega
    simp only [Function.Surjective, not_forall] at hns
    obtain ⟨i, hi⟩ := hns
    simp only [not_exists] at hi
    have hb : bundle σ i = ∅ := by
      ext g; simp [bundle, hi g]
    refine le_trans ?_ (le_iSup₂ (f := fun (i : Fin k) (j : Fin (n i)) =>
      ENNReal.ofReal (rowShare A i j - rowGain A σ i j)) i ⟨0, hpos i⟩)
    apply ENNReal.ofReal_le_ofReal
    simp only [rowShare, rowGain, hb, Finset.sum_empty, sub_zero, A]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega)]; simp
  refine le_trans key ?_
  exact le_trans (le_iSup₂ (f := fun (A : GroupMatrices n (k-1)) (_ : IsUnitEntries A) => instanceDisc A) A hA)
    (le_iSup₂ (f := fun (m : ℕ) (_ : 0 < m) => ⨆ (A : GroupMatrices n m) (_ : IsUnitEntries A), instanceDisc A) (k-1) hm)

theorem main (k : ℕ) (hk : 2 ≤ k) (n : Fin k → ℕ) (hpos : ∀ i, 0 < n i) :
    discOne n ≤ ((PROP n : ℕ∞) : ℝ≥0∞) ∧ PROP n ≤ 2 * ceilE (discOne n) := by
  classical
  constructor
  · set S := {c : ℕ∞ | ∃ c' : ℕ, (c' : ℕ∞) = c ∧ 0 < c' ∧ PROPAchievable n c'}
    rcases S.eq_empty_or_nonempty with hS | hS
    · have : PROP n = ⊤ := by
        show sInf S = ⊤
        rw [hS, sInf_empty]
      rw [this]; simp
    · obtain ⟨c', hc', -, hach⟩ := csInf_mem hS
      have : PROP n = (c' : ℕ∞) := hc'.symm
      rw [this]
      simpa using disc_le_of_achievable n c' hach
  · by_cases hD : discOne n = ⊤
    · simp [ceilE, hD]
    · set H := ⌈(discOne n).toReal⌉₊
      have hpos' : 0 < (discOne n).toReal := by
        have h14 := l14 k hk n hpos
        have hkpos : (0 : ℝ) < ((k : ℝ) - 1) / k := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk
          apply div_pos <;> linarith
        have := (ENNReal.ofReal_le_iff_le_toReal hD).mp h14
        linarith
      have hH : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
      have hach : PROPAchievable n (2 * H) := by
        apply achievable_of_disc hk n H hH
        intro m hm A hA
        have hle : instanceDisc A ≤ discOne n :=
          le_trans (le_iSup₂ (f := fun (A : GroupMatrices n m) (_ : IsUnitEntries A) =>
            instanceDisc A) A hA)
            (le_iSup₂ (f := fun (m : ℕ) (_ : 0 < m) =>
              ⨆ (A : GroupMatrices n m) (_ : IsUnitEntries A), instanceDisc A) m hm)
        have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
        obtain ⟨σ, hσ⟩ := Finite.exists_min (fun σ : Fin m → Fin k => shortfall A σ)
        have hsσ : shortfall A σ ≤ discOne n := le_trans (le_iInf hσ) hle
        refine ⟨σ, fun i j => ?_⟩
        have h1 : ENNReal.ofReal (rowShare A i j - rowGain A σ i j) ≤ discOne n :=
          le_trans (le_iSup₂ (f := fun (i : Fin k) (j : Fin (n i)) =>
            ENNReal.ofReal (rowShare A i j - rowGain A σ i j)) i j) hsσ
        have h2 : rowShare A i j - rowGain A σ i j ≤ (discOne n).toReal := by
          by_contra hlt; push Not at hlt
          have := (ENNReal.ofReal_le_iff_le_toReal hD).mp h1
          linarith
        exact h2.trans (Nat.le_ceil _)
      have hmem : ((2 * H : ℕ) : ℕ∞) ∈
          {c : ℕ∞ | ∃ c' : ℕ, (c' : ℕ∞) = c ∧ 0 < c' ∧ PROPAchievable n c'} :=
        ⟨2 * H, rfl, by omega, hach⟩
      have : PROP n ≤ ((2 * H : ℕ) : ℕ∞) := sInf_le hmem
      simp only [ceilE, hD, if_false]
      simpa [Nat.cast_mul] using this

end L3aux
end ProportionalGroupDivision.Main

open ProportionalGroupDivision.Main in
theorem solution (k : ℕ) (hk : 2 ≤ k) (n : Fin k → ℕ) (_hmono : Antitone n)
    (hpos : ∀ i, 0 < n i) :
    discOne n ≤ ((PROP n : ℕ∞) : ℝ≥0∞) ∧ PROP n ≤ 2 * ceilE (discOne n) :=
  L3aux.main k hk n hpos
