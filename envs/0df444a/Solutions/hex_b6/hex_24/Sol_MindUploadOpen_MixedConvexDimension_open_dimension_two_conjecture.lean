-- Prove2me | solution 1 for MindUploadOpen.MixedConvexDimension.open_dimension_two_conjecture
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:52.339715+00:00
-- url     : https://prove2.me/submissions/e1dbc130-99ef-4083-b99c-5cce9f1f6dd2

import Definitions.hex_37.hex_f2.Def_MOP_MixedConvexDimension

noncomputable section
open MindUploadOpen.MixedConvexDimension

namespace MindUploadOpen.MixedConvexDimension.Aux

def C1P {n : ℕ} (C : Code n) (r : Finset (Fin n) → ℝ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, r a ≤ r b → r b ≤ r c → ∀ i, i ∈ a → i ∈ c → i ∈ b

theorem space1_ext {x y : Space 1} (h : x 0 = y 0) : x = y := by
  funext j
  have : j = 0 := Subsingleton.elim j 0
  subst this; exact h

theorem c1p_of_convex1 {n : ℕ} {C : Code n} (h : ConvexIn n 1 C) : ∃ r, C1P C r := by
  obtain ⟨X, U, hU, hsub, hcode⟩ := h
  have hw : ∀ c ∈ C, ∃ x ∈ X, ∀ i, x ∈ U i ↔ i ∈ c := by
    intro c hc; rw [← hcode] at hc; exact hc
  choose! p hpX hpat using hw
  refine ⟨fun c => p c 0, ?_⟩
  intro a ha b hb c hc hab hbc i hia hic
  have hpa : p a ∈ U i := (hpat a ha i).2 hia
  have hpc : p c ∈ U i := (hpat c hc i).2 hic
  apply (hpat b hb i).1
  rcases eq_or_lt_of_le (le_trans hab hbc) with heq | hlt
  · have : p b = p a := space1_ext (by simp only at hab hbc; linarith)
    rw [this]; exact hpa
  · simp only at hab hbc hlt
    set t := (p b 0 - p a 0) / (p c 0 - p a 0) with ht
    have hden : 0 < p c 0 - p a 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
    have hmem := hU i hpa hpc (by linarith : (0:ℝ) ≤ 1 - t) ht0 (by ring)
    have : p b = (1 - t) • p a + t • p c := by
      apply space1_ext
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ht]; field_simp; ring
    rw [this]; exact hmem

/-- Local-obstruction lemma: adjacent codewords have their intersection in the code,
  provided the code is open convex in some dimension. -/
theorem adj_inter_mem {n d : ℕ} {C : Code n} (hO : OpenConvexIn n d C)
    (r : Finset (Fin n) → ℝ) (hr : C1P C r) :
    ∀ a ∈ C, ∀ b ∈ C, r a < r b → (∀ c ∈ C, ¬ (r a < r c ∧ r c < r b)) →
      (a ∩ b).Nonempty → a ∩ b ∈ C := by
  classical
  intro a ha b hb hab hbetw hne
  by_contra hσ
  obtain ⟨Y, W, hW, hsub, hcode⟩ := hO
  have hw : ∀ c ∈ C, ∃ x ∈ Y, ∀ i, x ∈ W i ↔ i ∈ c := by
    intro c hc; rw [← hcode] at hc; exact hc
  obtain ⟨qa, hqaY, hqa⟩ := hw a ha
  obtain ⟨qb, hqbY, hqb⟩ := hw b hb
  have hpat : ∀ y ∈ Y, (Finset.univ.filter (fun i => y ∈ W i)) ∈ C := by
    intro y hy; rw [← hcode]; exact ⟨y, hy, fun i => by simp⟩
  set σ := a ∩ b with hσdef
  set Uσ : Set (Space d) := ⋂ i ∈ (σ : Set (Fin n)), W i with hUσ
  have hconv : Convex ℝ Uσ := convex_iInter₂ (fun i _ => (hW i).2)
  have hpre := hconv.isPreconnected
  set VL : Set (Fin n) := {v | v ∉ σ ∧ ∃ c ∈ C, v ∈ c ∧ r c ≤ r a}
  set VR : Set (Fin n) := {v | v ∉ σ ∧ ∃ c ∈ C, v ∈ c ∧ r b ≤ r c}
  set OL : Set (Space d) := ⋃ v ∈ VL, W v
  set OR : Set (Space d) := ⋃ v ∈ VR, W v
  have hOL : IsOpen OL := isOpen_biUnion (fun v _ => (hW v).1)
  have hOR : IsOpen OR := isOpen_biUnion (fun v _ => (hW v).1)
  obtain ⟨i0, hi0⟩ := hne
  have memU : ∀ y, y ∈ Uσ ↔ ∀ i ∈ σ, y ∈ W i := by
    intro y; simp [hUσ]
  -- side classification
  have hside : ∀ c ∈ C, r c ≤ r a ∨ r b ≤ r c := by
    intro c hc
    by_cases h1 : r c ≤ r a
    · exact Or.inl h1
    · right; by_contra h2; exact hbetw c hc ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
  have hcover : Uσ ⊆ OL ∪ OR := by
    intro y hy
    have hyY : y ∈ Y := hsub i0 (((memU y).1 hy) i0 hi0)
    set c := Finset.univ.filter (fun i => y ∈ W i) with hcdef
    have hc : c ∈ C := hpat y hyY
    have hsc : σ ⊆ c := by
      intro i hi; simp [hcdef]; exact ((memU y).1 hy) i hi
    have hne' : c ≠ σ := by intro h; rw [h] at hc; exact hσ hc
    have : ¬ c ⊆ σ := fun h => hne' (Finset.Subset.antisymm h hsc)
    obtain ⟨v, hvc, hvσ⟩ := Finset.not_subset.1 this
    have hyv : y ∈ W v := by simpa [hcdef] using hvc
    rcases hside c hc with h | h
    · left; exact Set.mem_biUnion (x := v) ⟨hvσ, c, hc, hvc, h⟩ hyv
    · right; exact Set.mem_biUnion (x := v) ⟨hvσ, c, hc, hvc, h⟩ hyv
  have hqaU : qa ∈ Uσ := (memU qa).2 (fun i hi => (hqa i).2 (Finset.mem_inter.1 hi).1)
  have hqbU : qb ∈ Uσ := (memU qb).2 (fun i hi => (hqb i).2 (Finset.mem_inter.1 hi).2)
  have hL : (Uσ ∩ OL).Nonempty := by
    have : ¬ a ⊆ σ := by
      intro h; apply hσ
      have he : σ = a := Finset.Subset.antisymm Finset.inter_subset_left h
      rw [he]; exact ha
    obtain ⟨v, hva, hvσ⟩ := Finset.not_subset.1 this
    exact ⟨qa, hqaU, Set.mem_biUnion (x := v) ⟨hvσ, a, ha, hva, le_rfl⟩ ((hqa v).2 hva)⟩
  have hR : (Uσ ∩ OR).Nonempty := by
    have : ¬ b ⊆ σ := by
      intro h; apply hσ
      have he : σ = b := Finset.Subset.antisymm Finset.inter_subset_right h
      rw [he]; exact hb
    obtain ⟨v, hvb, hvσ⟩ := Finset.not_subset.1 this
    exact ⟨qb, hqbU, Set.mem_biUnion (x := v) ⟨hvσ, b, hb, hvb, le_rfl⟩ ((hqb v).2 hvb)⟩
  obtain ⟨y, hy, hyL, hyR⟩ := hpre OL OR hOL hOR hcover hL hR
  obtain ⟨v, ⟨hvσ, c1, hc1, hvc1, hc1a⟩, hyv⟩ := Set.mem_iUnion₂.1 hyL
  obtain ⟨w, ⟨hwσ, c2, hc2, hwc2, hc2b⟩, hyw⟩ := Set.mem_iUnion₂.1 hyR
  have hyY : y ∈ Y := hsub v hyv
  set c := Finset.univ.filter (fun i => y ∈ W i) with hcdef
  have hc : c ∈ C := hpat y hyY
  have hvc : v ∈ c := by simp [hcdef]; exact hyv
  have hwc : w ∈ c := by simp [hcdef]; exact hyw
  rcases hside c hc with h | h
  · have h1 := hr c hc a ha c2 hc2 h (by linarith) w hwc hwc2
    have h2 := hr c hc b hb c2 hc2 (by linarith) hc2b w hwc hwc2
    exact hwσ (Finset.mem_inter.2 ⟨h1, h2⟩)
  · have h1 := hr c1 hc1 a ha c hc hc1a (by linarith) v hvc1 hvc
    have h2 := hr c1 hc1 b hb c hc (by linarith) h v hvc1 hvc
    exact hvσ (Finset.mem_inter.2 ⟨h1, h2⟩)


theorem isOpen_ex_lt {ι : Type*} (S : Set ι) (f : ι → ℝ) :
    IsOpen {x : Space 1 | ∃ c ∈ S, f c < x 0} := by
  have : {x : Space 1 | ∃ c ∈ S, f c < x 0} = ⋃ c ∈ S, {x : Space 1 | f c < x 0} := by
    ext x; simp
  rw [this]
  exact isOpen_biUnion (fun c _ => isOpen_lt continuous_const (continuous_apply 0))

theorem isOpen_ex_gt {ι : Type*} (S : Set ι) (f : ι → ℝ) :
    IsOpen {x : Space 1 | ∃ c ∈ S, x 0 < f c} := by
  have : {x : Space 1 | ∃ c ∈ S, x 0 < f c} = ⋃ c ∈ S, {x : Space 1 | x 0 < f c} := by
    ext x; simp
  rw [this]
  exact isOpen_biUnion (fun c _ => isOpen_lt (continuous_apply 0) continuous_const)

theorem convex_ex_lt {ι : Type*} (S : Set ι) (f : ι → ℝ) :
    Convex ℝ {x : Space 1 | ∃ c ∈ S, f c < x 0} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨c, hc, h⟩ := hx
  obtain ⟨c', hc', h'⟩ := hy
  show ∃ c ∈ S, f c < (a • x + b • y) 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have key : a * x 0 + b * y 0 = x 0 + b * (y 0 - x 0) := by
    rw [show a = 1 - b by linarith]; ring
  have key2 : a * x 0 + b * y 0 = y 0 + a * (x 0 - y 0) := by
    rw [show b = 1 - a by linarith]; ring
  rcases le_total (x 0) (y 0) with hxy | hxy
  · exact ⟨c, hc, by linarith [mul_nonneg hb (sub_nonneg.2 hxy)]⟩
  · exact ⟨c', hc', by linarith [mul_nonneg ha (sub_nonneg.2 hxy)]⟩

theorem convex_ex_gt {ι : Type*} (S : Set ι) (f : ι → ℝ) :
    Convex ℝ {x : Space 1 | ∃ c ∈ S, x 0 < f c} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨c, hc, h⟩ := hx
  obtain ⟨c', hc', h'⟩ := hy
  show ∃ c ∈ S, (a • x + b • y) 0 < f c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have key : a * x 0 + b * y 0 = x 0 + b * (y 0 - x 0) := by
    rw [show a = 1 - b by linarith]; ring
  have key2 : a * x 0 + b * y 0 = y 0 + a * (x 0 - y 0) := by
    rw [show b = 1 - a by linarith]; ring
  rcases le_total (x 0) (y 0) with hxy | hxy
  · exact ⟨c', hc', by linarith [mul_nonneg ha (sub_nonneg.2 hxy)]⟩
  · exact ⟨c, hc, by linarith [mul_nonneg hb (sub_nonneg.2 hxy)]⟩

theorem exists_eta {n : ℕ} (C : Code n) (r : Finset (Fin n) → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ a ∈ C, ∀ b ∈ C, r a < r b → 2 * η ≤ r b - r a := by
  classical
  set Cf : Finset (Finset (Fin n)) := Finset.univ.filter (fun c => c ∈ C)
  set D : Finset ℝ := ((Cf ×ˢ Cf).filter (fun p => r p.1 < r p.2)).image (fun p => r p.2 - r p.1)
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD / 2, ?_, ?_⟩
    · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 (Finset.min'_mem D hD)
      have := (Finset.mem_filter.1 hp).2
      linarith
    · intro a ha b hb hab
      have hmem : r b - r a ∈ D := by
        apply Finset.mem_image.2
        refine ⟨(a, b), ?_, rfl⟩
        simp [Cf, ha, hb, hab]
      have := Finset.min'_le D _ hmem
      linarith
  · refine ⟨1, one_pos, ?_⟩
    intro a ha b hb hab
    exfalso; apply hD
    refine ⟨r b - r a, Finset.mem_image.2 ⟨(a, b), ?_, rfl⟩⟩
    simp [Cf, ha, hb, hab]


theorem open1_of {n : ℕ} {C : Code n} (r : Finset (Fin n) → ℝ) (hr : C1P C r)
    (hadj : ∀ a ∈ C, ∀ b ∈ C, r a < r b → (∀ c ∈ C, ¬ (r a < r c ∧ r c < r b)) →
      (a ∩ b).Nonempty → a ∩ b ∈ C) : OpenConvexIn n 1 C := by
  classical
  obtain ⟨η, hη, hgap⟩ := exists_eta C r
  set Cf : Finset (Finset (Fin n)) := Finset.univ.filter (fun c => c ∈ C) with hCf
  set M : ℝ := ∑ c ∈ Cf, |r c|
  set far : Space 1 := fun _ => -M - η
  set S : Fin n → Set (Finset (Fin n)) := fun i => {c | c ∈ C ∧ i ∈ c}
  set V : Fin n → Set (Space 1) := fun i =>
    {x : Space 1 | ∃ c ∈ S i, r c - η < x 0} ∩ {x : Space 1 | ∃ c ∈ S i, x 0 < r c + η}
  set X : Set (Space 1) := (⋃ i, V i) ∪ {x | (∅ : Finset (Fin n)) ∈ C ∧ x = far}
  have memV : ∀ i x, x ∈ V i ↔ (∃ c, (c ∈ C ∧ i ∈ c) ∧ r c - η < x 0) ∧
      (∃ c, (c ∈ C ∧ i ∈ c) ∧ x 0 < r c + η) := by
    intro i x; simp [V, S]
  -- near a codeword, the pattern is that codeword
  have hnear : ∀ c ∈ C, ∀ x : Space 1, |x 0 - r c| < η → ∀ i, x ∈ V i ↔ i ∈ c := by
    intro c hc x hx i
    rw [abs_sub_lt_iff] at hx
    rw [memV]
    constructor
    · rintro ⟨⟨c1, ⟨hc1, hi1⟩, h1⟩, ⟨c2, ⟨hc2, hi2⟩, h2⟩⟩
      by_contra hic
      by_cases hle1 : r c1 ≤ r c
      · by_cases hle2 : r c ≤ r c2
        · exact hic (hr c1 hc1 c hc c2 hc2 hle1 hle2 i hi1 hi2)
        · have := hgap c2 hc2 c hc (lt_of_not_ge hle2)
          linarith
      · have := hgap c hc c1 hc1 (lt_of_not_ge hle1)
        linarith
    · intro hi
      exact ⟨⟨c, ⟨hc, hi⟩, by linarith⟩, ⟨c, ⟨hc, hi⟩, by linarith⟩⟩
  have hfar : ∀ i, far ∉ V i := by
    intro i hf
    obtain ⟨⟨c, ⟨hc, _⟩, h⟩, _⟩ := (memV i far).1 hf
    have h1 : |r c| ≤ M :=
      Finset.single_le_sum (f := fun c => |r c|) (fun _ _ => abs_nonneg _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    have h2 := neg_abs_le (r c)
    have : far 0 = -M - η := rfl
    linarith
  refine ⟨X, V, fun i => ⟨?_, ?_⟩, ⟨fun i => ?_, ?_⟩⟩
  · exact (isOpen_ex_lt (S i) (fun c => r c - η)).inter (isOpen_ex_gt (S i) (fun c => r c + η))
  · exact (convex_ex_lt (S i) (fun c => r c - η)).inter (convex_ex_gt (S i) (fun c => r c + η))
  · intro x hx; exact Or.inl (Set.mem_iUnion.2 ⟨i, hx⟩)
  · ext s
    constructor
    · rintro ⟨x, hxX, hpat⟩
      rcases hxX with hxV | ⟨hC0, hxf⟩
      · obtain ⟨i0, hi0⟩ := Set.mem_iUnion.1 hxV
        by_cases h1 : ∃ c ∈ C, |x 0 - r c| < η
        · obtain ⟨c, hc, hxc⟩ := h1
          have : s = c := by
            ext i; exact (hpat i).symm.trans (hnear c hc x hxc i)
          rw [this]; exact hc
        · push Not at h1
          -- codewords to the left / right of x
          have hleft : ∀ c ∈ C, r c - η < x 0 → r c < x 0 := by
            intro c hc h
            have := h1 c hc
            by_contra hh; push Not at hh
            rw [abs_of_nonpos (by linarith)] at this
            linarith
          have hright : ∀ c ∈ C, x 0 < r c + η → x 0 < r c := by
            intro c hc h
            have := h1 c hc
            by_contra hh; push Not at hh
            rw [abs_of_nonneg (by linarith)] at this
            linarith
          obtain ⟨⟨c1, ⟨hc1, hi1⟩, h1'⟩, ⟨c2, ⟨hc2, hi2⟩, h2'⟩⟩ := (memV i0 x).1 hi0
          set A := Cf.filter (fun c => r c < x 0)
          set B := Cf.filter (fun c => x 0 < r c)
          have hAne : A.Nonempty :=
            ⟨c1, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc1⟩,
              hleft c1 hc1 h1'⟩⟩
          have hBne : B.Nonempty :=
            ⟨c2, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc2⟩,
              hright c2 hc2 h2'⟩⟩
          obtain ⟨a, haA, hamax⟩ := Finset.exists_max_image A r hAne
          obtain ⟨b, hbB, hbmin⟩ := Finset.exists_min_image B r hBne
          have ha : a ∈ C := (Finset.mem_filter.1 (Finset.mem_filter.1 haA).1).2
          have hb : b ∈ C := (Finset.mem_filter.1 (Finset.mem_filter.1 hbB).1).2
          have hax : r a < x 0 := (Finset.mem_filter.1 haA).2
          have hbx : x 0 < r b := (Finset.mem_filter.1 hbB).2
          have memA : ∀ c ∈ C, r c < x 0 → r c ≤ r a := fun c hc h =>
            hamax c (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, h⟩)
          have memB : ∀ c ∈ C, x 0 < r c → r b ≤ r c := fun c hc h =>
            hbmin c (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, h⟩)
          have hpatab : ∀ i, x ∈ V i ↔ i ∈ a ∩ b := by
            intro i
            rw [memV, Finset.mem_inter]
            constructor
            · rintro ⟨⟨d1, ⟨hd1, hid1⟩, e1⟩, ⟨d2, ⟨hd2, hid2⟩, e2⟩⟩
              have l1 := memA d1 hd1 (hleft d1 hd1 e1)
              have l2 := memB d2 hd2 (hright d2 hd2 e2)
              exact ⟨hr d1 hd1 a ha d2 hd2 l1 (by linarith) i hid1 hid2,
                hr d1 hd1 b hb d2 hd2 (by linarith) l2 i hid1 hid2⟩
            · rintro ⟨hia, hib⟩
              exact ⟨⟨a, ⟨ha, hia⟩, by linarith⟩, ⟨b, ⟨hb, hib⟩, by linarith⟩⟩
          have hs : s = a ∩ b := by
            ext i; exact (hpat i).symm.trans (hpatab i)
          rw [hs]
          apply hadj a ha b hb (by linarith)
          · intro c hc ⟨hac, hcb⟩
            rcases lt_trichotomy (r c) (x 0) with h | h | h
            · have := memA c hc h; linarith
            · have := h1 c hc; rw [h, sub_self, abs_zero] at this; linarith
            · have := memB c hc h; linarith
          · exact ⟨i0, (hpatab i0).1 hi0⟩
      · subst hxf
        have : s = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro i hi; exact hfar i ((hpat i).2 hi)
        rw [this]; exact hC0
    · intro hs
      by_cases hs0 : s = ∅
      · refine ⟨far, Or.inr ⟨hs0 ▸ hs, rfl⟩, fun i => ?_⟩
        rw [hs0]; simp only [Finset.notMem_empty, iff_false]; exact hfar i
      · set y : Space 1 := fun _ => r s
        have hy : |y 0 - r s| < η := by simp [y, hη]
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hs0
        refine ⟨y, Or.inl (Set.mem_iUnion.2 ⟨i, (hnear s hs y hy i).2 hi⟩), fun j => hnear s hs y hy j⟩

end MindUploadOpen.MixedConvexDimension.Aux

theorem solution
    (n : ℕ) (C : Code n) (h : MinimalOpenConvexDimension n C 2) :
    MinimalConvexDimension n C 2 := by
  unfold MinimalOpenConvexDimension MinimalDimension at h
  unfold MinimalConvexDimension MinimalDimension
  obtain ⟨h2, hlt⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨X, U, hU, hR⟩ := h2
    exact ⟨X, U, fun i => (hU i).2, hR⟩
  · intro e he hc
    rcases e with _ | _ | e
    · apply hlt 0 (by norm_num)
      obtain ⟨X, U, hU, hR⟩ := hc
      refine ⟨X, U, fun i => ⟨?_, hU i⟩, hR⟩
      by_cases hne : (U i).Nonempty
      · obtain ⟨x, hx⟩ := hne
        have : U i = Set.univ :=
          Set.eq_univ_of_forall (fun y => by rwa [Subsingleton.elim y x])
        rw [this]; exact isOpen_univ
      · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact isOpen_empty
    · apply hlt 1 (by norm_num)
      obtain ⟨r, hr⟩ := Aux.c1p_of_convex1 hc
      exact Aux.open1_of r hr (Aux.adj_inter_mem h2 r hr)
    · exfalso; omega
