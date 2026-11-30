-- Prove2me | solution 1 for PhyloCSP.lemma_9_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:41.831127+00:00
-- url     : https://prove2.me/submissions/3b00353b-7e9c-44d9-895e-50d57414f7f8

import Mathlib
import Theorems.hex_c3.hex_4c.Thm_PhyloCSP_theorem_7_4
import Theorems.hex_13.hex_91.Thm_PhyloCSP_theorem_8_1
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_22.hex_37.Def_PhyloCSP_RankRelations

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.L93Aux


open PhyloCSP

def rr (A B : Finset ℚ) : WithTop ℚ := (symmDiff A B).min

lemma rr_comm (A B : Finset ℚ) : rr A B = rr B A := by
  unfold rr; rw [symmDiff_comm]

lemma rr_eq_top_iff (A B : Finset ℚ) : rr A B = ⊤ ↔ A = B := by
  unfold rr
  rw [Finset.min_eq_top, ← Finset.bot_eq_empty, symmDiff_eq_bot]

lemma agree_below {A B : Finset ℚ} {q : ℚ} (hq : (q : WithTop ℚ) < rr A B) :
    (q ∈ A ↔ q ∈ B) := by
  by_contra h
  have hm : q ∈ symmDiff A B := by
    rw [Finset.mem_symmDiff]; tauto
  have := Finset.min_le hm
  exact absurd (lt_of_lt_of_le hq this) (lt_irrefl _)

lemma rr_le_of_mem {A B : Finset ℚ} {q : ℚ} (h : ¬ (q ∈ A ↔ q ∈ B)) :
    rr A B ≤ (q : WithTop ℚ) := by
  have hm : q ∈ symmDiff A B := by
    rw [Finset.mem_symmDiff]; tauto
  exact Finset.min_le hm

lemma rr_ultra (A B E : Finset ℚ) : min (rr A B) (rr B E) ≤ rr A E := by
  unfold rr
  apply Finset.le_min
  intro q hq
  by_contra h
  push Not at h
  have h1 : (q : WithTop ℚ) < rr A B := lt_of_lt_of_le h (min_le_left _ _)
  have h2 : (q : WithTop ℚ) < rr B E := lt_of_lt_of_le h (min_le_right _ _)
  have e1 := agree_below h1
  have e2 := agree_below h2
  rw [Finset.mem_symmDiff] at hq
  tauto

lemma rr_strict {A B E : Finset ℚ} (hAB : A ≠ B) (hBE : B ≠ E) (hAE : A ≠ E) :
    ¬ (rr A B = rr B E ∧ rr B E = rr A E) := by
  rintro ⟨h1, h2⟩
  have hne : rr A B ≠ ⊤ := fun h => hAB ((rr_eq_top_iff A B).1 h)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hne
  have m1 : q ∈ symmDiff A B := Finset.mem_of_min hq.symm
  have m2 : q ∈ symmDiff B E := Finset.mem_of_min (hq.trans h1).symm
  have m3 : q ∈ symmDiff A E := Finset.mem_of_min (hq.trans (h1.trans h2)).symm
  rw [Finset.mem_symmDiff] at m1 m2 m3
  tauto

lemma rr_lt_eq {A B E : Finset ℚ} (h : rr A B < rr B E) : rr A E = rr A B := by
  have u1 := rr_ultra A B E
  have u2 := rr_ultra A E B
  rw [rr_comm E B] at u2
  rw [min_eq_left h.le] at u1
  rcases lt_or_eq_of_le u1 with h3 | h3
  · exfalso
    have : rr A B < min (rr A E) (rr B E) := lt_min h3 h
    exact absurd (lt_of_lt_of_le this u2) (lt_irrefl _)
  · exact h3.symm

lemma rr_ne_min {x y u : Finset ℚ} (h : rr x y ≠ rr y u) : rr x u = min (rr x y) (rr y u) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [min_eq_left h1.le]; exact rr_lt_eq h1
  · rw [min_eq_right h1.le]
    have : rr u y < rr y x := by rw [rr_comm u y, rr_comm y x]; exact h1
    rw [rr_comm x u, rr_lt_eq this, rr_comm u y]

lemma rr_self (A : Finset ℚ) : rr A A = ⊤ := (rr_eq_top_iff A A).2 rfl

lemma filter_helper (A B E : Finset ℚ) (h4 : rr A B < rr B E) :
    (B.filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < rr B E)).filter
      (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < rr A B) =
      A.filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < rr A B) := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hB, _⟩, hq⟩
    exact ⟨(agree_below hq).2 hB, hq⟩
  · rintro ⟨hA, hq⟩
    exact ⟨⟨(agree_below hq).1 hA, lt_trans hq h4⟩, hq⟩

lemma fraisse_iff (A B E : Finset ℚ) :
    fraisseRel A B E = true ↔ A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ rr A B < rr B E := by
  simp only [fraisseRel, decide_eq_true_eq]
  simp only [VtxLt, leafJoin]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, _⟩ := h
    exact ⟨h1, h2, h3, h4.1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hAE : rr A E = rr A B := rr_lt_eq h4
    refine ⟨h1, h2, h3, ⟨h4, ?_⟩, ?_⟩
    · exact filter_helper A B E h4
    · have e : (symmDiff A E).min = (symmDiff A B).min := hAE
      simp only [e]

/-! ## Part 2: cones through thresholds -/

/-- the underlying finite set of a leaf -/
def zs (x : Z) : Finset ℚ := x

/-- `rr` on leaves. -/
def rz (a b : Z) : WithTop ℚ := rr (zs a) (zs b)

lemma fraisse_iffZ (A B E : Z) :
    fraisseRel A B E = true ↔ A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ rz A B < rz B E := fraisse_iff A B E
lemma rz_comm (A B : Z) : rz A B = rz B A := rr_comm A B
lemma rz_self (A : Z) : rz A A = ⊤ := rr_self A
lemma rz_eq_top_iff (A B : Z) : rz A B = ⊤ ↔ A = B := rr_eq_top_iff A B
lemma rz_lt_eq {A B E : Z} (h : rz A B < rz B E) : rz A E = rz A B := rr_lt_eq h

/-- the leaf obtained from `x` by flipping the coordinate `s`; it branches off at depth `s`. -/
def fl (x : Z) (s : ℚ) : Z := (symmDiff (zs x) {s} : Finset ℚ)

lemma rz_fl (x : Z) (s : ℚ) : rz x (fl x s) = s := by
  show rr (zs x) (symmDiff (zs x) {s}) = s
  unfold rr
  rw [symmDiff_symmDiff_cancel_left, Finset.min_singleton]
/-! ## Part 2: `(Z, fraisseRel)` is a binary tree structure -/

lemma extend_tuple {n : ℕ} (k k' : Fin n → Z) (hk : Function.Injective k)
    (hk' : Function.Injective k')
    (hC : ∀ a b c, fraisseRel (k' a) (k' b) (k' c) = fraisseRel (k a) (k b) (k c)) :
    ∃ g ∈ AutF, ∀ t, g (k t) = k' t := by
  classical
  let Y1 : Finset Z := Finset.univ.image k
  let Y2 : Finset Z := Finset.univ.image k'
  have mem1 : ∀ y : ↥Y1, ∃ t, k t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  have mem2 : ∀ y : ↥Y2, ∃ t, k' t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  let p1 : ↥Y1 → Fin n := fun y => Classical.choose (mem1 y)
  let p2 : ↥Y2 → Fin n := fun y => Classical.choose (mem2 y)
  have hp1 : ∀ y, k (p1 y) = y := fun y => Classical.choose_spec (mem1 y)
  have hp2 : ∀ y, k' (p2 y) = y := fun y => Classical.choose_spec (mem2 y)
  have hp1k : ∀ t (h : k t ∈ Y1), p1 ⟨k t, h⟩ = t := fun t h => hk (hp1 _)
  have hp2k : ∀ t (h : k' t ∈ Y2), p2 ⟨k' t, h⟩ = t := fun t h => hk' (hp2 _)
  let f : ↥Y1 ≃ ↥Y2 :=
    { toFun := fun y => ⟨k' (p1 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      invFun := fun y => ⟨k (p2 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      left_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp2k, hp1]
      right_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp1k, hp2] }
  have hf : ∀ a b c : ↥Y1, fraisseRel ↑(f a) ↑(f b) ↑(f c) = fraisseRel ↑a ↑b ↑c := by
    intro a b c
    show fraisseRel (k' (p1 a)) (k' (p1 b)) (k' (p1 c)) = fraisseRel ↑a ↑b ↑c
    rw [hC, hp1, hp1, hp1]
  obtain ⟨g, hg, hgy⟩ := theorem_7_4.1.2.2.2.2 Y1 Y2 f hf
  refine ⟨g, hg, fun t => ?_⟩
  have := hgy ⟨k t, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [this]; show k' (p1 _) = k' t; rw [hp1k]



lemma C_iff {a x b : Z} (hxb : x ≠ b) : fraisseRel a x b = true ↔ rz a x < rz x b := by
  rw [fraisse_iffZ]
  constructor
  · exact fun h => h.2.2.2
  · intro h
    refine ⟨?_, ?_, hxb, h⟩
    · rintro rfl; rw [rz_self] at h; exact absurd h (not_lt.mpr le_top)
    · rintro rfl; rw [rz_comm] at h; exact lt_irrefl _ h

lemma C_symm {a x y : Z} (h : fraisseRel a x y = true) : fraisseRel a y x = true := by
  rw [fraisse_iffZ] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2, h1, Ne.symm h3, ?_⟩
  have e := rz_lt_eq h4
  calc rz a y = rz a x := e
    _ < rz x y := h4
    _ = rz y x := rz_comm x y


lemma ne_of_rr_ne_top {x y : Z} (h : rz x y ≠ ⊤) : x ≠ y := by
  rintro rfl; exact h (rz_self _)

lemma exists_below (u v w : WithTop ℚ) (hu : u ≠ ⊤) (hv : v ≠ ⊤) (hw : w ≠ ⊤) :
    ∃ s : ℚ, (s : WithTop ℚ) < u ∧ (s : WithTop ℚ) < v ∧ (s : WithTop ℚ) < w := by
  obtain ⟨u', rfl⟩ := WithTop.ne_top_iff_exists.1 hu
  obtain ⟨v', rfl⟩ := WithTop.ne_top_iff_exists.1 hv
  obtain ⟨w', rfl⟩ := WithTop.ne_top_iff_exists.1 hw
  refine ⟨min u' (min v' w') - 1, ?_, ?_, ?_⟩ <;> norm_cast
  · have := min_le_left u' (min v' w'); linarith
  · have := min_le_left v' w'; have := min_le_right u' (min v' w'); linarith
  · have := min_le_right v' w'; have := min_le_right u' (min v' w'); linarith

/-- the event that no leaf outside the cone of `x ∨ b` separates `x` and `y`. -/
def S (x y b : Z) : Set (Z → Z → Bool) :=
  {o | ∀ a, fraisseRel a x b = true → (o a x = true ↔ o a y = true)}

lemma measurableSet_S (x y b : Z) : MeasurableSet (S x y b) := by
  have : S x y b = ⋂ a, {o : Z → Z → Bool | fraisseRel a x b = true → (o a x = true ↔ o a y = true)} := by
    ext o; simp [S]
  rw [this]
  refine MeasurableSet.iInter (fun a => ?_)
  by_cases hC : fraisseRel a x b = true
  · simp only [hC, true_implies]
    have hm : Measurable (fun o : Z → Z → Bool => (o a x, o a y)) :=
      ((measurable_pi_apply x).comp (measurable_pi_apply a)).prodMk
        ((measurable_pi_apply y).comp (measurable_pi_apply a))
    have : {o : Z → Z → Bool | (o a x = true ↔ o a y = true)} =
        (fun o : Z → Z → Bool => (o a x, o a y)) ⁻¹' {p : Bool × Bool | (p.1 = true ↔ p.2 = true)} := rfl
    rw [this]
    exact hm (Set.toFinite _).measurableSet
  · simp [hC]

lemma S_mono {x y b b' : Z} (hxb : x ≠ b) (hxb' : x ≠ b') (h : rz x b' ≤ rz x b) :
    S x y b ⊆ S x y b' := by
  intro o ho a ha
  rw [C_iff hxb'] at ha
  exact ho a ((C_iff hxb).2 (lt_of_lt_of_le ha h))

lemma simRel_iff {o : Z → Z → Bool} {x y : Z} (hxy : x ≠ y) : simRel o x y ↔ o ∈ S x y y := by
  unfold simRel S
  simp [hxy]

section Prob

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
  (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
include hmeas hinv

omit [IsProbabilityMeasure P] in
lemma eq_measure {x y b b' : Z} (hxy : x ≠ y) (hb : fraisseRel b x y = true)
    (hb' : fraisseRel b' x y = true) : (P.map lt) (S x y b) = (P.map lt) (S x y b') := by
  classical
  have hbx : b ≠ x := ((fraisse_iffZ _ _ _).1 hb).1
  have hby : b ≠ y := ((fraisse_iffZ _ _ _).1 hb).2.1
  have hbx' : b' ≠ x := ((fraisse_iffZ _ _ _).1 hb').1
  have hby' : b' ≠ y := ((fraisse_iffZ _ _ _).1 hb').2.1
  have hr : rz b x < rz x y := ((fraisse_iffZ _ _ _).1 hb).2.2.2
  have hr' : rz b' x < rz x y := ((fraisse_iffZ _ _ _).1 hb').2.2.2
  -- rz pattern of the triple (x, y, c)
  let code : Fin 3 → Fin 3 → ℕ := fun i j => if i = j then 2 else if (i = 2 ∨ j = 2) then 0 else 1
  let φ : WithTop ℚ → ℕ → WithTop ℚ := fun t n => if n = 0 then t else if n = 1 then rz x y else ⊤
  have hxyt : rz x y ≠ ⊤ := fun h => hxy ((rz_eq_top_iff _ _).1 h)
  have pat : ∀ c : Z, c ≠ x → c ≠ y → rz c x < rz x y → ∀ i j : Fin 3,
      rz (![x, y, c] i) (![x, y, c] j) = φ (rz c x) (code i j) := by
    intro c hcx hcy hcr i j
    have hcy' : rz c y = rz c x := rz_lt_eq hcr
    fin_cases i <;> fin_cases j <;> simp [code, φ, rz_self, rz_comm x c, rz_comm y c, hcy', rz_comm y x]
  have mono : ∀ t : WithTop ℚ, t < rz x y → StrictMono (fun n : Fin 3 => φ t n) := by
    intro t ht
    refine Fin.strictMono_iff_lt_succ.2 (fun i => ?_)
    fin_cases i
    · simpa [φ] using ht
    · simpa [φ] using hxyt.lt_top
  have mono' : ∀ t : WithTop ℚ, t < rz x y → ∀ m n : ℕ, m < 3 → n < 3 →
      (φ t m < φ t n ↔ m < n) := by
    intro t ht m n hm hn
    have := (mono t ht).lt_iff_lt (a := ⟨m, hm⟩) (b := ⟨n, hn⟩)
    simpa using this
  have code_lt : ∀ i j, code i j < 3 := by intro i j; simp only [code]; split_ifs <;> omega
  have inj : ∀ c : Z, c ≠ x → c ≠ y → Function.Injective ![x, y, c] := by
    intro c hcx hcy i j hij
    fin_cases i <;> fin_cases j <;> (try simp at hij) <;>
      first | rfl | exact absurd hij hxy | exact absurd hij.symm hxy | exact absurd hij hcx |
        exact absurd hij.symm hcx | exact absurd hij hcy | exact absurd hij.symm hcy
  obtain ⟨g, hg, hgt⟩ := extend_tuple ![x, y, b] ![x, y, b'] (inj b hbx hby) (inj b' hbx' hby')
    (by
      intro i j l
      apply Bool.eq_iff_iff.2
      rw [fraisse_iffZ, fraisse_iffZ, (inj b' hbx' hby').ne_iff, (inj b' hbx' hby').ne_iff,
        (inj b' hbx' hby').ne_iff, (inj b hbx hby).ne_iff, (inj b hbx hby).ne_iff,
        (inj b hbx hby).ne_iff, pat b' hbx' hby' hr', pat b' hbx' hby' hr', pat b hbx hby hr,
        pat b hbx hby hr, mono' _ hr' _ _ (code_lt _ _) (code_lt _ _),
        mono' _ hr _ _ (code_lt _ _) (code_lt _ _)])
  have gx : g x = x := hgt 0
  have gy : g y = y := hgt 1
  have gb : g b = b' := hgt 2
  let ψ : (Z → Z → Bool) → (Z → Z → Bool) := fun o a c => o (g a) (g c)
  have mψ : Measurable ψ := measurable_pi_lambda _ (fun a => measurable_pi_lambda _
    (fun c => (measurable_pi_apply (g c)).comp (measurable_pi_apply (g a))))
  have hmap : (P.map lt).map ψ = P.map lt := by
    rw [Measure.map_map mψ hmeas]; exact hinv g hg
  have hgC : ∀ a b c, fraisseRel (g a) (g b) (g c) = fraisseRel a b c := hg
  have hpre : ψ ⁻¹' (S x y b) = S x y b' := by
    ext o
    simp only [Set.mem_preimage, S, Set.mem_setOf_eq, ψ]
    constructor
    · intro h a' ha'
      have hC : fraisseRel (g.symm a') x b = true := by
        rw [← hgC, Equiv.apply_symm_apply, gx, gb]; exact ha'
      have := h _ hC
      rwa [Equiv.apply_symm_apply, gx, gy] at this
    · intro h a ha
      rw [gx, gy]
      apply h
      rw [← gx, ← gb, hgC]; exact ha
  calc (P.map lt) (S x y b) = ((P.map lt).map ψ) (S x y b) := by rw [hmap]
    _ = (P.map lt) (ψ ⁻¹' S x y b) := Measure.map_apply mψ (measurableSet_S _ _ _)
    _ = _ := by rw [hpre]

lemma null_diff {x y b : Z} (hxy : x ≠ y) (hb : fraisseRel b x y = true) :
    (P.map lt) (S x y b \ S x y y) = 0 := by
  have hxb : x ≠ b := Ne.symm ((fraisse_iffZ _ _ _).1 hb).1
  have hsub : S x y b \ S x y y ⊆
      ⋃ s : {s : ℚ // (s : WithTop ℚ) < rz x y}, (S x y b \ S x y (fl x s)) := by
    rintro o ⟨hob, hoy⟩
    simp only [S, Set.mem_setOf_eq, not_forall] at hoy
    obtain ⟨a, ha, hna⟩ := hoy
    have hlt : rz a x < rz x y := ((fraisse_iffZ _ _ _).1 ha).2.2.2
    have hax : a ≠ x := ((fraisse_iffZ _ _ _).1 ha).1
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 (fun h => hax ((rz_eq_top_iff a x).1 h))
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (fun h => hxy ((rz_eq_top_iff x y).1 h))
    have hdr : d < r := by rw [← hd, ← hr] at hlt; exact_mod_cast hlt
    obtain ⟨s, hds, hsr⟩ := exists_rat_btwn hdr
    refine Set.mem_iUnion.2 ⟨⟨s, by rw [← hr]; exact_mod_cast hsr⟩, hob, ?_⟩
    intro hos; apply hna; apply hos a
    have hxs : x ≠ fl x s := fun h => by
      have := rz_fl x s; rw [← h, rz_self] at this; exact WithTop.top_ne_coe this
    rw [C_iff hxs, rz_fl, ← hd]; exact_mod_cast hds
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨s, hs⟩ => ?_)
  have hxb' : x ≠ fl x s := fun h => by
    have := rz_fl x s; rw [← h, rz_self] at this; exact WithTop.top_ne_coe this
  have hb'C : fraisseRel (fl x s) x y = true := by
    rw [C_iff hxy, rz_comm, rz_fl]; exact hs
  rcases le_or_gt (rz x (fl x s)) (rz x b) with h | h
  · rw [Set.diff_eq_empty.2 (S_mono hxb hxb' h)]; exact measure_empty
  · have hsub2 := S_mono (y := y) hxb' hxb h.le
    rw [measure_diff hsub2 (measurableSet_S _ _ _).nullMeasurableSet (measure_ne_top _ _),
      eq_measure P lt hmeas hinv hxy hb hb'C, tsub_self]

lemma good : ∀ᵐ ω ∂P, ∀ x y b : Z, x ≠ y → fraisseRel b x y = true →
    lt ω ∈ S x y b → lt ω ∈ S x y y := by
  rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro y; rw [ae_all_iff]; intro b
  by_cases h : x ≠ y ∧ fraisseRel b x y = true
  · have hnull := null_diff P lt hmeas hinv h.1 h.2
    rw [Measure.map_apply hmeas ((measurableSet_S _ _ _).diff (measurableSet_S _ _ _))] at hnull
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hnull
    simp only [Set.mem_setOf_eq, _root_.not_imp] at hω
    exact ⟨hω.2.2.1, hω.2.2.2⟩
  · exact Filter.Eventually.of_forall (fun ω h1 h2 _ => absurd ⟨h1, h2⟩ h)

end Prob

end PhyloCSP.L93Aux

namespace PhyloCSP.L93Aux
open PhyloCSP

/-! ## Part B: patterns, balls, the comparison sets `W` -/

lemma extend_tuple' {ι : Type} [Fintype ι] [DecidableEq ι] (k k' : ι → Z) (hk : Function.Injective k)
    (hk' : Function.Injective k')
    (hC : ∀ a b c, fraisseRel (k' a) (k' b) (k' c) = fraisseRel (k a) (k b) (k c)) :
    ∃ g ∈ AutF, ∀ t, g (k t) = k' t := by
  classical
  let Y1 : Finset Z := Finset.univ.image k
  let Y2 : Finset Z := Finset.univ.image k'
  have mem1 : ∀ y : ↥Y1, ∃ t, k t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  have mem2 : ∀ y : ↥Y2, ∃ t, k' t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  let p1 : ↥Y1 → ι := fun y => Classical.choose (mem1 y)
  let p2 : ↥Y2 → ι := fun y => Classical.choose (mem2 y)
  have hp1 : ∀ y, k (p1 y) = y := fun y => Classical.choose_spec (mem1 y)
  have hp2 : ∀ y, k' (p2 y) = y := fun y => Classical.choose_spec (mem2 y)
  have hp1k : ∀ t (h : k t ∈ Y1), p1 ⟨k t, h⟩ = t := fun t h => hk (hp1 _)
  have hp2k : ∀ t (h : k' t ∈ Y2), p2 ⟨k' t, h⟩ = t := fun t h => hk' (hp2 _)
  let f : ↥Y1 ≃ ↥Y2 :=
    { toFun := fun y => ⟨k' (p1 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      invFun := fun y => ⟨k (p2 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      left_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp2k, hp1]
      right_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp1k, hp2] }
  have hf : ∀ a b c : ↥Y1, fraisseRel ↑(f a) ↑(f b) ↑(f c) = fraisseRel ↑a ↑b ↑c := by
    intro a b c
    show fraisseRel (k' (p1 a)) (k' (p1 b)) (k' (p1 c)) = fraisseRel ↑a ↑b ↑c
    rw [hC, hp1, hp1, hp1]
  obtain ⟨g, hg, hgy⟩ := theorem_7_4.1.2.2.2.2 Y1 Y2 f hf
  refine ⟨g, hg, fun t => ?_⟩
  have := hgy ⟨k t, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [this]; show k' (p1 _) = k' t; rw [hp1k]

lemma pat_extend {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → Z) (hu : Function.Injective u)
    (hv : Function.Injective v)
    (hP : ∀ a b c, rz (u a) (u b) < rz (u b) (u c) ↔ rz (v a) (v b) < rz (v b) (v c)) :
    ∃ g ∈ AutF, ∀ t, g (u t) = v t :=
  extend_tuple' u v hu hv (fun a b c => by
    apply Bool.eq_iff_iff.2
    rw [fraisse_iffZ, fraisse_iffZ, hv.ne_iff, hv.ne_iff, hv.ne_iff, hu.ne_iff, hu.ne_iff,
      hu.ne_iff, hP])

lemma exists_rat_above {ι : Type} [Fintype ι] (f : ι → WithTop ℚ) (s : ℚ) :
    ∃ q : ℚ, s < q ∧ ∀ i, f i ≠ ⊤ → f i < q := by
  have h0 : 0 ≤ ∑ i, |(f i).untopD 0| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨|s| + 1 + ∑ i, |(f i).untopD 0|, ?_, fun i hi => ?_⟩
  · have := le_abs_self s; linarith
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hi
    have h1 : (f i).untopD 0 = r := by rw [← hr]; rfl
    have h2 : |(f i).untopD 0| ≤ ∑ j, |(f j).untopD 0| :=
      Finset.single_le_sum (f := fun j => |(f j).untopD 0|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    rw [h1] at h2
    have h3 : r ≤ |r| := le_abs_self r
    rw [← hr]
    have := abs_nonneg s
    exact_mod_cast (by linarith : r < |s| + 1 + ∑ i, |(f i).untopD 0|)

lemma exists_rat_below {ι : Type} [Fintype ι] (f : ι → WithTop ℚ) :
    ∃ q : ℚ, ∀ i, (q : WithTop ℚ) < f i := by
  have h0 : 0 ≤ ∑ i, |(f i).untopD 0| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨-1 - ∑ i, |(f i).untopD 0|, fun i => ?_⟩
  by_cases hi : f i = ⊤
  · rw [hi]; exact WithTop.coe_lt_top _
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hi
    have h1 : (f i).untopD 0 = r := by rw [← hr]; rfl
    have h2 : |(f i).untopD 0| ≤ ∑ j, |(f j).untopD 0| :=
      Finset.single_le_sum (f := fun j => |(f j).untopD 0|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    rw [h1] at h2
    have h3 : -|r| ≤ r := neg_abs_le r
    rw [← hr]
    exact_mod_cast (by linarith : -1 - ∑ i, |(f i).untopD 0| < r)

lemma rz_ultra (a b c : Z) : min (rz a b) (rz b c) ≤ rz a c := rr_ultra _ _ _

/-- the ball `{z | s < rz z p₀}` (a clade). -/
def A0 (p₀ : Z) (s : ℚ) : Set Z := {z | (s : WithTop ℚ) < rz z p₀}

section Ball
variable {p₀ : Z} {s : ℚ}

lemma B1 {x y : Z} (hx : x ∈ A0 p₀ s) (hy : y ∈ A0 p₀ s) : (s : WithTop ℚ) < rz x y :=
  lt_of_lt_of_le (lt_min hx (by rw [rz_comm]; exact hy)) (rz_ultra x p₀ y)

lemma B2 {a x : Z} (ha : a ∉ A0 p₀ s) (hx : x ∈ A0 p₀ s) : rz a x = rz a p₀ := by
  have ha' : rz a p₀ ≤ s := not_lt.1 ha
  apply rz_lt_eq
  calc rz a p₀ ≤ s := ha'
    _ < rz x p₀ := hx
    _ = rz p₀ x := rz_comm _ _

lemma B3 {a x y : Z} (ha : a ∉ A0 p₀ s) (hx : x ∈ A0 p₀ s) (hy : y ∈ A0 p₀ s) (hxy : x ≠ y) :
    fraisseRel a x y = true := by
  rw [C_iff hxy, B2 ha hx]
  exact lt_of_le_of_lt (not_lt.1 ha) (B1 hx hy)

lemma b_notin : fl p₀ s ∉ A0 p₀ s := by
  intro h
  have : rz (fl p₀ s) p₀ = s := by rw [rz_comm, rz_fl]
  have h' : (s : WithTop ℚ) < rz (fl p₀ s) p₀ := h
  rw [this] at h'; exact lt_irrefl _ h'

lemma B4 {a x : Z} (hx : x ∈ A0 p₀ s) (ha : fraisseRel a x (fl p₀ s) = true) : a ∉ A0 p₀ s := by
  have hxb : x ≠ fl p₀ s := fun h => b_notin (h ▸ hx)
  rw [C_iff hxb] at ha
  have e : rz x (fl p₀ s) = s := by
    rw [rz_comm, B2 b_notin hx, rz_comm, rz_fl]
  rw [e] at ha
  intro haA
  exact lt_asymm ha (B1 haA hx)

end Ball

open Classical in
noncomputable def Wv (A : Set Z) (o : Z → Z → Bool) (x : Z) : Z → Bool :=
  fun a => if a ∈ A then false else o a x

lemma measurable_Wv (A : Set Z) (x : Z) : Measurable (fun o : Z → Z → Bool => Wv A o x) := by
  classical
  refine measurable_pi_lambda _ (fun a => ?_)
  by_cases ha : a ∈ A
  · have : (fun o : Z → Z → Bool => Wv A o x a) = fun _ => false := by
      funext o; simp [Wv, ha]
    rw [this]; exact measurable_const
  · have : (fun o : Z → Z → Bool => Wv A o x a) = fun o => o a x := by
      funext o; simp [Wv, ha]
    rw [this]; exact (measurable_pi_apply x).comp (measurable_pi_apply a)

section Det
variable {p₀ : Z} {s : ℚ} (o : Z → Z → Bool)

lemma sim_iff (ho : IsStrictTotalOrder Z (fun a b => o a b = true))
    (hG : ∀ x y b : Z, x ≠ y → fraisseRel b x y = true → o ∈ S x y b → o ∈ S x y y)
    {x y : Z} (hx : x ∈ A0 p₀ s) (hy : y ∈ A0 p₀ s) :
    simRel o x y ↔ Wv (A0 p₀ s) o x = Wv (A0 p₀ s) o y := by
  by_cases hxy : x = y
  · subst hxy; exact iff_of_true (Or.inl rfl) rfl
  constructor
  · intro h
    funext a
    unfold Wv
    split_ifs with ha
    · rfl
    · rcases h with h | h
      · exact absurd h hxy
      · exact Bool.eq_iff_iff.2 (h a (B3 ha hx hy hxy))
  · intro hW
    refine (simRel_iff hxy).2 (hG x y (fl p₀ s) hxy (B3 b_notin hx hy hxy) ?_)
    intro a ha
    have hna := B4 hx ha
    have := congrFun hW a
    simp only [Wv, hna, if_false] at this
    rw [this]

lemma prec_iff (ho : IsStrictTotalOrder Z (fun a b => o a b = true))
    (hG : ∀ x y b : Z, x ≠ y → fraisseRel b x y = true → o ∈ S x y b → o ∈ S x y y)
    {x y : Z} (hx : x ∈ A0 p₀ s) (hy : y ∈ A0 p₀ s) :
    precRel o x y ↔ ((∀ a, Wv (A0 p₀ s) o x a = true → Wv (A0 p₀ s) o y a = true) ∧
      Wv (A0 p₀ s) o x ≠ Wv (A0 p₀ s) o y) := by
  haveI := ho
  by_cases hxy : x = y
  · subst hxy
    constructor
    · rintro ⟨h, _⟩; exact absurd h (irrefl_of (fun a b => o a b = true) x)
    · rintro ⟨_, h⟩; exact absurd rfl h
  unfold precRel
  rw [sim_iff o ho hG hx hy]
  constructor
  · rintro ⟨hlt, hne⟩
    refine ⟨fun a ha => ?_, hne⟩
    unfold Wv at ha ⊢
    by_cases hA : a ∈ A0 p₀ s
    · simp [hA] at ha
    · simp only [hA, if_false] at ha ⊢; exact trans_of (fun a b => o a b = true) ha hlt
  · rintro ⟨hinc, hne⟩
    refine ⟨?_, hne⟩
    rcases trichotomous_of (fun a b => o a b = true) x y with h | h | h
    · exact h
    · exact absurd h hxy
    · exfalso; apply hne
      funext a
      apply Bool.eq_iff_iff.2
      refine ⟨hinc a, fun hya => ?_⟩
      unfold Wv at hya ⊢
      by_cases hA : a ∈ A0 p₀ s
      · simp [hA] at hya
      · simp only [hA, if_false] at hya ⊢; exact trans_of (fun a b => o a b = true) hya h

end Det


def act (g : Equiv.Perm Z) (o : Z → Z → Bool) : Z → Z → Bool := fun a b => o (g a) (g b)

lemma measurable_act (g : Equiv.Perm Z) : Measurable (act g) :=
  measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun b =>
    (measurable_pi_apply (g b)).comp (measurable_pi_apply (g a))))

lemma perm_extend {n : ℕ} (f f' : Fin n → ℕ) (hf : Function.Injective f)
    (hf' : Function.Injective f') :
    ∃ τ : Equiv.Perm ℕ, {i | τ i ≠ i}.Finite ∧ ∀ i, τ (f' i) = f i := by
  classical
  let S : Finset ℕ := Finset.univ.image f ∪ Finset.univ.image f'
  have mf : ∀ i, f i ∈ S := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have mf' : ∀ i, f' i ∈ S := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let p : ↥S → Prop := fun x => x.1 ∈ Set.range f'
  let q : ↥S → Prop := fun x => x.1 ∈ Set.range f
  let E' : Fin n ≃ {x : ↥S // p x} := Equiv.ofBijective (fun i => ⟨⟨f' i, mf' i⟩, i, rfl⟩)
    ⟨fun a b h => hf' (by simpa using congrArg (fun x => x.1.1) h),
     fun ⟨⟨x, hx⟩, hpx⟩ => by
      obtain ⟨i, hi⟩ := hpx
      exact ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩
  let E : Fin n ≃ {x : ↥S // q x} := Equiv.ofBijective (fun i => ⟨⟨f i, mf i⟩, i, rfl⟩)
    ⟨fun a b h => hf (by simpa using congrArg (fun x => x.1.1) h),
     fun ⟨⟨x, hx⟩, hqx⟩ => by
      obtain ⟨i, hi⟩ := hqx
      exact ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩
  let σS : Equiv.Perm ↥S := (E'.symm.trans E).extendSubtype
  refine ⟨σS.viaFintypeEmbedding (Function.Embedding.subtype _), ?_, fun i => ?_⟩
  · refine (S.finite_toSet).subset (fun x hx => ?_)
    by_contra hxS
    apply hx
    exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
      rintro ⟨y, rfl⟩; exact hxS y.2)
  · have h1 := Equiv.Perm.viaFintypeEmbedding_apply_image σS (Function.Embedding.subtype _)
      ⟨f' i, mf' i⟩
    simp only [Function.Embedding.coe_subtype] at h1
    rw [h1]
    have h2 : σS ⟨f' i, mf' i⟩ = (E'.symm.trans E) ⟨⟨f' i, mf' i⟩, i, rfl⟩ :=
      Equiv.extendSubtype_apply_of_mem _ _ _
    rw [h2]
    have h3 : E'.symm ⟨⟨f' i, mf' i⟩, i, rfl⟩ = i := E'.symm_apply_eq.2 rfl
    simp only [Equiv.trans_apply, h3]
    rfl

section Main
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
  (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
include hmeas hinv

lemma map_act {g : Equiv.Perm Z} (hg : g ∈ AutF) : (P.map lt).map (act g) = P.map lt := by
  rw [Measure.map_map (measurable_act g) hmeas]; exact hinv g hg

lemma fd {p₀ : Z} {s : ℚ} {m : ℕ} (u v : Fin m → Z) (hu : Function.Injective u)
    (hv : Function.Injective v) (huA : ∀ i, u i ∈ A0 p₀ s) (hvA : ∀ i, v i ∈ A0 p₀ s)
    (hP : ∀ a b c, rz (u a) (u b) < rz (u b) (u c) ↔ rz (v a) (v b) < rz (v b) (v c)) :
    P.map (fun ω (i : Fin m) => Wv (A0 p₀ s) (lt ω) (u i)) =
      P.map (fun ω (i : Fin m) => Wv (A0 p₀ s) (lt ω) (v i)) := by
  classical
  set A := A0 p₀ s with hAdef
  let Ψ : (Fin m → Z) → (Z → Z → Bool) → (Fin m × Z → Bool) := fun w o p => Wv A o (w p.1) p.2
  have mΨ : ∀ w, Measurable (Ψ w) := fun w => measurable_pi_lambda _ (fun p =>
    (measurable_pi_apply p.2).comp (measurable_Wv A (w p.1)))
  let cur : (Fin m × Z → Bool) → (Fin m → Z → Bool) := fun f i a => f (i, a)
  have mcur : Measurable cur := measurable_pi_lambda _ (fun i => measurable_pi_lambda _
    (fun a => measurable_pi_apply (i, a)))
  set μ := P.map lt with hμ
  haveI : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have key : μ.map (Ψ u) = μ.map (Ψ v) := by
    haveI := Measure.isFiniteMeasure_map μ (Ψ u)
    haveI := Measure.isFiniteMeasure_map μ (Ψ v)
    refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (fun t ht => ?_) (by
        rw [Measure.map_apply (mΨ u) MeasurableSet.univ, Measure.map_apply (mΨ v) MeasurableSet.univ]
        simp)
    obtain ⟨sF, Sset, hS, rfl⟩ := (mem_measurableCylinders _).1 ht
    rw [Measure.map_apply (mΨ u) hS.cylinder, Measure.map_apply (mΨ v) hS.cylinder]
    -- the outside points occurring in sF
    let T : Finset Z := (sF.image Prod.snd).filter (fun a => a ∉ A)
    let r := T.card
    let t : Fin r → Z := fun l => (T.equivFin.symm l : Z)
    have ht_inj : Function.Injective t := fun a b h =>
      T.equivFin.symm.injective (Subtype.ext h)
    have htA : ∀ l, t l ∉ A := fun l => (Finset.mem_filter.1 (T.equivFin.symm l).2).2
    have hT : ∀ p ∈ sF, p.2 ∉ A → ∃ l, t l = p.2 := by
      intro p hp hpA
      have hmem : p.2 ∈ T := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hp, hpA⟩
      exact ⟨T.equivFin ⟨p.2, hmem⟩, by simp [t]⟩
    let U : Fin m ⊕ Fin r → Z := Sum.elim u t
    let V : Fin m ⊕ Fin r → Z := Sum.elim v t
    have hU : Function.Injective U := hu.sumElim ht_inj (fun i l h => htA l (h ▸ huA i))
    have hV : Function.Injective V := hv.sumElim ht_inj (fun i l h => htA l (h ▸ hvA i))
    have hle : ∀ l, rz (t l) p₀ ≤ s := fun l => not_lt.1 (htA l)
    have m1 : ∀ (w : Fin m → Z), (∀ i, w i ∈ A) → ∀ i l, rz (w i) (t l) = rz (t l) p₀ :=
      fun w hw i l => by rw [rz_comm]; exact B2 (htA l) (hw i)
    have m2 : ∀ (w : Fin m → Z), (∀ i, w i ∈ A) → ∀ i l, rz (t l) (w i) = rz (t l) p₀ :=
      fun w hw i l => B2 (htA l) (hw i)
    have hPat : ∀ a b c, rz (U a) (U b) < rz (U b) (U c) ↔ rz (V a) (V b) < rz (V b) (V c) := by
      intro a b c
      rcases a with i | l <;> rcases b with j | l' <;> rcases c with k | l'' <;>
        simp only [U, V, Sum.elim_inl, Sum.elim_inr, m1 u huA, m2 u huA, m1 v hvA, m2 v hvA]
      · exact hP i j k
      · exact iff_of_false (not_lt.2 ((hle l'').trans (B1 (huA i) (huA j)).le))
          (not_lt.2 ((hle l'').trans (B1 (hvA i) (hvA j)).le))
      · exact iff_of_true (lt_of_le_of_lt (hle l) (B1 (huA j) (huA k)))
          (lt_of_le_of_lt (hle l) (B1 (hvA j) (hvA k)))
    obtain ⟨g, hg, hgU⟩ := pat_extend U V hU hV hPat
    have gu : ∀ i, g (u i) = v i := fun i => hgU (Sum.inl i)
    have gt : ∀ l, g (t l) = t l := fun l => hgU (Sum.inr l)
    let Θ : (Z → Z → Bool) → (↥sF → Bool) := fun o p => Wv A o (u p.1.1) p.1.2
    have mΘ : Measurable Θ := measurable_pi_lambda _ (fun p =>
      (measurable_pi_apply p.1.2).comp (measurable_Wv A (u p.1.1)))
    have eu : Ψ u ⁻¹' MeasureTheory.cylinder sF Sset = Θ ⁻¹' Sset := rfl
    have ev : Ψ v ⁻¹' MeasureTheory.cylinder sF Sset = act g ⁻¹' (Θ ⁻¹' Sset) := by
      ext o
      simp only [Set.mem_preimage, MeasureTheory.mem_cylinder]
      have : (fun p : ↥sF => Ψ v o p) = Θ (act g o) := by
        funext p
        simp only [Ψ, Θ, Wv, act]
        by_cases hA : p.1.2 ∈ A
        · simp [hA]
        · obtain ⟨l, hl⟩ := hT p.1 p.2 hA
          simp only [hA, if_false]
          rw [← hl, gt, gu]
      show Finset.restrict sF (Ψ v o) ∈ Sset ↔ _
      rw [show Finset.restrict sF (Ψ v o) = (fun p : ↥sF => Ψ v o p) from rfl, this]
    rw [eu, ev, ← Measure.map_apply (measurable_act g) (mΘ hS), map_act P lt hmeas hinv hg]
  have e1 : (fun ω (i : Fin m) => Wv A (lt ω) (u i)) = cur ∘ Ψ u ∘ lt := rfl
  have e2 : (fun ω (i : Fin m) => Wv A (lt ω) (v i)) = cur ∘ Ψ v ∘ lt := rfl
  rw [e1, e2, ← Measure.map_map mcur ((mΨ u).comp hmeas), ← Measure.map_map mcur ((mΨ v).comp hmeas),
    ← Measure.map_map (mΨ u) hmeas, ← Measure.map_map (mΨ v) hmeas, ← hμ, key]

end Main


lemma twinA {p₀ : Z} {s : ℚ} {n : ℕ} (k : Fin n → Z) (hk : Function.Injective k)
    (hkA : ∀ i, k i ∈ A0 p₀ s) (i : Fin n) :
    ∃ z ∈ A0 p₀ s, (∀ t, z ≠ k t) ∧
      ∀ a b, rz (Function.update k i z a) (Function.update k i z b) = rz (k a) (k b) := by
  obtain ⟨q, hsq, hq⟩ := exists_rat_above (fun p : Fin n × Fin n => rz (k p.1) (k p.2)) s
  set z := fl (k i) q with hz
  have hiz : rz (k i) z = q := rz_fl _ _
  have hne : ∀ t, t ≠ i → rz (k t) (k i) ≠ ⊤ := fun t ht h => ht (hk ((rz_eq_top_iff _ _).1 h))
  have hzt : ∀ t, t ≠ i → rz (k t) z = rz (k t) (k i) := by
    intro t ht
    apply rz_lt_eq; rw [hiz]; exact hq (t, i) (hne t ht)
  have hzA : z ∈ A0 p₀ s := by
    show (s : WithTop ℚ) < rz z p₀
    refine lt_of_lt_of_le (lt_min ?_ (hkA i)) (rz_ultra z (k i) p₀)
    rw [rz_comm, hiz]; exact_mod_cast hsq
  refine ⟨z, hzA, fun t h => ?_, fun a b => ?_⟩
  · by_cases ht : t = i
    · subst ht
      have := hiz; rw [h, rz_self] at this; exact WithTop.top_ne_coe this
    · have := hzt t ht; rw [h, rz_self] at this; exact hne t ht this.symm
  · by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; simp [rz_self]
    · subst ha; rw [Function.update_self, Function.update_of_ne hb, rz_comm, hzt b hb, rz_comm]
    · subst hb; rw [Function.update_self, Function.update_of_ne ha, hzt a ha]
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]

lemma pat2 (x y x' y' : Z) (h : x ≠ y) (h' : x' ≠ y') : ∀ a b c : Fin 2,
    rz (![x, y] a) (![x, y] b) < rz (![x, y] b) (![x, y] c) ↔
      rz (![x', y'] a) (![x', y'] b) < rz (![x', y'] b) (![x', y'] c) := by
  have t1 : rz x y ≠ ⊤ := fun e => h ((rz_eq_top_iff _ _).1 e)
  have t2 : rz x' y' ≠ ⊤ := fun e => h' ((rz_eq_top_iff _ _).1 e)
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [rz_self, rz_comm y x, rz_comm y' x', lt_top_iff_ne_top, t1, t2]

open Classical in
noncomputable def Phi (p : (Z → Bool) × (Z → Bool)) : Bool × Bool :=
  (decide (p.1 = p.2), decide ((∀ a, p.1 a = true → p.2 a = true) ∧ p.1 ≠ p.2))

lemma ms_coord2 (a : Z) (R : Bool → Bool → Prop) :
    MeasurableSet {p : (Z → Bool) × (Z → Bool) | R (p.1 a) (p.2 a)} := by
  have hm : Measurable (fun p : (Z → Bool) × (Z → Bool) => (p.1 a, p.2 a)) :=
    ((measurable_pi_apply a).comp measurable_fst).prodMk ((measurable_pi_apply a).comp measurable_snd)
  have : {p : (Z → Bool) × (Z → Bool) | R (p.1 a) (p.2 a)} =
      (fun p : (Z → Bool) × (Z → Bool) => (p.1 a, p.2 a)) ⁻¹' {q : Bool × Bool | R q.1 q.2} := rfl
  rw [this]; exact hm (Set.toFinite _).measurableSet

lemma measurable_Phi : Measurable Phi := by
  classical
  have hE : MeasurableSet {p : (Z → Bool) × (Z → Bool) | p.1 = p.2} := by
    have : {p : (Z → Bool) × (Z → Bool) | p.1 = p.2} = ⋂ a, {p | p.1 a = p.2 a} := by
      ext p; simp [funext_iff]
    rw [this]; exact MeasurableSet.iInter (fun a => ms_coord2 a (fun x y => x = y))
  have hI : MeasurableSet {p : (Z → Bool) × (Z → Bool) | ∀ a, p.1 a = true → p.2 a = true} := by
    have : {p : (Z → Bool) × (Z → Bool) | ∀ a, p.1 a = true → p.2 a = true} =
        ⋂ a, {p | p.1 a = true → p.2 a = true} := by
      ext p; simp
    rw [this]; exact MeasurableSet.iInter (fun a => ms_coord2 a (fun x y => x = true → y = true))
  unfold Phi
  refine Measurable.prodMk (measurable_to_bool ?_) (measurable_to_bool ?_)
  · convert hE using 1; ext p; simp
  · convert hI.inter hE.compl using 1; ext p; simp

section Final
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
  (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
include hmeas hinv

lemma exch {p₀ : Z} {s : ℚ} {n : ℕ} (k k' : Fin n → Z) (hk : Function.Injective k)
    (hk' : Function.Injective k') (hkA : ∀ i, k i ∈ A0 p₀ s) (hk'A : ∀ i, k' i ∈ A0 p₀ s) :
    P.map (fun ω (i : Fin n) => Wv (A0 p₀ s) (lt ω) (k i)) =
      P.map (fun ω (i : Fin n) => Wv (A0 p₀ s) (lt ω) (k' i)) := by
  classical
  set A := A0 p₀ s with hAdef
  have hinf : Set.Infinite A := by
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => fl p₀ (|s| + 1 + (m : ℚ)))
      ?_ ?_
    · intro a b h
      have h1 := congrArg (rz p₀) h
      simp only [rz_fl] at h1
      have h2 := WithTop.coe_injective h1
      have h3 : (a : ℚ) = b := by linarith
      exact_mod_cast h3
    · intro m
      show (s : WithTop ℚ) < rz (fl p₀ _) p₀
      rw [rz_comm, rz_fl]
      have := le_abs_self s
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      exact_mod_cast (by linarith : s < |s| + 1 + (m : ℚ))
  haveI : Infinite ↥A := hinf.to_subtype
  letI : Encodable ↥A := Encodable.ofCountable _
  letI : Denumerable ↥A := Denumerable.ofEncodableOfInfinite ↥A
  let e : ℕ ≃ ↥A := (Denumerable.eqv ↥A).symm
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real (Z → Bool)
  let X : ℕ → Ω → ℝ := fun m ω => φ (Wv A (lt ω) (e m))
  have hX : ∀ m, Measurable (X m) := fun m => hφ.measurable.comp ((measurable_Wv A _).comp hmeas)
  have mWt : ∀ {r : ℕ} (w : Fin r → Z), Measurable (fun ω (i : Fin r) => Wv A (lt ω) (w i)) :=
    fun w => measurable_pi_lambda _ (fun i => (measurable_Wv A (w i)).comp hmeas)
  have push : ∀ {r : ℕ} (w w' : Fin r → Z) {γ : Type} [MeasurableSpace γ]
      (F : (Fin r → Z → Bool) → γ), Measurable F →
      P.map (fun ω i => Wv A (lt ω) (w i)) = P.map (fun ω i => Wv A (lt ω) (w' i)) →
      P.map (fun ω => F (fun i => Wv A (lt ω) (w i))) =
        P.map (fun ω => F (fun i => Wv A (lt ω) (w' i))) := by
    intro r w w' γ _ F hF h
    have := congrArg (Measure.map F) h
    rwa [Measure.map_map hF (mWt w), Measure.map_map hF (mWt w')] at this
  have eneq : ∀ i j, i ≠ j → (e i : Z) ≠ e j := fun i j hij h => hij (e.injective (Subtype.ext h))
  have h1 : ∀ i j, P.map (X i) = P.map (X j) := by
    intro i j
    exact push (fun _ : Fin 1 => (e i : Z)) (fun _ => (e j : Z)) (fun W => φ (W 0))
      (hφ.measurable.comp (measurable_pi_apply 0))
      (fd P lt hmeas hinv _ _ (fun a b _ => Subsingleton.elim a b)
        (fun a b _ => Subsingleton.elim a b) (fun _ => (e i).2) (fun _ => (e j).2)
        (fun a b c => by simp [rz_self]))
  have h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (X i ω, X j ω)) = P.map (fun ω => (X i' ω, X j' ω)) := by
    intro i j i' j' hij hij'
    have inj : ∀ a b : ℕ, a ≠ b → Function.Injective ![(e a : Z), e b] := by
      intro a b hab x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [eneq a b hab, (eneq a b hab).symm]
    exact push ![(e i : Z), e j] ![(e i' : Z), e j'] (fun W => (φ (W 0), φ (W 1)))
      ((hφ.measurable.comp (measurable_pi_apply 0)).prodMk
        (hφ.measurable.comp (measurable_pi_apply 1)))
      (fd P lt hmeas hinv _ _ (inj _ _ hij) (inj _ _ hij')
        (fun t => by fin_cases t <;> simp [(e i).2, (e j).2])
        (fun t => by fin_cases t <;> simp [(e i').2, (e j').2])
        (pat2 _ _ _ _ (eneq _ _ hij) (eneq _ _ hij')))
  have h3 : ∀ N : ℕ, 1 ≤ N → ∀ i < N, ∃ j, N ≤ j ∧
      P.map (fun ω (t : Fin N) => X t ω) =
        P.map (fun ω (t : Fin N) => X (if (t : ℕ) = i then j else t) ω) := by
    intro N _ i hi
    let u : Fin N → Z := fun t => e t
    have hu : Function.Injective u := fun a b h => Fin.ext (e.injective (Subtype.ext h))
    obtain ⟨z, hzA, hzn, hzpat⟩ := twinA u hu (fun t => (e t).2) ⟨i, hi⟩
    let v := Function.update u ⟨i, hi⟩ z
    have hv : Function.Injective v := by
      intro a b hab
      by_cases ha : a = ⟨i, hi⟩ <;> by_cases hb : b = ⟨i, hi⟩
      · rw [ha, hb]
      · subst ha; simp only [v, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab (hzn b)
      · subst hb; simp only [v, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab.symm (hzn a)
      · simp only [v, Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hu hab
    have hvA : ∀ t, v t ∈ A := by
      intro t
      by_cases ht : t = ⟨i, hi⟩
      · rw [ht]; simp only [v, Function.update_self]; exact hzA
      · simp only [v, Function.update_of_ne ht]; exact (e t).2
    have hfd := fd P lt hmeas hinv u v hu hv (fun t => (e t).2) hvA
      (fun a b c => by rw [hzpat a b, hzpat b c])
    refine ⟨e.symm ⟨z, hzA⟩, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      exact hzn ⟨e.symm ⟨z, hzA⟩, hlt⟩ (by simp [u])
    · have := push u v (fun W (t : Fin N) => φ (W t))
        (measurable_pi_lambda _ (fun t => hφ.measurable.comp (measurable_pi_apply t))) hfd
      have eR : (fun ω (t : Fin N) => X (if (t : ℕ) = i then e.symm ⟨z, hzA⟩ else t) ω) =
          (fun ω => (fun W (t : Fin N) => φ (W t)) (fun t => Wv A (lt ω) (v t))) := by
        funext ω t
        simp only [X, v]
        by_cases ht : (t : ℕ) = i
        · rw [if_pos ht, Equiv.apply_symm_apply, show t = ⟨i, hi⟩ from Fin.ext ht,
            Function.update_self]
        · rw [if_neg ht, Function.update_of_ne (fun h => ht (by rw [h]))]
      rw [eR]; exact this
  have thm := PhyloCSP.theorem_8_1 P X hX h1 h2 h3
  let f : Fin n → ℕ := fun i => e.symm ⟨k i, hkA i⟩
  let f' : Fin n → ℕ := fun i => e.symm ⟨k' i, hk'A i⟩
  have hf : Function.Injective f := fun a b h => hk (by
    have := congrArg (fun m => (e m : Z)) h; simpa [f] using this)
  have hf' : Function.Injective f' := fun a b h => hk' (by
    have := congrArg (fun m => (e m : Z)) h; simpa [f'] using this)
  obtain ⟨τ, hτ, hτf⟩ := perm_extend f f' hf hf'
  have hlaw := thm τ hτ
  obtain ⟨ψ, hψ, hψφ⟩ := hφ.exists_measurable_extend measurable_id (fun _ => ⟨fun _ => false⟩)
  let proj : (ℕ → ℝ) → (Fin n → Z → Bool) := fun w i => ψ (w (f' i))
  have mproj : Measurable proj := measurable_pi_lambda _ (fun i => hψ.comp (measurable_pi_apply _))
  have m1 : Measurable (fun ω m => X (τ m) ω) := measurable_pi_lambda _ (fun m => hX _)
  have m2 : Measurable (fun ω m => X m ω) := measurable_pi_lambda _ hX
  have := congrArg (Measure.map proj) hlaw
  rw [Measure.map_map mproj m1, Measure.map_map mproj m2] at this
  have c1 : proj ∘ (fun ω m => X (τ m) ω) = fun ω (i : Fin n) => Wv A (lt ω) (k i) := by
    funext ω i
    simp only [Function.comp_apply, proj, X, hτf, f, Equiv.apply_symm_apply]
    exact congrFun hψφ _
  have c2 : proj ∘ (fun ω m => X m ω) = fun ω (i : Fin n) => Wv A (lt ω) (k' i) := by
    funext ω i
    simp only [Function.comp_apply, proj, X, f', Equiv.apply_symm_apply]
    exact congrFun hψφ _
  rw [c1, c2] at this
  exact this

open Classical in
lemma main (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (n : ℕ) (k k' : Fin n → Z) (hk : Function.Injective k) (hk' : Function.Injective k') :
    P.map (fun ω (a b : Fin n) =>
        (decide (simRel (lt ω) (k a) (k b)), decide (precRel (lt ω) (k a) (k b)))) =
      P.map (fun ω (a b : Fin n) =>
        (decide (simRel (lt ω) (k' a) (k' b)), decide (precRel (lt ω) (k' a) (k' b)))) := by
  let p₀ : Z := default
  obtain ⟨s, hs⟩ := exists_rat_below (fun x : Fin n ⊕ Fin n => rz (Sum.elim k k' x) p₀)
  have hkA : ∀ i, k i ∈ A0 p₀ s := fun i => hs (Sum.inl i)
  have hk'A : ∀ i, k' i ∈ A0 p₀ s := fun i => hs (Sum.inr i)
  have red : ∀ (w : Fin n → Z), (∀ i, w i ∈ A0 p₀ s) →
      P.map (fun ω (a b : Fin n) =>
        (decide (simRel (lt ω) (w a) (w b)), decide (precRel (lt ω) (w a) (w b)))) =
      (P.map (fun ω (i : Fin n) => Wv (A0 p₀ s) (lt ω) (w i))).map
        (fun W (a b : Fin n) => Phi (W a, W b)) := by
    intro w hw
    have mW : Measurable (fun ω (i : Fin n) => Wv (A0 p₀ s) (lt ω) (w i)) :=
      measurable_pi_lambda _ (fun i => (measurable_Wv _ (w i)).comp hmeas)
    have mF : Measurable (fun (W : Fin n → Z → Bool) (a b : Fin n) => Phi (W a, W b)) :=
      measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun b =>
        measurable_Phi.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))))
    rw [Measure.map_map mF mW]
    apply Measure.map_congr
    filter_upwards [good P lt hmeas hinv] with ω hG
    funext a b
    simp only [Function.comp_apply, Phi]
    refine Prod.ext ?_ ?_
    · show decide _ = decide _
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact sim_iff (lt ω) (horder ω) hG (hw a) (hw b)
    · show decide _ = decide _
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact prec_iff (lt ω) (horder ω) hG (hw a) (hw b)
  rw [red k hkA, red k' hk'A, exch P lt hmeas hinv k k' hk hk' hkA hk'A]

end Final

end PhyloCSP.L93Aux

open PhyloCSP PhyloCSP.L93Aux in
open Classical in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
    (n : ℕ) (k k' : Fin n → Z) (hk : Function.Injective k) (hk' : Function.Injective k') :
    P.map (fun ω (a b : Fin n) =>
        (decide (simRel (lt ω) (k a) (k b)), decide (precRel (lt ω) (k a) (k b)))) =
      P.map (fun ω (a b : Fin n) =>
        (decide (simRel (lt ω) (k' a) (k' b)), decide (precRel (lt ω) (k' a) (k' b)))) :=
  main P lt hmeas hinv horder n k k' hk hk'
