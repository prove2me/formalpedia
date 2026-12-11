-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.projective_completion
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:15:18.173012+00:00
-- url     : https://prove2.me/submissions/5081616b-6e4b-4265-8ce1-49855e45de6f

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026.Aff

open ConantFreitagMubayiTerry2026

variable {F : Type} [Field F] {mul : F → F → F}

lemma mul_sub_left (h : IsPresemifieldMul mul) (x x' y : F) :
    mul (x - x') y = mul x y - mul x' y := by
  have := h.1 (x - x') x' y
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma mul_sub_right (h : IsPresemifieldMul mul) (x y y' : F) :
    mul x (y - y') = mul x y - mul x y' := by
  have := h.2.1 x (y - y') y'
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma inj_right (h : IsPresemifieldMul mul) {x : F} (hx : x ≠ 0) :
    Function.Injective (mul x) := by
  intro y y' hy
  have h1 : mul x (y - y') = 0 := by rw [mul_sub_right h, hy, sub_self]
  rcases h.2.2 _ _ h1 with h2 | h2
  · exact absurd h2 hx
  · exact sub_eq_zero.mp h2

lemma inj_left (h : IsPresemifieldMul mul) {m : F} (hm : m ≠ 0) :
    Function.Injective (fun x => mul x m) := by
  intro x x' hx
  have h1 : mul (x - x') m = 0 := by rw [mul_sub_left h]; exact sub_eq_zero.mpr hx
  rcases h.2.2 _ _ h1 with h2 | h2
  · exact sub_eq_zero.mp h2
  · exact absurd h2 hm

lemma surj_right [Finite F] (h : IsPresemifieldMul mul) {x : F} (hx : x ≠ 0) :
    Function.Surjective (mul x) :=
  Finite.surjective_of_injective (inj_right h hx)

lemma surj_left [Finite F] (h : IsPresemifieldMul mul) {m : F} (hm : m ≠ 0) :
    Function.Surjective (fun x => mul x m) :=
  Finite.surjective_of_injective (inj_left h hm)

theorem isAffinePlane_affineLines' [Finite F] (h : IsPresemifieldMul mul) :
    IsAffinePlane (affineLines F mul) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- partial plane
    rintro l₁ (⟨c, rfl⟩ | ⟨m, b, rfl⟩) l₂ (⟨c', rfl⟩ | ⟨m', b', rfl⟩) hne z ⟨hz1, hz2⟩ w ⟨hw1, hw2⟩
    · exfalso; apply hne
      simp only [Set.mem_setOf_eq] at hz1 hz2
      rw [← hz1, ← hz2]
    · simp only [Set.mem_setOf_eq] at hz1 hz2 hw1 hw2
      refine Prod.ext (hz1.trans hw1.symm) ?_
      rw [hz2, hw2, hz1, hw1]
    · simp only [Set.mem_setOf_eq] at hz1 hz2 hw1 hw2
      refine Prod.ext (hz2.trans hw2.symm) ?_
      rw [hz1, hw1, hz2, hw2]
    · simp only [Set.mem_setOf_eq] at hz1 hz2 hw1 hw2
      by_cases hx : z.1 = w.1
      · refine Prod.ext hx ?_
        rw [hz1, hw1, hx]
      · exfalso; apply hne
        have hd : z.1 - w.1 ≠ 0 := sub_ne_zero.mpr hx
        have hm : m = m' := by
          apply inj_right h hd
          rw [mul_sub_left h, mul_sub_left h]
          linear_combination -hz1 + hw1 + hz2 - hw2
        have hb : b = b' := by
          rw [hm] at hz1
          linear_combination hz2 - hz1
        rw [hm, hb]
  · -- joins
    intro p q hpq
    by_cases hx : p.1 = q.1
    · exact ⟨{z | z.1 = p.1}, Or.inl ⟨p.1, rfl⟩, rfl, hx.symm⟩
    · obtain ⟨m, hm⟩ := surj_right h (sub_ne_zero.mpr hx) (p.2 - q.2)
      rw [mul_sub_left h] at hm
      refine ⟨{z | z.2 = mul z.1 m + (p.2 - mul p.1 m)}, Or.inr ⟨m, _, rfl⟩, ?_, ?_⟩
      · simp only [Set.mem_setOf_eq]; ring
      · simp only [Set.mem_setOf_eq]; linear_combination hm
  · -- parallel postulate
    rintro l (⟨c, rfl⟩ | ⟨m, b, rfl⟩) p hp
    · simp only [Set.mem_setOf_eq] at hp
      refine ⟨{z | z.1 = p.1}, ⟨Or.inl ⟨p.1, rfl⟩, rfl, ?_⟩, ?_⟩
      · rw [Set.disjoint_left]
        intro z hz hz'
        simp only [Set.mem_setOf_eq] at hz hz'
        exact hp (hz'.symm.trans hz)
      · rintro l'' ⟨(⟨c'', rfl⟩ | ⟨m, b, rfl⟩), hpl, hdis⟩
        · simp only [Set.mem_setOf_eq] at hpl
          rw [hpl]
        · exfalso
          rw [Set.disjoint_left] at hdis
          exact hdis (a := (c, mul c m + b)) (show _ = _ from rfl) (show _ = _ from rfl)
    · simp only [Set.mem_setOf_eq] at hp
      refine ⟨{z | z.2 = mul z.1 m + (p.2 - mul p.1 m)}, ⟨Or.inr ⟨m, _, rfl⟩, ?_, ?_⟩, ?_⟩
      · simp only [Set.mem_setOf_eq]; ring
      · rw [Set.disjoint_left]
        intro z hz hz'
        simp only [Set.mem_setOf_eq] at hz hz'
        apply hp
        linear_combination hz - hz'
      · rintro l'' ⟨(⟨c'', rfl⟩ | ⟨m', b', rfl⟩), hpl, hdis⟩
        · exfalso
          rw [Set.disjoint_left] at hdis
          exact hdis (a := (c'', mul c'' m + b)) (show _ = _ from rfl) (show _ = _ from rfl)
        · simp only [Set.mem_setOf_eq] at hpl
          rw [Set.disjoint_left] at hdis
          have hm : m' = m := by
            by_contra hne
            obtain ⟨x, hx⟩ := surj_left h (sub_ne_zero.mpr (Ne.symm hne)) (b' - b)
            simp only at hx
            rw [mul_sub_right h] at hx
            refine hdis (a := (x, mul x m + b)) (show _ = _ from rfl) ?_
            simp only [Set.mem_setOf_eq]
            linear_combination hx
          have hb : b' = p.2 - mul p.1 m := by
            rw [hm] at hpl
            linear_combination -hpl
          rw [hm, hb]
  · -- three non-collinear points
    refine ⟨(0, 0), (1, 0), (0, 1), ?_⟩
    rintro ⟨l, (⟨c, rfl⟩ | ⟨m, b, rfl⟩), h1, h2, h3⟩
    · exact one_ne_zero (α := F) (h2.trans h1.symm)
    · exact one_ne_zero (α := F) (h3.trans h1.symm)

end ConantFreitagMubayiTerry2026.Aff

namespace ConantFreitagMubayiTerry2026.Proj

open ConantFreitagMubayiTerry2026

variable {P : Type}

/-- The direction (parallel class) of a line `l`: all lines equal to or disjoint from `l`. -/
def dir (L : Set (Set P)) (l : Set P) : Set (Set P) := {m | m ∈ L ∧ (m = l ∨ Disjoint m l)}

lemma par_trans {L : Set (Set P)} (hA : IsAffinePlane L) {l m n : Set P} (hl : l ∈ L)
    (hm : m ∈ L) (hn : n ∈ L) (h1 : l = m ∨ Disjoint l m) (h2 : m = n ∨ Disjoint m n) :
    l = n ∨ Disjoint l n := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hne, hnd⟩ := hcon
  obtain ⟨p, hpl, hpn⟩ := Set.not_disjoint_iff.mp hnd
  have hpm : p ∉ m := fun hpm => Set.disjoint_left.mp h1 hpl hpm
  obtain ⟨l', -, huniq⟩ := hA.2.2.1 m hm p hpm
  have e1 := huniq l ⟨hl, hpl, h1.symm⟩
  have e2 := huniq n ⟨hn, hpn, h2⟩
  exact hne (e1.trans e2.symm)

lemma dir_eq {L : Set (Set P)} (hA : IsAffinePlane L) {l m : Set P} (hl : l ∈ L) (hm : m ∈ L)
    (h : l = m ∨ Disjoint l m) : dir L l = dir L m := by
  ext n
  constructor
  · rintro ⟨hn, h1⟩
    exact ⟨hn, par_trans hA hn hl hm h1 h⟩
  · rintro ⟨hn, h1⟩
    refine ⟨hn, par_trans hA hn hm hl h1 ?_⟩
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h.symm

lemma par_of_dir_eq {L : Set (Set P)} {l m : Set P} (hl : l ∈ L) (h : dir L l = dir L m) :
    l = m ∨ Disjoint l m := by
  have : l ∈ dir L l := ⟨hl, Or.inl rfl⟩
  rw [h] at this
  exact this.2

/-- Two lines with the same direction sharing a point are equal. -/
lemma eq_of_dir_eq_of_mem {L : Set (Set P)} {l m : Set P} (hl : l ∈ L)
    (h : dir L l = dir L m) {p : P} (hpl : p ∈ l) (hpm : p ∈ m) : l = m := by
  rcases par_of_dir_eq hl h with h1 | h1
  · exact h1
  · exact absurd hpm (Set.disjoint_left.mp h1 hpl)

/-- The points at infinity: the directions of lines. -/
abbrev Dir (L : Set (Set P)) := {D : Set (Set P) // ∃ l ∈ L, D = dir L l}

def mkDir (L : Set (Set P)) {l : Set P} (hl : l ∈ L) : Dir L := ⟨dir L l, l, hl, rfl⟩

/-- A line of the affine plane together with its point at infinity. -/
def extLine (L : Set (Set P)) (l : Set P) : Set (P ⊕ Dir L) :=
  {z | (∃ p ∈ l, z = Sum.inl p) ∨ ∃ d : Dir L, d.1 = dir L l ∧ z = Sum.inr d}

/-- The line at infinity. -/
def infLine (L : Set (Set P)) : Set (P ⊕ Dir L) := {z | ∃ d : Dir L, z = Sum.inr d}

/-- The lines of the projective completion. -/
def projLines (L : Set (Set P)) : Set (Set (P ⊕ Dir L)) :=
  {s | (∃ l ∈ L, s = extLine L l) ∨ s = infLine L}

@[simp] lemma inl_mem_ext {L : Set (Set P)} {l : Set P} {p : P} :
    (Sum.inl p : P ⊕ Dir L) ∈ extLine L l ↔ p ∈ l := by
  simp [extLine]

@[simp] lemma inr_mem_ext {L : Set (Set P)} {l : Set P} {d : Dir L} :
    (Sum.inr d : P ⊕ Dir L) ∈ extLine L l ↔ d.1 = dir L l := by
  constructor
  · rintro (⟨p, -, h⟩ | ⟨e, he, h⟩)
    · exact absurd h Sum.inr_ne_inl
    · rw [Sum.inr.inj h]; exact he
  · intro h; exact Or.inr ⟨d, h, rfl⟩

@[simp] lemma inl_not_mem_inf {L : Set (Set P)} {p : P} :
    (Sum.inl p : P ⊕ Dir L) ∉ infLine L := by
  simp [infLine]

@[simp] lemma inr_mem_inf {L : Set (Set P)} {d : Dir L} :
    (Sum.inr d : P ⊕ Dir L) ∈ infLine L :=
  ⟨d, rfl⟩

theorem projective_of_noncollinear {L : Set (Set P)} (hA : IsAffinePlane L)
    {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hncol : ¬ Collinear3 L p q r) :
    IsProjectivePlane (projLines L) := by
  have hPP := hA.1
  have hJ := hA.2.1
  have hPar := hA.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- partial plane
    rintro s (⟨l, hl, rfl⟩ | rfl) t (⟨m, hm, rfl⟩ | rfl) hne
    · have hlm : l ≠ m := fun h => hne (by rw [h])
      rintro (x | d) ⟨hx1, hx2⟩ (y | e) ⟨hy1, hy2⟩
      · simp only [inl_mem_ext] at hx1 hx2 hy1 hy2
        exact congrArg Sum.inl (hPP l hl m hm hlm ⟨hx1, hx2⟩ ⟨hy1, hy2⟩)
      · simp only [inl_mem_ext, inr_mem_ext] at hx1 hx2 hy1 hy2
        exact absurd (eq_of_dir_eq_of_mem hl (hy1.symm.trans hy2) hx1 hx2) hlm
      · simp only [inl_mem_ext, inr_mem_ext] at hx1 hx2 hy1 hy2
        exact absurd (eq_of_dir_eq_of_mem hl (hx1.symm.trans hx2) hy1 hy2) hlm
      · simp only [inr_mem_ext] at hx1 hy1
        exact congrArg Sum.inr (Subtype.ext (hx1.trans hy1.symm))
    · rintro (x | d) ⟨hx1, hx2⟩ (y | e) ⟨hy1, hy2⟩
      · exact absurd hx2 inl_not_mem_inf
      · exact absurd hx2 inl_not_mem_inf
      · exact absurd hy2 inl_not_mem_inf
      · simp only [inr_mem_ext] at hx1 hy1
        exact congrArg Sum.inr (Subtype.ext (hx1.trans hy1.symm))
    · rintro (x | d) ⟨hx1, hx2⟩ (y | e) ⟨hy1, hy2⟩
      · exact absurd hx1 inl_not_mem_inf
      · exact absurd hx1 inl_not_mem_inf
      · exact absurd hy1 inl_not_mem_inf
      · simp only [inr_mem_ext] at hx2 hy2
        exact congrArg Sum.inr (Subtype.ext (hx2.trans hy2.symm))
    · exact absurd rfl hne
  · -- any two distinct lines meet
    rintro s (⟨l, hl, rfl⟩ | rfl) t (⟨m, hm, rfl⟩ | rfl) hne
    · by_cases hd : Disjoint l m
      · refine ⟨Sum.inr (mkDir L hl), ?_, ?_⟩
        · simp [mkDir]
        · simp only [inr_mem_ext, mkDir]; exact dir_eq hA hl hm (Or.inr hd)
      · obtain ⟨x, hxl, hxm⟩ := Set.not_disjoint_iff.mp hd
        exact ⟨Sum.inl x, by simpa using hxl, by simpa using hxm⟩
    · exact ⟨Sum.inr (mkDir L hl), by simp [mkDir], by simp⟩
    · exact ⟨Sum.inr (mkDir L hm), by simp, by simp [mkDir]⟩
    · exact absurd rfl hne
  · -- joins
    rintro (x | d) (y | e) hxy
    · have hxy' : x ≠ y := fun h => hxy (by rw [h])
      obtain ⟨l, hl, hxl, hyl⟩ := hJ x y hxy'
      exact ⟨extLine L l, Or.inl ⟨l, hl, rfl⟩, by simpa using hxl, by simpa using hyl⟩
    · obtain ⟨D, l, hl, hD⟩ := e
      by_cases hxl : x ∈ l
      · exact ⟨extLine L l, Or.inl ⟨l, hl, rfl⟩, by simpa using hxl, by simpa using hD⟩
      · obtain ⟨m, ⟨hm, hxm, hdis⟩, -⟩ := hPar l hl x hxl
        refine ⟨extLine L m, Or.inl ⟨m, hm, rfl⟩, by simpa using hxm, ?_⟩
        simp only [inr_mem_ext]
        rw [hD]; exact dir_eq hA hl hm (Or.inr hdis)
    · obtain ⟨D, l, hl, hD⟩ := d
      by_cases hyl : y ∈ l
      · exact ⟨extLine L l, Or.inl ⟨l, hl, rfl⟩, by simpa using hD, by simpa using hyl⟩
      · obtain ⟨m, ⟨hm, hym, hdis⟩, -⟩ := hPar l hl y hyl
        refine ⟨extLine L m, Or.inl ⟨m, hm, rfl⟩, ?_, by simpa using hym⟩
        simp only [inr_mem_ext]
        rw [hD]; exact dir_eq hA hl hm (Or.inr hdis)
    · exact ⟨infLine L, Or.inr rfl, by simp, by simp⟩
  · -- four points, no three collinear
    obtain ⟨lpr, hlpr, hp1, hr1⟩ := hJ p r hpr
    obtain ⟨lqr, hlqr, hq2, hr2⟩ := hJ q r hqr
    have hdne : dir L lpr ≠ dir L lqr := by
      intro h
      have := eq_of_dir_eq_of_mem hlpr h hr1 hr2
      exact hncol ⟨lpr, hlpr, hp1, by rw [this]; exact hq2, hr1⟩
    refine ⟨Sum.inl p, Sum.inl q, Sum.inr (mkDir L hlpr), Sum.inr (mkDir L hlqr),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => hpq (Sum.inl_injective h)
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
    · intro h
      exact hdne (congrArg Subtype.val (Sum.inr_injective h))
    · rintro ⟨s, (⟨m, hm, rfl⟩ | rfl), h1, h2, h3⟩
      · simp only [inl_mem_ext, inr_mem_ext, mkDir] at h1 h2 h3
        have := eq_of_dir_eq_of_mem hlpr h3 hp1 h1
        exact hncol ⟨m, hm, h1, h2, by rw [← this]; exact hr1⟩
      · exact inl_not_mem_inf h1
    · rintro ⟨s, (⟨m, hm, rfl⟩ | rfl), h1, h2, h3⟩
      · simp only [inl_mem_ext, inr_mem_ext, mkDir] at h1 h2 h3
        have := eq_of_dir_eq_of_mem hlqr h3 hq2 h2
        exact hncol ⟨m, hm, h1, h2, by rw [← this]; exact hr2⟩
      · exact inl_not_mem_inf h1
    · rintro ⟨s, (⟨m, hm, rfl⟩ | rfl), h1, h2, h3⟩
      · simp only [inl_mem_ext, inr_mem_ext, mkDir] at h1 h2 h3
        exact hdne (h2.trans h3.symm)
      · exact inl_not_mem_inf h1
    · rintro ⟨s, (⟨m, hm, rfl⟩ | rfl), h1, h2, h3⟩
      · simp only [inl_mem_ext, inr_mem_ext, mkDir] at h1 h2 h3
        exact hdne (h2.trans h3.symm)
      · exact inl_not_mem_inf h1

theorem strong_embedding (L : Set (Set P)) :
    IsStrongEmbedding L (projLines L) (Sum.inl : P → P ⊕ Dir L)
      (fun l => ⟨extLine L l.1, Or.inl ⟨l.1, l.2, rfl⟩⟩) := by
  refine ⟨⟨Sum.inl_injective, ?_, ?_⟩, ?_⟩
  · rintro ⟨l, hl⟩ ⟨m, hm⟩ h
    have h' : extLine L l = extLine L m := congrArg Subtype.val h
    apply Subtype.ext
    ext x
    have := Set.ext_iff.mp h' (Sum.inl x)
    simpa using this
  · intro x l hx
    simpa using hx
  · intro x l hx
    simpa using hx

lemma exists_line_through {L : Set (Set P)} [Nontrivial P] (hJ : HasJoins L) (a b : P) :
    ∃ l ∈ L, a ∈ l ∧ b ∈ l := by
  by_cases h : a = b
  · subst h
    obtain ⟨s, hs⟩ := exists_ne a
    obtain ⟨l, hl, ha, -⟩ := hJ a s hs.symm
    exact ⟨l, hl, ha, ha⟩
  · exact hJ a b h

theorem projective_of_nontrivial {Q : Type} [Nontrivial Q] (M : Set (Set Q))
    (hM : IsAffinePlane M) : IsProjectivePlane (projLines M) := by
  obtain ⟨p, q, r, hncol⟩ := hM.2.2.2
  have hJ := hM.2.1
  have hpq : p ≠ q := by
    rintro rfl
    obtain ⟨l, hl, h1, h2⟩ := exists_line_through hJ p r
    exact hncol ⟨l, hl, h1, h1, h2⟩
  have hpr : p ≠ r := by
    rintro rfl
    obtain ⟨l, hl, h1, h2⟩ := exists_line_through hJ p q
    exact hncol ⟨l, hl, h1, h2, h1⟩
  have hqr : q ≠ r := by
    rintro rfl
    obtain ⟨l, hl, h1, h2⟩ := exists_line_through hJ p q
    exact hncol ⟨l, hl, h1, h2, h2⟩
  exact projective_of_noncollinear hM hpq hpr hqr hncol

theorem projective_completion' {P : Type} [Finite P] (L : Set (Set P)) (hA : IsAffinePlane L) :
    ∃ (P' : Type) (_ : Finite P') (L' : Set (Set P')) (f : P → P') (g : L → L'),
      IsProjectivePlane L' ∧ IsStrongEmbedding L L' f g := by
  rcases subsingleton_or_nontrivial P with hs | hn
  · -- degenerate case: a single point and no lines
    have hLempty : ∀ l, l ∉ L := by
      intro l hl
      obtain ⟨p, q, r, hncol⟩ := hA.2.2.2
      have hq : q = p := Subsingleton.elim _ _
      have hr : r = p := Subsingleton.elim _ _
      rw [hq, hr] at hncol
      by_cases hp : p ∈ l
      · exact hncol ⟨l, hl, hp, hp, hp⟩
      · obtain ⟨l', ⟨hl', hpl', -⟩, -⟩ := hA.2.2.1 l hl p hp
        exact hncol ⟨l', hl', hpl', hpl', hpl'⟩
    have h2 : IsPresemifieldMul (fun x y : ZMod 2 => x * y) :=
      ⟨fun x x' y => add_mul x x' y, fun x y y' => mul_add x y y', fun x y h => mul_eq_zero.mp h⟩
    have hA2 : IsAffinePlane (affineLines (ZMod 2) (fun x y => x * y)) :=
      Aff.isAffinePlane_affineLines' h2
    refine ⟨(ZMod 2 × ZMod 2) ⊕ Dir (affineLines (ZMod 2) (fun x y => x * y)), inferInstance,
      projLines _, fun _ => Sum.inl (0, 0), fun l => absurd l.2 (hLempty l.1),
      projective_of_nontrivial _ hA2, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b _; exact Subsingleton.elim a b
    · intro l; exact absurd l.2 (hLempty l.1)
    · intro p l; exact absurd l.2 (hLempty l.1)
    · intro p l; exact absurd l.2 (hLempty l.1)
  · exact ⟨P ⊕ Dir L, inferInstance, projLines L, Sum.inl, _, projective_of_nontrivial L hA,
      strong_embedding L⟩

end ConantFreitagMubayiTerry2026.Proj

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {P : Type} [Finite P] (L : Set (Set P)) (hA : IsAffinePlane L) :
    ∃ (P' : Type) (_ : Finite P') (L' : Set (Set P')) (f : P → P') (g : L → L'),
      IsProjectivePlane L' ∧ IsStrongEmbedding L L' f g :=
  Proj.projective_completion' L hA
