-- Prove2me | solution 1 for MRW20.thm_4_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T01:55:43.474787+00:00
-- url     : https://prove2.me/submissions/086b52e2-a059-431f-9efc-8de181be2efd

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_41.hex_f3.Def_Tile_MRW20_Count_Capacity
import Mathlib.Data.Finset.Sort
import Definitions.hex_47.hex_29.Def_Tile_MRW20_Count_Cone
import Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn
import Definitions.hex_38.hex_3f.Def_Tile_Geometry_LatticePath
import Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility
import Mathlib.Data.Int.Interval
import Definitions.hex_0d.hex_41.Def_Tile_Geometry_Planar_SeedBounds
import Definitions.hex_9f.hex_fa.Def_Tile_ATAM_OneCell
import Definitions.hex_fe.hex_bb.Def_Tile_Model_Dynamics
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Set.Card
import Definitions.hex_14.hex_9f.Def_Tile_ATAM_Transport2D
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_71.hex_24.Def_Tile_ATAM_Paths_Priority
import Definitions.hex_80.hex_10.Def_Tile_Geometry_Planar_Embedding
import Definitions.hex_55.hex_a7.Def_Tile_Geometry_Planar_TwoEndedCutSides
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_2c.hex_74.Def_Tile_MRW20_Spans
import Definitions.hex_63.hex_87.Def_Tile_MRW20_Sides
import Definitions.hex_3d.hex_4e.Def_Tile_MRW20_SpanShield
import Definitions.hex_cc.hex_00.Def_Tile_MRW20_WestGlues
import Definitions.hex_e8.hex_fc.Def_Tile_MRW20_EastSpans
import Definitions.hex_ac.hex_a9.Def_Tile_MRW20_Theorem46
import Theorems.hex_ec.hex_8a.Thm_MRW20_lemma_3_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.MRW20.Count.Recurrence
section

namespace Tile

namespace MRW20

/-- **B12** (bounded recurrence).  The recurrence is assumed only for `c < N`; the
bound is concluded for every `c ≤ N`.  `C` is the paper's `4s + 6`. -/
theorem spanClass_recurrence_bound (t s N : ℕ) (ht : 1 ≤ t) (A : ℕ → ℕ)
    (h0 : A 0 + 2 ≤ 4 * t * (4 * s + 6))
    (hrec : ∀ c < N, A (c + 1) ≤ (1 + 4 * t ^ 2) * A c + 4 * t ^ 2 * (4 * s + 6) + 1) :
    ∀ c ≤ N, A c + 2 ≤ (4 * t) ^ (2 * c + 1) * (4 * s + 6) := by
  intro c
  induction c with
  | zero => intro _; simpa using h0
  | succ c ih =>
    intro hc
    have hU := ih (Nat.le_of_succ_le hc)
    have hr := hrec c (Nat.lt_of_succ_le hc)
    set B := (4 * t) ^ (2 * c + 1) with hB
    set C := 4 * s + 6 with hC
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hpow : (4 * t) ^ (2 * (c + 1) + 1) = 16 * t ^ 2 * B := by
      rw [hB, show 2 * (c + 1) + 1 = (2 * c + 1) + 2 by ring, pow_add]; ring
    rw [hpow]
    -- U (c+1) ≤ (1 + 4t²) U c + 4t² C ≤ (1 + 4t²) BC + 4t² BC ≤ 16 t² BC
    have hstep : A (c + 1) + 2 ≤ (1 + 4 * t ^ 2) * (A c + 2) + 4 * t ^ 2 * C := by
      nlinarith
    have hmul : (1 + 4 * t ^ 2) * (A c + 2) ≤ (1 + 4 * t ^ 2) * (B * C) :=
      Nat.mul_le_mul_left _ hU
    have hCB : 4 * t ^ 2 * C ≤ 4 * t ^ 2 * (B * C) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left C (by omega))
    have hfin : (1 + 4 * t ^ 2) * (B * C) + 4 * t ^ 2 * (B * C) ≤ 16 * t ^ 2 * B * C := by
      have : 1 + 4 * t ^ 2 + 4 * t ^ 2 ≤ 16 * t ^ 2 := by omega
      calc (1 + 4 * t ^ 2) * (B * C) + 4 * t ^ 2 * (B * C)
          = (1 + 4 * t ^ 2 + 4 * t ^ 2) * (B * C) := by ring
        _ ≤ 16 * t ^ 2 * (B * C) := Nat.mul_le_mul_right _ this
        _ = 16 * t ^ 2 * B * C := by ring
    omega

end MRW20

end Tile



end

-- source: Tile.MRW20.Count.Cone
section

namespace Tile

namespace MRW20

open Finset

section Cone

variable {C : Type*}

variable {a X : ℕ} {E : Finset ℕ} {cls : ℕ → C} {h : ℕ → ℕ}

/-- Every good column has a first occurrence of its class at or before it. -/
theorem exists_firstOccurrence_le {y : ℕ} (hy : GoodColumn a X E y) :
    ∃ z, IsFirstOccurrence a X E cls z ∧ z ≤ y ∧ cls z = cls y := by
  classical
  have hex : ∃ z, a ≤ z ∧ z ∉ E ∧ cls z = cls y := ⟨y, hy.1, hy.2.2, rfl⟩
  let z := Nat.find hex
  have hz : a ≤ z ∧ z ∉ E ∧ cls z = cls y := Nat.find_spec hex
  have hzy : z ≤ y := Nat.find_min' hex ⟨hy.1, hy.2.2, rfl⟩
  refine ⟨z, ⟨⟨hz.1, hzy.trans hy.2.1, hz.2.1⟩, fun w hw hwz hwE hcls => ?_⟩, hzy, hz.2.2⟩
  exact Nat.find_min hex hwz ⟨hw, hwE, hcls.trans hz.2.2⟩

/-- A first occurrence precedes every good column of its class. -/
theorem IsFirstOccurrence.le {z y : ℕ} (hz : IsFirstOccurrence a X E cls z)
    (hy : GoodColumn a X E y) (hcls : cls y = cls z) : z ≤ y :=
  not_lt.1 fun hlt => hz.2 y hy.1 hlt hy.2.2 hcls

/-- Without a class repeat, heights strictly decrease inside a class. -/
theorem height_lt_of_noRepeat (hno : ¬ClassRepeat a X E cls h) {x y : ℕ}
    (hx : GoodColumn a X E x) (hy : GoodColumn a X E y) (hxy : x < y) (hcls : cls x = cls y) :
    h y < h x :=
  not_le.1 fun hle => hno ⟨x, y, hx, hy, hxy, hcls, hle⟩

/-- **Row 45h** (S15).  Without a class repeat, the good columns of the class of a first
occurrence `z` inside `[a, x)` number at most `h z + 1`. -/
theorem card_classColumns_le (hno : ¬ClassRepeat a X E cls h) {z x : ℕ}
    (hz : IsFirstOccurrence a X E cls z) (hx : x ≤ X + 1) [DecidableEq C] :
    ((Ico a x \ E).filter fun y => cls y = cls z).card ≤ h z + 1 := by
  have hgood : ∀ y ∈ (Ico a x \ E).filter (fun y => cls y = cls z),
      GoodColumn a X E y ∧ cls y = cls z := by
    intro y hy
    simp only [mem_filter, mem_sdiff, mem_Ico] at hy
    exact ⟨⟨hy.1.1.1, by omega, hy.1.2⟩, hy.2⟩
  calc ((Ico a x \ E).filter fun y => cls y = cls z).card
      ≤ (range (h z + 1)).card := by
        refine card_le_card_of_injOn h (fun y hy => ?_) (fun y hy y' hy' hyy => ?_)
        · obtain ⟨hyg, hyc⟩ := hgood y hy
          have hzy := hz.le hyg hyc
          rw [mem_coe, mem_range, Nat.lt_succ_iff]
          rcases hzy.lt_or_eq with hlt | rfl
          · exact (height_lt_of_noRepeat hno hz.1 hyg hlt hyc.symm).le
          · exact le_rfl
        · obtain ⟨hyg, hyc⟩ := hgood y (by simpa using hy)
          obtain ⟨hyg', hyc'⟩ := hgood y' (by simpa using hy')
          rcases lt_trichotomy y y' with hlt | heq | hlt
          · exact absurd hyy (height_lt_of_noRepeat hno hyg hyg' hlt (hyc.trans hyc'.symm)).ne'
          · exact heq
          · exact absurd hyy (height_lt_of_noRepeat hno hyg' hyg hlt (hyc'.trans hyc.symm)).ne
    _ = h z + 1 := card_range _

/-- **Rows 45b/45g** (half-open first-occurrence accounting, B17's form).  If every good
column of `[a, x)` has the class of some `zs d`, `d < c`, and each `zs d` is a first
occurrence, then `x ≤ a + s + ∑_{d<c} (h (zs d) + 1)`. -/
theorem column_le_of_cover (hno : ¬ClassRepeat a X E cls h) (s : ℕ) (hE : E.card ≤ s)
    {x c : ℕ} (hx : x ≤ X + 1) (zs : ℕ → ℕ)
    (hzs : ∀ d < c, IsFirstOccurrence a X E cls (zs d))
    (hcov : ∀ y, a ≤ y → y < x → y ∉ E → ∃ d < c, cls y = cls (zs d)) :
    x ≤ a + s + ∑ d ∈ range c, (h (zs d) + 1) := by
  classical
  rcases lt_or_ge x a with hxa | hax
  · omega
  have hsub : Ico a x \ E ⊆ (range c).biUnion fun d =>
      (Ico a x \ E).filter fun y => cls y = cls (zs d) := by
    intro y hy
    have hy' := hy
    simp only [mem_sdiff, mem_Ico] at hy'
    obtain ⟨d, hd, hcls⟩ := hcov y hy'.1.1 hy'.1.2 hy'.2
    exact mem_biUnion.2 ⟨d, mem_range.2 hd, mem_filter.2 ⟨hy, hcls⟩⟩
  have h1 : (Ico a x \ E).card ≤ ∑ d ∈ range c, (h (zs d) + 1) :=
    (card_le_card hsub).trans <| (card_biUnion_le).trans <|
      sum_le_sum fun d hd => card_classColumns_le hno (hzs d (mem_range.1 hd)) hx
  have hcover : Ico a x ⊆ (Ico a x \ E) ∪ E := fun y hy => by
    by_cases hyE : y ∈ E
    · exact mem_union_right _ hyE
    · exact mem_union_left _ (mem_sdiff.2 ⟨hy, hyE⟩)
  have h2 := (card_le_card hcover).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h2
  omega

/-- **Rows 45b–45h** (Theorem 4.6, Case 2 and the split, mrw. 2612–2844; repaired S14, S15,
P2 G3.5).  On the good columns of `[a, X]` (at most `s` exceptional columns, `a ≤ t + s`,
at most `2t` classes), if the last glue column satisfies `K ≤ X + 1` for the printed
constant `K = (4t)^(4t+1)(4s+6)`, then either some class repeats with nondecreasing height
(Lemma 4.5 applies) or some first occurrence is tall (Case 1 applies). -/
theorem cone_count (t s a X : ℕ) (ht : 1 ≤ t) (ha : a ≤ t + s) (E : Finset ℕ)
    (hE : E.card ≤ s) (cls : ℕ → C) (h : ℕ → ℕ) (L : Finset C) (hL : L.card ≤ 2 * t)
    (hcls : ∀ x, GoodColumn a X E x → cls x ∈ L) (hX : theorem46Bound t s ≤ X + 1) :
    ClassRepeat a X E cls h ∨ TallFirstOccurrence t s a X E cls h := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hno, htall⟩ := hcon
  have hcone : ∀ x, IsFirstOccurrence a X E cls x → h x ≤ 4 * t ^ 2 * (x + 4 * s + 6) :=
    fun x hx => not_lt.1 fun hlt => htall ⟨x, hx, hlt⟩
  -- the actual first occurrences, in increasing order (no sentinel)
  set F : Finset ℕ := (Icc a X).filter fun x => IsFirstOccurrence a X E cls x with hF
  set r := F.card with hr
  let emb := F.orderEmbOfFin hr.symm
  let xf : ℕ → ℕ := fun d => if hd : d < r then emb ⟨d, hd⟩ else 0
  have hxf_mem : ∀ d (hd : d < r), xf d = emb ⟨d, hd⟩ := fun d hd => by simp [xf, hd]
  have hmemF : ∀ {z}, z ∈ F ↔ IsFirstOccurrence a X E cls z := by
    intro z
    simp only [hF, mem_filter, mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩
  have hfirst : ∀ d < r, IsFirstOccurrence a X E cls (xf d) := fun d hd => by
    rw [hxf_mem d hd]; exact hmemF.1 (F.orderEmbOfFin_mem hr.symm _)
  -- every first occurrence is some `xf d`
  have hidx : ∀ z, IsFirstOccurrence a X E cls z → ∃ d < r, xf d = z := by
    intro z hz
    have hzF : z ∈ (F : Set ℕ) := hmemF.2 hz
    rw [← F.range_orderEmbOfFin hr.symm] at hzF
    obtain ⟨d, hd⟩ := hzF
    exact ⟨d.1, d.2, by rw [hxf_mem d.1 d.2]; exact hd⟩
  -- first occurrences have distinct classes: `r ≤ 2t`
  have hr2 : r ≤ 2 * t := by
    refine le_trans ?_ hL
    refine card_le_card_of_injOn cls (fun z hz => hcls z (hmemF.1 hz).1) ?_
    intro z hz z' hz' hzz
    have h1 := (hmemF.1 hz).le (hmemF.1 hz').1 hzz.symm
    have h2 := (hmemF.1 hz').le (hmemF.1 hz).1 hzz
    omega
  -- the column of the `c`-th first occurrence is bounded by the running sum
  set A : ℕ → ℕ := fun c => a + s + ∑ d ∈ range c, (h (xf d) + 1) with hA
  have hcol : ∀ c < r, xf c ≤ A c := by
    intro c hc
    refine column_le_of_cover hno s hE (by have := (hfirst c hc).1.2.1; omega) xf
      (fun d hd => hfirst d (by omega)) ?_
    intro y hay hyx hyE
    have hyg : GoodColumn a X E y := ⟨hay, by have := (hfirst c hc).1.2.1; omega, hyE⟩
    obtain ⟨z, hz, hzy, hzc⟩ := exists_firstOccurrence_le (cls := cls) hyg
    obtain ⟨d, hd, rfl⟩ := hidx z hz
    refine ⟨d, ?_, hzc.symm⟩
    have hlt : emb ⟨d, hd⟩ < emb ⟨c, hc⟩ := by
      rw [← hxf_mem d hd, ← hxf_mem c hc]; omega
    exact emb.lt_iff_lt.1 hlt
  -- the recurrence (row 45f) for the running sums
  have hrec : ∀ c < r, A (c + 1) ≤ (1 + 4 * t ^ 2) * A c + 4 * t ^ 2 * (4 * s + 6) + 1 := by
    intro c hc
    have hAc : A (c + 1) = A c + (h (xf c) + 1) := by
      simp only [hA, sum_range_succ]; ring
    have h1 := hcone _ (hfirst c hc)
    have h2 := hcol c hc
    have h3 : 4 * t ^ 2 * (xf c + 4 * s + 6) ≤ 4 * t ^ 2 * (A c + 4 * s + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [hAc]; nlinarith
  have h0 : A 0 + 2 ≤ 4 * t * (4 * s + 6) := by
    simp only [hA, range_zero, sum_empty, add_zero]; nlinarith
  have hbound := spanClass_recurrence_bound t s r ht A h0 hrec r le_rfl
  -- all good columns of `[a, X]` (row 45h)
  have hfinal : X + 1 ≤ A r := by
    refine column_le_of_cover hno s hE le_rfl xf (fun d hd => hfirst d hd) ?_
    intro y hay hyx hyE
    have hyg : GoodColumn a X E y := ⟨hay, by omega, hyE⟩
    obtain ⟨z, hz, -, hzc⟩ := exists_firstOccurrence_le (cls := cls) hyg
    obtain ⟨d, hd, rfl⟩ := hidx z hz
    exact ⟨d, hd, hzc.symm⟩
  have hpow : (4 * t) ^ (2 * r + 1) ≤ (4 * t) ^ (4 * t + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hK : (4 * t) ^ (2 * r + 1) * (4 * s + 6) ≤ theorem46Bound t s :=
    Nat.mul_le_mul_right _ hpow
  omega

end Cone

/-- **Row 45d** (Case 1a, mrw. 2660–2690; P2 G3.3).  From the tall threshold
`h > 4t²(x + 4s + 6)` and the Case 1a threshold `h < 4t(X' + 2) + 3s + 1` the prefix reaches
past `t(x + 3) + 3s`. -/
theorem case1a_reach (t s x h X' : ℕ) (ht : 1 ≤ t)
    (htall : 4 * t ^ 2 * (x + 4 * s + 6) < h) (hshort : h < 4 * t * (X' + 2) + 3 * s + 1) :
    t * (x + 3) + 3 * s < X' := by
  by_contra hcon
  have hcon' : X' ≤ t * (x + 3) + 3 * s := not_lt.1 hcon
  have h1 : 4 * t * X' ≤ 4 * t * (t * (x + 3) + 3 * s) := Nat.mul_le_mul_left _ hcon'
  have h16 : 12 * t + 4 ≤ 16 * t ^ 2 := by nlinarith
  have hS : s * (12 * t + 4) ≤ s * (16 * t ^ 2) := Nat.mul_le_mul_left s h16
  have ht2 : t ≤ t ^ 2 := by nlinarith
  nlinarith

/-- **Row 45d** (Case 1a count, P2 G3.3).  With `a ≤ t + s`, more than `t(x + 1)` good
columns remain in `(a + s, X']`. -/
theorem case1a_count (t s x a X' : ℕ) (ha : a ≤ t + s) (hreach : t * (x + 3) + 3 * s < X') :
    t * (x + 1) + a + s < X' := by
  nlinarith

/-- **Row 45d** (pigeonhole, mrw. 2700–2712).  Among more than `t(x + 1)` columns carrying
labels from a set of at most `t` labels, two columns of one label are at least `x + 1`
apart. -/
theorem exists_far_pair {L : Type*} [DecidableEq L] (t x : ℕ) (G : Finset ℕ)
    (lab : ℕ → L) (T : Finset L) (hT : T.card ≤ t) (hlab : ∀ u ∈ G, lab u ∈ T)
    (hG : t * (x + 1) < G.card) :
    ∃ u ∈ G, ∃ v ∈ G, lab u = lab v ∧ u + (x + 1) ≤ v := by
  classical
  have hmul : T.card * (x + 1) < G.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hT) hG
  have hfib' : ∃ ℓ ∈ T, x + 1 < (G.filter fun u => lab u = ℓ).card := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    have hsub : G ⊆ T.biUnion fun ℓ => G.filter fun u => lab u = ℓ := fun u hu =>
      mem_biUnion.2 ⟨lab u, hlab u hu, mem_filter.2 ⟨hu, rfl⟩⟩
    have := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ ℓ ∈ T, (G.filter fun u => lab u = ℓ).card ≤ ∑ _ℓ ∈ T, (x + 1) := sum_le_sum hno
    rw [sum_const_nat (fun _ _ => rfl)] at h2
    omega
  obtain ⟨ℓ, -, hfib⟩ := hfib'
  set Fb := G.filter fun u => lab u = ℓ with hFb
  have hne : Fb.Nonempty := card_pos.1 (by omega)
  have hsub : Fb ⊆ Icc (Fb.min' hne) (Fb.max' hne) := fun u hu =>
    mem_Icc.2 ⟨Fb.min'_le u hu, Fb.le_max' u hu⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hmin : Fb.min' hne ∈ G ∧ lab (Fb.min' hne) = ℓ := mem_filter.1 (Fb.min'_mem hne)
  have hmax : Fb.max' hne ∈ G ∧ lab (Fb.max' hne) = ℓ := mem_filter.1 (Fb.max'_mem hne)
  exact ⟨_, hmin.1, _, hmax.1, hmin.2.trans hmax.2.symm, by omega⟩

/-- **Row 45e** (Case 1b, mrw. 2728–2734; P2 G3.4).  A span of height
`h ≥ 4t(X' + 2) + 3s + 1` whose rows are `ys ≤ yn` (with `h = yn - ys`), against a seed whose
rows lie in `[m, M]` with `M - m ≤ s - 1`, reaches `D = 2t(X' + 2) + s + 1` rows above the
highest or below the lowest seed row. -/
theorem case1b_extreme (t s X' : ℕ) (m M ys yn : ℤ) (hmM : M - m ≤ s - 1)
    (hlong : (4 * t * (X' + 2) + 3 * s + 1 : ℤ) ≤ yn - ys) :
    M + (2 * t * (X' + 2) + s + 1 : ℤ) ≤ yn ∨ ys ≤ m - (2 * t * (X' + 2) + s + 1 : ℤ) := by
  have h2 : (4 * t * (X' + 2) : ℤ) = 2 * (2 * t * (X' + 2)) := by ring
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  omega

end MRW20

end Tile



end

-- source: Tile.Geometry.Planar.Visibility
section

namespace Tile

namespace Geometry

namespace Planar

theorem stepVector_north : stepVector north = (0, 1) := by
  simp [stepVector, north, Point.ofPosition, Direction.step, AxisSign.coefficient]

theorem stepVector_south : stepVector south = (0, -1) := by
  simp [stepVector, south, Point.ofPosition, Direction.step, AxisSign.coefficient]

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.SeedBounds
section

namespace Tile

namespace Geometry

namespace Planar

open Finset

/-- One grid step changes coordinate `i` by at most one. -/
theorem Adjacent.coord_le {p q : Position 2} (h : Adjacent p q) (i : Fin 2) :
    q i ≤ p i + 1 ∧ p i ≤ q i + 1 := by
  rcases h with ⟨e, rfl⟩
  simp only [Position.translate_apply]
  have h1 : -1 ≤ e.step i ∧ e.step i ≤ 1 := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

/-- Discrete intermediate values: along a walk inside `V` from `a` to `b`, every integer
between the `i`-th coordinates of `a` and `b` is the `i`-th coordinate of a member of `V`. -/
theorem exists_mem_coord_eq_of_reflTransGen (V : Finset (Position 2)) (i : Fin 2)
    {a b : Position 2} (ha : a ∈ V)
    (hab : Relation.ReflTransGen (fun p q => p ∈ V ∧ q ∈ V ∧ Adjacent p q) a b)
    {k : ℤ} (hak : a i ≤ k) (hkb : k ≤ b i) : ∃ v ∈ V, v i = k := by
  revert hkb
  induction hab with
  | refl => intro hkb; exact ⟨a, ha, le_antisymm hak hkb⟩
  | @tail q q' _ hstep ih =>
    intro hkb
    obtain ⟨_, hq', hadj⟩ := hstep
    by_cases hk : k ≤ q i
    · exact ih hk
    · have := (Adjacent.coord_le hadj i).1
      exact ⟨q', hq', by omega⟩

/-- The `i`-th coordinate span of a nonempty connected `V` is at most `|V| − 1`. -/
theorem coord_span_le (V : Finset (Position 2)) (hV : UnitConnected V) (i : Fin 2)
    {a b : Position 2} (ha : a ∈ V) (hb : b ∈ V) : b i - a i ≤ (V.card : ℤ) - 1 := by
  by_cases hle : a i ≤ b i
  · -- every integer of `[a i, b i]` is a coordinate of `V`
    have hsub : Icc (a i) (b i) ⊆ V.image (fun v => v i) := by
      intro k hk
      rw [mem_Icc] at hk
      obtain ⟨v, hv, hvk⟩ :=
        exists_mem_coord_eq_of_reflTransGen V i ha (hV a ha b hb) hk.1 hk.2
      exact mem_image.2 ⟨v, hv, hvk⟩
    have h1 := card_le_card hsub
    have h2 : (V.image (fun v => v i)).card ≤ V.card := card_image_le
    rw [Int.card_Icc] at h1
    omega
  · have : 1 ≤ V.card := card_pos.2 ⟨a, ha⟩
    omega

/-- **B18 (column form).**  For a nonempty finite `V ⊆ ℤ²` connected by unit adjacency and
any collection `O` of horizontal unit segments with both endpoints in `V`, the crossed
half-columns form a finite set of at most `|V| − 1` integers. -/
theorem crossedColumns_card_le (V : Finset (Position 2)) (hne : V.Nonempty)
    (hV : UnitConnected V) (O : Set Segment)
    (hO : ∀ s ∈ O, s.1 ∈ V ∧ s.2 ∈ V) :
    (crossedColumns O).Finite ∧ (crossedColumns O).ncard ≤ V.card - 1 := by
  classical
  obtain ⟨a, haV, hamin⟩ := V.exists_min_image (fun v => v 0) hne
  obtain ⟨b, hbV, hbmax⟩ := V.exists_max_image (fun v => v 0) hne
  have hsub : crossedColumns O ⊆ ↑(Ico (a 0) (b 0)) := by
    rintro c ⟨s, hs, r, -, -, hx⟩
    obtain ⟨h1, h2⟩ := hO s hs
    have m1 := hamin _ h1; have m2 := hamin _ h2
    have M1 := hbmax _ h1; have M2 := hbmax _ h2
    rw [coe_Ico, Set.mem_Ico]
    rcases hx with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  have hfin : (crossedColumns O).Finite := (Ico (a 0) (b 0)).finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have h1 : (crossedColumns O).ncard ≤ (Ico (a 0) (b 0)).card := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have h2 := coord_span_le V hV 0 haV hbV
  rw [Int.card_Ico] at h1
  omega

end Planar

end Geometry

end Tile



end

-- source: Tile.ATAM.System
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Exact local/global normal form for the paper's stable one-tile relation. -/
theorem oneStep_iff_exists_canAttach (S : System d Label)
    (before after : S.State) :
    S.OneStep before after ↔
      ∃ p tile, ∃ h : S.CanAttach before p tile,
        after = S.attachState before p tile h := by
  constructor
  · intro hstep
    rcases hstep with ⟨p, tile, htile, hfree, hafter⟩
    have hstrength :
        S.temperature ≤ attachmentStrength S.glue.interactionLaw before.1 p tile := by
      apply (stable_place_iff_attachmentStrength
        before.2.2.2 before.2.2.1.nonempty hfree).mp
      rw [← hafter]
      exact after.2.2.2
    let hattach : S.CanAttach before p tile := ⟨htile, hfree, hstrength⟩
    refine ⟨p, tile, hattach, ?_⟩
    apply Subtype.ext
    rw [S.attachState_val before p tile hattach]
    exact hafter
  · rintro ⟨p, tile, hattach, rfl⟩
    exact S.canAttach_oneStep before p tile hattach

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.FiniteRun
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PlacementRun

/-- Forget explicit placement labels to recover ordinary finite production. -/
theorem toFiniteProduces (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    S.FiniteProduces before finish := by
  induction run with
  | nil => exact Relation.ReflTransGen.refl
  | @cons before finish placement rest enabled tail ih =>
      exact (Relation.ReflTransGen.single
        (S.canAttach_oneStep before placement.position placement.tile enabled)).trans ih

/-- Append one genuine attachment to an explicit run. -/
theorem snoc (S : System d Label)
    {before middle finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements middle)
    {placement : S.Placement}
    (enabled : S.CanAttach middle placement.position placement.tile)
    (hfinish : finish =
      S.attachState middle placement.position placement.tile enabled) :
    S.PlacementRun before (placements ++ [placement]) finish := by
  subst finish
  induction run with
  | nil =>
      simp only [List.nil_append]
      exact PlacementRun.cons enabled (PlacementRun.nil _)
  | @cons first middle firstPlacement rest firstEnabled tail ih =>
      simp only [List.cons_append]
      exact PlacementRun.cons firstEnabled (ih enabled)

/-- Every ordinary finite production has an explicit chronological placement
list. -/
theorem exists_of_finiteProduces (S : System d Label)
    {before finish : S.State} (run : S.FiniteProduces before finish) :
    ∃ placements : List S.Placement,
      S.PlacementRun before placements finish := by
  change Relation.ReflTransGen S.OneStep before finish at run
  induction run with
  | refl => exact ⟨[], PlacementRun.nil _⟩
  | @tail middle last hprefix step ih =>
      rcases ih with ⟨placements, hplacements⟩
      rcases (S.oneStep_iff_exists_canAttach middle last).mp step with
        ⟨p, tile, enabled, hfinish⟩
      let placement : S.Placement := ⟨p, tile⟩
      exact ⟨placements ++ [placement],
        hplacements.snoc S enabled hfinish⟩

end PlacementRun

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Typed
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

end TypedPath

namespace TypedWord

variable {law : Model.InteractionLaw PortState}

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

theorem head_mem (P : TypedPath d law) : P.head ∈ P.nodes := List.head_mem _

theorem take_subset (P : TypedPath d law) (n : ℕ) (hn : 0 < n) :
    ∀ x ∈ (P.take n hn).nodes, x ∈ P.nodes :=
  fun _ hx => List.mem_of_mem_take hx

end TypedPath

namespace TypedRay

variable {law : Model.InteractionLaw PortState}

end TypedRay

/-- A positive route step changes every coordinate by at most one (child side). -/
theorem PositiveRouteStep.coord_le {law : Model.InteractionLaw PortState}
    {parent child : Node d PortState} (h : PositiveRouteStep law parent child)
    (i : Fin d) : child.1 i ≤ parent.1 i + 1 := by
  rcases h with ⟨e, hpos, _⟩
  have hi := congrFun hpos i
  simp only [Position.translate_apply] at hi
  have hstep : -1 ≤ e.step i := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Anchored
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A nonempty prefix of an anchored path is anchored through the same parent (used for
first-height prefixes, PATH6). -/
theorem Anchored.take {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
    {P : TypedPath d S.glue.interactionLaw} (h : Anchored S α parent P) (n : ℕ)
    (hn : 0 < n) : Anchored S α parent (P.take n hn) where
  parent_occupied := h.parent_occupied
  parent_step := by rw [TypedPath.take_head]; exact h.parent_step
  inventory := fun x hx => h.inventory x (P.take_subset n hn x hx)
  vacant := fun x hx => h.vacant x (P.take_subset n hn x hx)

namespace RayAnchored

variable {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
  {r : TypedRay d S.glue.interactionLaw}

end RayAnchored

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Transport2D
section

namespace Tile

namespace ATAM

namespace Transport2D

open Geometry Paths

namespace LatticeSymmetry

variable {d : ℕ}

variable (g : LatticeSymmetry d)

/-- Differences of image points are linear images of differences. -/
theorem pos_sub_pos (p q : Position d) : g.pos p - g.pos q = g.lin (p - q) := by
  funext i
  simp only [Pi.sub_apply, pos_apply, lin_apply]
  ring

/-- The linear part commutes with natural multiples. -/
theorem lin_nsmul (k : ℕ) (v : Position d) : g.lin (k • v) = k • g.lin v := by
  funext i
  simp only [lin_apply, Pi.smul_apply, nsmul_eq_mul]
  ring

variable {PortState : Type*}

@[simp]
theorem symm_node_node (n : Node d PortState) : g.symm.node (g.node n) = n := by
  simp [node]

@[simp]
theorem node_symm_node (n : Node d PortState) : g.node (g.symm.node n) = n := by
  simp [node]

/-- One directional contribution is invariant. -/
theorem contribution_map (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (p : Position d) (t : TileType d PortState)
    (e : Direction d) :
    contribution law (g.assembly α) (g.pos p) (g.tile t) (g.dir e) =
      contribution law α p t e := by
  unfold contribution
  rw [← g.pos_step e p, assembly_apply_pos]
  cases α (Position.translate e.step p) with
  | none => rfl
  | some u => exact g.bondStrength_tile law t u e

/-- The total attachment strength is invariant (sum reindexed by `dirEquiv`). -/
theorem attachmentStrength_map (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (p : Position d) (t : TileType d PortState) :
    attachmentStrength law (g.assembly α) (g.pos p) (g.tile t) =
      attachmentStrength law α p t := by
  unfold attachmentStrength
  exact (Fintype.sum_equiv g.dirEquiv
    (fun e => contribution law α p t e)
    (fun e => contribution law (g.assembly α) (g.pos p) (g.tile t) e)
    (fun e => (g.contribution_map law α p t e).symm)).symm

theorem vacant_iff (α : RawAssembly d PortState) (p : Position d) :
    Configuration.Vacant (g.assembly α) (g.pos p) ↔ Configuration.Vacant α p := by
  unfold Configuration.Vacant
  rw [assembly_apply_pos]
  simp

/-- The local threshold attachment test is invariant. -/
theorem enabledAt_iff (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (p : Position d) (t : TileType d PortState) :
    EnabledAt temperature law (g.assembly α) (g.pos p) (g.tile t) ↔
      EnabledAt temperature law α p t := by
  unfold EnabledAt
  rw [vacant_iff, attachmentStrength_map]

theorem assembly_place (α : RawAssembly d PortState) (p : Position d)
    (t : TileType d PortState) :
    g.assembly (α.place p t) = (g.assembly α).place (g.pos p) (g.tile t) := by
  funext r
  by_cases hr : r = g.pos p
  · subst r
    simp [assembly, Configuration.place]
  · have hpre : g.symm.pos r ≠ p := by
      intro h
      apply hr
      rw [← h, pos_symm_pos]
    simp [assembly, Configuration.place, hr, hpre]

theorem ncard_support (α : RawAssembly d PortState) :
    (g.assembly α).support.ncard = α.support.ncard := by
  rw [support_assembly]
  exact Set.ncard_image_of_injective _ g.pos_injective

theorem card_tileSet (T : Finset (TileType d PortState)) : (g.tileSet T).card = T.card :=
  Finset.card_map _

variable {Label : Type*} [DecidableEq Label]

/-- **SL4.** `|T|` is unchanged. -/
theorem card_tileSet_system (S : System d Label) :
    (g.system S).tileSet.card = S.tileSet.card :=
  g.card_tileSet S.tileSet

@[simp]
theorem unstate_state (S : System d Label) (α : S.State) : g.unstate S (g.state S α) = α :=
  Subtype.ext (by simp)

@[simp]
theorem state_unstate (S : System d Label) (β : (g.system S).State) :
    g.state S (g.unstate S β) = β :=
  Subtype.ext (by simp)

theorem canAttach_iff (S : System d Label) (α : S.State) (p : Position d)
    (t : TileType d (GluePort Label)) :
    (g.system S).CanAttach (g.state S α) (g.pos p) (g.tile t) ↔ S.CanAttach α p t := by
  change (g.tile t ∈ g.tileSet S.tileSet ∧
      EnabledAt S.temperature S.glue.interactionLaw (g.assembly α.1) (g.pos p) (g.tile t)) ↔
    t ∈ S.tileSet ∧ EnabledAt S.temperature S.glue.interactionLaw α.1 p t
  rw [tile_mem_tileSet_iff, enabledAt_iff]

theorem canAttach_unstate_iff (S : System d Label) (β : (g.system S).State) (p : Position d)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (g.unstate S β) (g.symm.pos p) (g.symm.tile t) ↔
      (g.system S).CanAttach β p t := by
  have h := (g.canAttach_iff S (g.unstate S β) (g.symm.pos p) (g.symm.tile t)).symm
  simpa using h

theorem attachState_map (S : System d Label) (α : S.State) (p : Position d)
    (t : TileType d (GluePort Label)) (h : S.CanAttach α p t) :
    (g.system S).attachState (g.state S α) (g.pos p) (g.tile t)
        ((g.canAttach_iff S α p t).mpr h) =
      g.state S (S.attachState α p t h) := by
  apply Subtype.ext
  simp only [state_val, System.attachState_val]
  exact (g.assembly_place α.1 p t).symm

theorem attachState_unstate (S : System d Label) (β : (g.system S).State) (p : Position d)
    (t : TileType d (GluePort Label)) (h : (g.system S).CanAttach β p t) :
    g.unstate S ((g.system S).attachState β p t h) =
      S.attachState (g.unstate S β) (g.symm.pos p) (g.symm.tile t)
        ((g.canAttach_unstate_iff S β p t).mpr h) := by
  apply Subtype.ext
  simp only [unstate_val, System.attachState_val]
  exact g.symm.assembly_place β.1 p t

theorem placementRun_map (S : System d Label) {α β : S.State} {zs : List S.Placement}
    (run : S.PlacementRun α zs β) :
    (g.system S).PlacementRun (g.state S α) (zs.map (g.placement S)) (g.state S β) := by
  induction run with
  | nil => exact System.PlacementRun.nil _
  | @cons before finish z rest enabled tail ih =>
      let enabled' := (g.canAttach_iff S before z.position z.tile).mpr enabled
      have tail' : (g.system S).PlacementRun
          ((g.system S).attachState (g.state S before) (g.pos z.position) (g.tile z.tile)
            enabled') (rest.map (g.placement S)) (g.state S finish) := by
        rw [g.attachState_map S before z.position z.tile enabled]
        exact ih
      simpa [placement] using System.PlacementRun.cons enabled' tail'

theorem placementRun_unmap (S : System d Label) {α β : (g.system S).State}
    {zs : List (g.system S).Placement} (run : (g.system S).PlacementRun α zs β) :
    S.PlacementRun (g.unstate S α) (zs.map (g.unplacement S)) (g.unstate S β) := by
  induction run with
  | nil => exact System.PlacementRun.nil _
  | @cons before finish z rest enabled tail ih =>
      let enabled' := (g.canAttach_unstate_iff S before z.position z.tile).mpr enabled
      have tail' : S.PlacementRun
          (S.attachState (g.unstate S before) (g.symm.pos z.position) (g.symm.tile z.tile)
            enabled') (rest.map (g.unplacement S)) (g.unstate S finish) := by
        rw [← g.attachState_unstate S before z.position z.tile enabled]
        exact ih
      simpa [unplacement] using System.PlacementRun.cons enabled' tail'

/-- **SL4.** Finite production is exactly invariant. -/
theorem finiteProduces_iff (S : System d Label) (α β : S.State) :
    (g.system S).FiniteProduces (g.state S α) (g.state S β) ↔ S.FiniteProduces α β := by
  constructor
  · intro h
    rcases System.PlacementRun.exists_of_finiteProduces (g.system S) h with ⟨zs, run⟩
    simpa using (g.placementRun_unmap S run).toFiniteProduces S
  · intro h
    rcases System.PlacementRun.exists_of_finiteProduces S h with ⟨zs, run⟩
    exact (g.placementRun_map S run).toFiniteProduces (g.system S)

section Paths

variable {law : Model.InteractionLaw PortState}

/-- One oriented positive bond step is exactly invariant. -/
theorem positiveRouteStep_iff (a b : Node d PortState) :
    PositiveRouteStep law (g.node a) (g.node b) ↔ PositiveRouteStep law a b := by
  refine ⟨fun h => ?_, g.positiveRouteStep_map⟩
  simpa using g.symm.positiveRouteStep_map h

theorem path_length (P : TypedPath d law) : (g.path P).nodes.length = P.nodes.length := by
  simp

theorem path_head (P : TypedPath d law) : (g.path P).head = g.node P.head := by
  simp [TypedPath.head, List.head_map]

theorem path_last (P : TypedPath d law) : (g.path P).last = g.node P.last := by
  simp [TypedPath.last, List.getLast_map]

theorem ray_ext {R Q : TypedRay d law} (h : R.node = Q.node) : R = Q := by
  cases R
  cases Q
  simp only at h
  subst h
  rfl

@[simp]
theorem ray_symm_ray (R : TypedRay d law) : g.ray (g.symm.ray R) = R :=
  ray_ext (by funext n; simp)

/-- A typed conflict is exactly invariant. -/
theorem conflict_iff (α : RawAssembly d PortState) (w : TypedWord d PortState) :
    TypedWord.Conflict (g.assembly α) (w.map g.node) ↔ TypedWord.Conflict α w := by
  constructor
  · rintro ⟨n, hn, t, ht, hne⟩
    rcases List.mem_map.mp hn with ⟨m, hm, rfl⟩
    refine ⟨m, hm, g.symm.tile t, ?_, ?_⟩
    · have h := congrArg (Option.map g.symm.tile) ht
      simpa [assembly, Option.map_map, Function.comp_def] using h
    · intro heq
      apply hne
      simp [← heq]
  · rintro ⟨n, hn, t, ht, hne⟩
    refine ⟨g.node n, List.mem_map.mpr ⟨n, hn, rfl⟩, g.tile t, ?_, ?_⟩
    · simp [ht]
    · intro heq
      exact hne (g.tile_injective heq)

/-- The pump word of an image path is the image of the pump word: the pumping vector is
transported by the linear part (P8-2 Step 8, `f(z + n v) = f(z) + n R v`). -/
theorem path_pumpWord (P : TypedPath d law) (i j : ℕ) (hij : i < j)
    (hj : j < P.nodes.length) :
    (g.path P).pumpWord i j hij (by simpa using hj) =
      fun n => g.node (P.pumpWord i j hij hj n) := by
  funext n
  unfold TypedPath.pumpWord
  by_cases hn : n ≤ i
  · simp [hn]
  · simp only [hn, dif_neg, not_false_eq_true, path_nodes, List.getElem_map]
    simp only [Node.translate, node, TypedPath.pumpVector, path_nodes, List.getElem_map,
      g.pos_translate, g.lin_nsmul, g.pos_sub_pos]

end Paths

section Anchored

/-- **SL4.** Anchoring of a typed path at a legal state is exactly invariant. -/
theorem anchored_iff (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) :
    Anchored (g.system S) (g.state S α) (g.node parent) (g.path P) ↔
      Anchored S α parent P := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mp h.parent_occupied
    · have hs : PositiveRouteStep S.glue.interactionLaw (g.node parent) (g.node P.head) := by
        rw [← path_head]
        exact h.parent_step
      exact (g.positiveRouteStep_iff parent P.head).mp hs
    · intro n hn
      exact (g.tile_mem_tileSet_iff S.tileSet n.2).mp
        (h.inventory (g.node n) (List.mem_map.mpr ⟨n, hn, rfl⟩))
    · intro n hn
      exact (g.vacant_iff α.1 n.1).mp (h.vacant (g.node n) (List.mem_map.mpr ⟨n, hn, rfl⟩))
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mpr h.parent_occupied
    · show PositiveRouteStep S.glue.interactionLaw (g.node parent) (g.path P).head
      rw [path_head]
      exact (g.positiveRouteStep_iff parent P.head).mpr h.parent_step
    · intro n hn
      rcases List.mem_map.mp hn with ⟨m, hm, rfl⟩
      exact (g.tile_mem_tileSet_iff S.tileSet m.2).mpr (h.inventory m hm)
    · intro n hn
      rcases List.mem_map.mp hn with ⟨m, hm, rfl⟩
      exact (g.vacant_iff α.1 m.1).mpr (h.vacant m hm)

/-- **SL4.** Producible (seed-anchored) paths correspond: `P` is anchored at the seed of
`S` through `parent` iff its image is anchored at the seed of the image system through the
image parent. -/
theorem seedAnchored_iff (S : System d Label) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) :
    SeedAnchored (g.system S) (g.node parent) (g.path P) ↔ SeedAnchored S parent P :=
  g.anchored_iff S S.seedState parent P

/-- **SL4.** Anchoring of a typed ray is exactly invariant. -/
theorem rayAnchored_iff (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (R : TypedRay d S.glue.interactionLaw) :
    RayAnchored (g.system S) (g.state S α) (g.node parent) (g.ray R) ↔
      RayAnchored S α parent R := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mp h.parent_occupied
    · exact (g.positiveRouteStep_iff parent (R.node 0)).mp h.parent_step
    · intro n
      exact (g.tile_mem_tileSet_iff S.tileSet _).mp (h.inventory n)
    · intro n
      exact (g.vacant_iff α.1 _).mp (h.vacant n)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mpr h.parent_occupied
    · exact (g.positiveRouteStep_iff parent (R.node 0)).mpr h.parent_step
    · intro n
      exact (g.tile_mem_tileSet_iff S.tileSet _).mpr (h.inventory n)
    · intro n
      exact (g.vacant_iff α.1 _).mpr (h.vacant n)

end Anchored

end LatticeSymmetry

namespace LatticeSymmetry

/-- The only permutations of two coordinates. -/
theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = Equiv.refl _ ∨ σ = Equiv.swap 0 1 := by
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0
  · left
    have h1 : σ 1 = 1 := by
      have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
      rw [h0] at hne
      revert hne
      generalize σ 1 = x
      fin_cases x <;> simp
    ext i
    fin_cases i <;> simp [h0, h1]
  · right
    have h1 : σ 1 = 0 := by
      have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
      rw [h0] at hne
      revert hne
      generalize σ 1 = x
      fin_cases x <;> simp
    ext i
    fin_cases i <;> simp [h0, h1]

open Geometry.Planar

@[simp]
theorem pointVec_ofPosition (p : Position 2) : pointVec (Point.ofPosition p) = p := by
  funext i
  fin_cases i <;> rfl

theorem point_surjective (g : LatticeSymmetry 2) : Function.Surjective g.point := by
  intro x
  refine ⟨Point.ofPosition (g.scale4.symm.pos (pointVec x)), ?_⟩
  simp only [point, pointVec_ofPosition, pos_symm_pos, ofPosition_pointVec]

theorem pointVec_scale4Position (p : Position 2) :
    pointVec (scale4Position p) = fun j => 4 * p j := by
  funext j
  fin_cases j <;> rfl

theorem pointVec_scale4Midpoint (p q : Position 2) :
    pointVec (scale4Midpoint p q) = fun j => 2 * (p j + q j) := by
  funext j
  fin_cases j <;> rfl

theorem scale4Position_pos (g : LatticeSymmetry 2) (p : Position 2) :
    scale4Position (g.pos p) = g.point (scale4Position p) := by
  apply Prod.ext <;> simp only [point_fst, point_snd] <;> rw [pointVec_scale4Position] <;>
    simp only [scale4Position, pos_apply] <;> ring

theorem scale4Midpoint_pos (g : LatticeSymmetry 2) (p q : Position 2) :
    scale4Midpoint (g.pos p) (g.pos q) = g.point (scale4Midpoint p q) := by
  apply Prod.ext <;> simp only [point_fst, point_snd] <;> rw [pointVec_scale4Midpoint] <;>
    simp only [scale4Midpoint, pos_apply] <;> ring

theorem stepVector_dir_fst (g : LatticeSymmetry 2) (e : Direction 2) :
    (stepVector (g.dir e)).1 = (g.sign 0).coefficient * pointVec (stepVector e) (g.perm.symm 0) := by
  show (g.dir e).step 0 = _
  rw [g.dir_step e, show pointVec (stepVector e) = e.step from pointVec_ofPosition e.step]
  rfl

theorem stepVector_dir_snd (g : LatticeSymmetry 2) (e : Direction 2) :
    (stepVector (g.dir e)).2 = (g.sign 1).coefficient * pointVec (stepVector e) (g.perm.symm 1) := by
  show (g.dir e).step 1 = _
  rw [g.dir_step e, show pointVec (stepVector e) = e.step from pointVec_ofPosition e.step]
  rfl

theorem between_affine (s : AxisSign) (t a b x : ℤ) :
    Between (s.coefficient * a + t) (s.coefficient * b + t) (s.coefficient * x + t) ↔
      Between a b x := by
  unfold Between
  cases s <;> simp only [AxisSign.coefficient] <;> constructor <;> intro h <;> omega

theorem ray_coord_affine (s : AxisSign) (t m x k v : ℤ) :
    s.coefficient * x + t = s.coefficient * m + t + k * (s.coefficient * v) ↔
      x = m + k * v := by
  cases s <;> simp only [AxisSign.coefficient] <;> constructor <;> intro h <;> linarith

theorem onSegment_point_iff (g : LatticeSymmetry 2) (a b x : Point) :
    OnSegment (g.point a) (g.point b) (g.point x) ↔ OnSegment a b x := by
  rw [onSegment_iff_between, onSegment_iff_between]
  simp only [point_fst, point_snd, between_affine]
  rcases perm_fin_two g.perm with h | h <;> rw [h]
  · simp
  · simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, pointVec_zero,
      pointVec_one]
    exact and_comm

theorem onOpenRay_point_iff (g : LatticeSymmetry 2) (m : Point) (e : Direction 2)
    (x : Point) : OnOpenRay (g.point m) (g.dir e) (g.point x) ↔ OnOpenRay m e x := by
  unfold OnOpenRay
  simp only [point_fst, point_snd, stepVector_dir_fst, stepVector_dir_snd, ray_coord_affine]
  rcases perm_fin_two g.perm with h | h <;> rw [h]
  · simp
  · simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, pointVec_zero,
      pointVec_one]
    exact exists_congr fun k => and_congr_right fun _ => and_comm

@[simp]
theorem symm_segment_segment {d : ℕ} (g : LatticeSymmetry d) (s : Position d × Position d) :
    g.symm.segment (g.segment s) = s := by
  simp [segment]

theorem visibleFrom_map (g : LatticeSymmetry 2) {O : Set Segment} {e : Direction 2}
    {p q : Position 2} (h : VisibleFrom O e p q) :
    VisibleFrom (g.segment '' O) (g.dir e) (g.pos p) (g.pos q) := by
  rintro s ⟨s₀, hs₀, rfl⟩ x hx hhit
  obtain ⟨y, rfl⟩ := g.point_surjective x
  rw [scale4Midpoint_pos, onOpenRay_point_iff] at hx
  apply h s₀ hs₀ y hx
  unfold SegmentHits at hhit ⊢
  simp only [segment] at hhit
  rwa [scale4Position_pos, scale4Position_pos, onSegment_point_iff] at hhit

/-- **SL4 (visibility).**  `VisibleFrom` is exactly invariant when the bond, the viewing
direction and the obstacle set are transported together by any planar lattice symmetry. -/
theorem visibleFrom_iff (g : LatticeSymmetry 2) (O : Set Segment) (e : Direction 2)
    (p q : Position 2) :
    VisibleFrom (g.segment '' O) (g.dir e) (g.pos p) (g.pos q) ↔ VisibleFrom O e p q := by
  refine ⟨fun h => ?_, g.visibleFrom_map⟩
  have h' := g.symm.visibleFrom_map h
  simpa [Set.image_image] using h'

end LatticeSymmetry

namespace Example

open LatticeSymmetry

end Example

end Transport2D

end ATAM

end Tile



end

-- source: Tile.MRW20.Definitions
section

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **B7 (i), finite target.**  If every typed occurrence of `P` occurs in `Q`, a conflict
with `P` is a conflict with `Q`; the witness state is unchanged. -/
theorem conflict_of_subword {β : Configuration (Position d) (TileType d (GluePort Label))}
    {w w' : TypedWord d (GluePort Label)} (hsub : ∀ n ∈ w, n ∈ w') (hc : Conflict β w) :
    Conflict β w' := by
  rcases hc with ⟨n, hn, t, ht, hne⟩
  exact ⟨n, hsub n hn, t, ht, hne⟩

theorem fragilePath_of_subword (S : System d Label)
    {P Q : TypedPath d S.glue.interactionLaw} (hsub : ∀ n ∈ P.nodes, n ∈ Q.nodes)
    {β : S.State} (hβ : S.FiniteProduces S.seedState β) (hc : Conflict β.1 P.nodes) :
    Conflict β.1 Q.nodes ∧ FragilePath S Q :=
  ⟨conflict_of_subword hsub hc, β, hβ, conflict_of_subword hsub hc⟩

namespace Example

open ATAM.Paths.Example

end Example

end MRW20

end Tile



end

-- source: Tile.MRW20.Visibility
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*}

/-- A nonempty prefix of a producible path is producible. -/
theorem ProduciblePath.take {d : ℕ} [DecidableEq Label] {S : System d Label} {P : TypedPath d S.glue.interactionLaw}
    (hP : ProduciblePath S P) (n : ℕ) (hn : 0 < n) : ProduciblePath S (P.take n hn) := by
  obtain ⟨parent, h⟩ := hP
  exact ⟨parent, h.take n hn⟩

section Accessors

variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}

theorem pathPos_zero (P : TypedPath d law) : pathPos P 0 = P.head.1 := by
  rw [pathPos_eq_getElem P P.nodes_length_pos, P.head_eq_getElem]

end Accessors

section Planar

variable {law : Model.InteractionLaw (GluePort Label)}

theorem gluePoints_west_iff (P : TypedPath 2 law) (a : ℕ) :
    GluePoints P a west ↔ a + 1 < P.nodes.length ∧
      pathPos P (a + 1) 0 = pathPos P a 0 - 1 ∧ pathPos P (a + 1) 1 = pathPos P a 1 := by
  unfold GluePoints
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨h0, h1⟩ => ?_⟩
  · rw [h]; simp [west, Direction.step, AxisSign.coefficient]; ring
  · apply position2_ext
    · rw [h0]; simp [west, Direction.step, AxisSign.coefficient]; ring
    · rw [h1]; simp [west, Direction.step, AxisSign.coefficient]

end Planar

section Obstacles

variable [DecidableEq Label] (S : System 2 Label)

end Obstacles

section Micro

variable (L : LatticePath 2) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 < L.vertices.length)

variable {L hab hb}

variable {d0 d1 : AxisSign}
  {hv0 : VisibleFrom (pathObstacles L) ⟨1, d0⟩ (L.vertexAt a) (L.vertexAt (a + 1))}
  {hv1 : VisibleFrom (pathObstacles L) ⟨1, d1⟩ (L.vertexAt b) (L.vertexAt (b + 1))}
  {hnd : a = b → d0 ≠ d1}

end Micro

section Escape

end Escape

section Lemma23

variable [DecidableEq Label] (S : System 2 Label)

/-- **Row 13 — Lemma 2.3, "respective" version** (mrw. 631–633): if `glue(P_i P_{i+1})`
points west and `x_{P_i} > x_{P_j}`, then `i < j` and `glue(P_j P_{j+1})` points west. -/
theorem lemma23_west (P : TypedPath 2 S.glue.interactionLaw) {i j : ℕ}
    (hlast : GlueVisible S P (P.nodes.length - 2) north)
    (hvi : GlueVisible S P i south) (hvj : GlueVisible S P j south)
    (hwi : GluePoints P i west) (hx : pathPos P j 0 < pathPos P i 0) :
    i < j ∧ GluePoints P j west := by
  have hlen := positionPath_length P
  have hl := hlast.lattice
  rw [show P.nodes.length - 2 + 1 = (positionPath P).vertices.length - 1 by
      have := hlast.1; omega,
    show P.nodes.length - 2 = (positionPath P).vertices.length - 2 by omega] at hl
  have h := (lemma23_lattice (positionPath P) (by rw [hlen]; exact hvi.1)
    (by rw [hlen]; exact hvj.1) hl hvi.lattice hvj.lattice).2
  rw [positionPath_vertexAt P hvi.1, positionPath_vertexAt P (by have := hvi.1; omega),
    positionPath_vertexAt P hvj.1, positionPath_vertexAt P (by have := hvj.1; omega)] at h
  obtain ⟨hij, hj⟩ := h ((gluePoints_west_iff P i).mp hwi).2.1 hx
  refine ⟨hij, (gluePoints_west_iff P j).mpr ⟨hvj.1, hj, ?_⟩⟩
  exact horizontal_of_visible (pathPos_adjacent P hvj.1) (bond_mem P hvj.1) hvj.path

end Lemma23

end MRW20

end Tile



end

-- source: Tile.MRW20.Shield
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

namespace IsShield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end IsShield

section Prefix

variable {law : Model.InteractionLaw (GluePort Label)}

end Prefix

section PrefixSystem

variable {S : System 2 Label}

/-- **Row 17, pump part.**  The pump word of a prefix through `j` is that of the path, so
pumping of the prefix at `(i, j)` is pumping of the path at `(i, j)`. -/
theorem pumpsAt_of_take (P : TypedPath 2 S.glue.interactionLaw) {m : ℕ} (hm : 0 < m)
    {i j : ℕ} (hij : i < j) (hjm : j < (P.take m hm).nodes.length) :
    PumpsAt S (P.take m hm) i j hij hjm →
      PumpsAt S P i j hij (by simp at hjm; omega) := by
  rintro ⟨parent, Q, hQ, hanch⟩
  refine ⟨parent, Q, ?_, hanch⟩
  rw [hQ]
  funext n
  simp only [TypedPath.pumpWord, TypedPath.pumpVector, TypedPath.take_nodes, List.getElem_take]

/-- **Row 17, pump part.**  A pumpable prefix makes the path pumpable. -/
theorem pumpable_of_take (P : TypedPath 2 S.glue.interactionLaw) {m : ℕ} (hm : 0 < m) :
    Pumpable S (P.take m hm) → Pumpable S P := by
  rintro ⟨i, j, hij, hj, hp⟩
  exact ⟨i, j, hij, _, pumpsAt_of_take P hm hij hj hp⟩

/-- **Row 17, fragility part.**  A fragile prefix makes the path fragile (the same finitely
produced witness state, B7 (i)). -/
theorem fragilePath_of_take (P : TypedPath 2 S.glue.interactionLaw) {m : ℕ} (hm : 0 < m) :
    FragilePath S (P.take m hm) → FragilePath S P := by
  rintro ⟨β, hβ, hc⟩
  exact (fragilePath_of_subword S (P.take_subset m hm) hβ hc).2

end PrefixSystem

end MRW20

end Tile



end

-- source: Tile.MRW20.Spans
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*}

section Glue

variable {law : Model.InteractionLaw (GluePort Label)}

theorem bondDir_of_east {P : TypedPath 2 law} {a : ℕ} (h : GluePoints P a east) :
    bondDir P a = east := by
  rw [gluePoints_east_iff] at h
  simp [bondDir, h.2.1]

theorem glueType_of_east {P : TypedPath 2 law} {a : ℕ} (h : GluePoints P a east) :
    glueType P a = (pathNode P a).2 east := by
  rw [glueType, bondDir_of_east h]

theorem glueColumn_of_east {P : TypedPath 2 law} {a : ℕ} (h : GluePoints P a east) :
    glueColumn P a = pathPos P a 0 := by
  rw [gluePoints_east_iff] at h
  simp [glueColumn, h.2.1]

end Glue

section Spans

variable [DecidableEq Label] (S : System 2 Label)

end Spans

section Properties

variable {law : Model.InteractionLaw (GluePort Label)}

theorem spanUp_eq_true_iff (s n : ℕ) : spanUp s n = true ↔ s ≤ n := by
  simp [spanUp]

theorem spanType_of_up {P : TypedPath 2 law} {s n : ℕ} (h : s ≤ n) :
    spanType P s n = glueType P s := by
  rw [spanType, Nat.min_eq_left h]

theorem spanType_of_down {P : TypedPath 2 law} {s n : ℕ} (h : n < s) :
    spanType P s n = glueType P n := by
  rw [spanType, Nat.min_eq_right h.le]

end Properties

section Facts

variable [DecidableEq Label] {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

/-- A glue visible from the south or the north is horizontal (`y_{P_{a+1}} = y_{P_a}`). -/
theorem GlueVisible.horizontal {a : ℕ} {d : AxisSign} (h : GlueVisible S P a ⟨1, d⟩) :
    pathPos P (a + 1) 1 = pathPos P a 1 :=
  horizontal_of_visible (pathPos_adjacent P h.1)
    (pathObstacles_subset S P (bond_mem P h.1)) h.2

theorem IsSpan.horizontal_s {s n : ℕ} (h : IsSpan S P s n) :
    pathPos P (s + 1) 1 = pathPos P s 1 := GlueVisible.horizontal h.1

theorem IsSpan.horizontal_n {s n : ℕ} (h : IsSpan S P s n) :
    pathPos P (n + 1) 1 = pathPos P n 1 := GlueVisible.horizontal h.2.1

/-- The microgrid `y` of the midpoint of a horizontal glue is `4 y_{P_a}`. -/
theorem glueMid_snd_of_horizontal {a : ℕ} (h : pathPos P (a + 1) 1 = pathPos P a 1) :
    (glueMid P a).2 = 4 * pathPos P a 1 := by
  simp only [glueMid, scale4Midpoint, h]; ring

/-- **Row 41.**  The height of a span is nonnegative: the north-visible glue is not below the
south-visible one (else the south ray of `glue s` meets `glue n`). -/
theorem IsSpan.height_nonneg {s n : ℕ} (h : IsSpan S P s n) : 0 ≤ spanHeight P s n := by
  unfold spanHeight
  by_contra hneg
  have hs := h.horizontal_s
  have hn := h.horizontal_n
  refine h.1.2 _ (pathObstacles_subset S P (bond_mem P h.2.1.1)) (glueMid P n) ?_
    (hits_mid (pathPos_adjacent P h.2.1.1))
  refine ⟨4 * (pathPos P s 1 - pathPos P n 1), by omega, ?_, ?_⟩
  · rw [stepVector_south]; simp only [mul_zero, add_zero]
    exact h.2.2.symm
  · rw [stepVector_south]
    have e1 := glueMid_snd_of_horizontal hs
    have e2 := glueMid_snd_of_horizontal hn
    simp only [glueMid] at e1 e2 ⊢
    rw [e1, e2]; ring

end Facts

namespace SpanExample

end SpanExample

end MRW20

end Tile



end

-- source: Tile.MRW20.Sides
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- A shield gives the §4 conclusion through the Lemma 3.1 interface. -/
theorem pumpableOrFragile_of_shield (shieldLemma : ShieldLemmaStatement Label)
    {S : System 2 Label} (htemp : S.TemperatureOne) {P : TypedPath 2 S.glue.interactionLaw}
    (hP : ProduciblePath S P) {i j k : ℕ} (h : IsShield S P i j k) : PumpableOrFragile S P := by
  rcases shieldLemma S htemp P hP i j k h with ⟨p, q, hpq, hq, hp, -⟩ | hf
  · exact Or.inl ⟨p, q, hpq, hq, hp⟩
  · exact Or.inr hf

section Geometry

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The bonds of `P` as obstacles, by index. -/
theorem mem_pathObstacles_iff {P : TypedPath 2 law} {s : Segment} :
    s ∈ pathObstacles (positionPath P) ↔
      ∃ a, a + 1 < P.nodes.length ∧ s = (pathPos P a, pathPos P (a + 1)) := by
  constructor
  · intro hs
    obtain ⟨i, hi, rfl⟩ := (positionPath P).mem_bonds_iff.mp hs
    rw [positionPath_length] at hi
    refine ⟨i, hi, ?_⟩
    rw [pathPos_eq_getElem P (by omega), pathPos_eq_getElem P hi]
    simp [positionPath]
  · rintro ⟨a, ha, rfl⟩
    exact bond_mem P ha

/-- A segment meeting the microgrid line `x = 4c + 2` crosses glue column `c`. -/
theorem hits_column {u v : Position 2} {x : Point} {c : ℤ} (h : SegmentHits (u, v) x)
    (hx : x.1 = 4 * c + 2) : (u 0 ≤ c ∧ c + 1 ≤ v 0) ∨ (v 0 ≤ c ∧ c + 1 ≤ u 0) := by
  have h1 := h.1
  simp only [scale4Position] at h1
  omega

/-- A horizontal segment is met only on its own row. -/
theorem hits_row {u v : Position 2} {x : Point} (h : SegmentHits (u, v) x) (huv : u 1 = v 1) :
    x.2 = 4 * u 1 := by
  have h2 := h.2
  simp only [scale4Position] at h2
  rw [huv] at h2 ⊢
  omega

/-- The last node's position is `pathPos P (|P| - 1)`. -/
theorem last_fst_eq (P : TypedPath 2 law) : P.last.1 = pathPos P (P.nodes.length - 1) := by
  rw [pathPos_eq_getElem P (by have := P.nodes_length_pos; omega)]
  simp [TypedPath.last, List.getLast_eq_getElem]

end Geometry

section LastEast

variable (S : System 2 Label)

variable {S} {P : TypedPath 2 S.glue.interactionLaw}

/-- The last glue points east (mrw. 2556). -/
theorem LastUniqueEast.last_east (h : LastUniqueEast S P) (h2 : 2 ≤ P.nodes.length) :
    GluePoints P (P.nodes.length - 2) east := by
  have hlt := h.2 (P.nodes.length - 2) (by omega)
  rw [last_fst_eq] at hlt
  have hadj := pathPos_adjacent P (a := P.nodes.length - 2) (by omega)
  rw [show P.nodes.length - 2 + 1 = P.nodes.length - 1 by omega] at hadj
  rw [gluePoints_east_iff, show P.nodes.length - 2 + 1 = P.nodes.length - 1 by omega]
  refine ⟨by omega, ?_⟩
  rcases adjacent_coords hadj with h' | h' | h' | h' <;> omega

/-- The last glue is visible from the north and from the south (mrw. 2556–2557): every
obstacle crossing the last glue column has the last tile as an endpoint, and the only such
obstacle is the last bond itself, met only on its own row. -/
theorem LastUniqueEast.last_visible (h : LastUniqueEast S P) (h2 : 2 ≤ P.nodes.length)
    {e : Direction 2} (he : e = north ∨ e = south) :
    GlueVisible S P (P.nodes.length - 2) e := by
  set m := P.nodes.length - 2 with hm
  have hm1 : m + 1 = P.nodes.length - 1 := by omega
  have heast := (gluePoints_east_iff P m).1 (h.last_east h2)
  have hlast : P.last.1 = pathPos P (m + 1) := by rw [last_fst_eq, hm1]
  refine ⟨by omega, ?_⟩
  intro s hs x hx hhit
  -- the ray lies on the microgrid line of the last glue column, off its row
  obtain ⟨k, hk, hx1, hx2⟩ := hx
  have hcol : x.1 = 4 * pathPos P m 0 + 2 := by
    rcases he with rfl | rfl
    · rw [stepVector_north] at hx1; simp only [scale4Midpoint] at hx1; omega
    · rw [stepVector_south] at hx1; simp only [scale4Midpoint] at hx1; omega
  have hrow : x.2 ≠ 4 * pathPos P m 1 := by
    rcases he with rfl | rfl
    · rw [stepVector_north] at hx2; simp only [scale4Midpoint] at hx2; omega
    · rw [stepVector_south] at hx2; simp only [scale4Midpoint] at hx2; omega
  obtain ⟨u, v⟩ := s
  have hc := hits_column hhit hcol
  rcases hs with ((hs | hs) | hs)
  · obtain ⟨a, ha, he'⟩ := mem_pathObstacles_iff.1 hs
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    by_cases ham : a = m
    · subst ham
      exact hrow (hits_row hhit heast.2.2.symm)
    · have h1 := h.2 a ha
      have h1' := h.2 (a + 1) (by omega)
      rw [hlast] at h1 h1'
      omega
  · obtain ⟨-, hu, hv⟩ := hs
    have h1 := h.1 u hu
    have h1' := h.1 v hv
    rw [hlast] at h1 h1'
    omega
  · obtain ⟨hu, -, hv⟩ := hs
    have hu' : u = P.head.1 := hu
    have h1 := h.1 v hv
    have h0 := h.2 0 (by omega)
    rw [pathPos_zero, ← hu', hlast] at h0
    rw [hlast] at h1
    omega

theorem LastUniqueEast.last_visible_north (h : LastUniqueEast S P) (h2 : 2 ≤ P.nodes.length) :
    GlueVisible S P (P.nodes.length - 2) north := h.last_visible h2 (Or.inl rfl)

theorem LastUniqueEast.last_visible_south (h : LastUniqueEast S P) (h2 : 2 ≤ P.nodes.length) :
    GlueVisible S P (P.nodes.length - 2) south := h.last_visible h2 (Or.inr rfl)

end LastEast

end MRW20

end Tile



end

-- source: Tile.MRW20.SideTransport
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D

variable {Label : Type*} [DecidableEq Label]

namespace LatticeTransport

variable (g : LatticeSymmetry 2)

section Positions

variable {law : Model.InteractionLaw (GluePort Label)}

theorem pathNode_path (P : TypedPath 2 law) (a : ℕ) :
    pathNode (g.path P) a = g.node (pathNode P a) := by
  unfold pathNode
  rw [LatticeSymmetry.path_head, LatticeSymmetry.path_nodes, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P.nodes[a]? <;> rfl

theorem pathPos_path (P : TypedPath 2 law) (a : ℕ) :
    pathPos (g.path P) a = g.pos (pathPos P a) := by
  unfold pathPos
  rw [pathNode_path]
  rfl

theorem gluePoints_map {P : TypedPath 2 law} {a : ℕ} {e : Direction 2}
    (h : GluePoints P a e) : GluePoints (g.path P) a (g.dir e) := by
  refine ⟨by rw [LatticeSymmetry.path_length]; exact h.1, ?_⟩
  rw [pathPos_path, pathPos_path, h.2, LatticeSymmetry.pos_step]

/-- The direction of glue `a` is `e` when the glue points in direction `e`. -/
theorem bondDir_of_gluePoints {P : TypedPath 2 law} {a : ℕ} {e : Direction 2}
    (h : GluePoints P a e) : bondDir P a = e := by
  have hc0 : pathPos P (a + 1) 0 = e.step 0 + pathPos P a 0 := by
    rw [h.2, Position.translate_apply]
  have hc1 : pathPos P (a + 1) 1 = e.step 1 + pathPos P a 1 := by
    rw [h.2, Position.translate_apply]
  unfold bondDir
  rcases direction_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east, west, north, south, Direction.step, AxisSign.coefficient] at hc0 hc1 <;>
    simp at hc0 hc1
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The glue type of glue `a` is the side `e` of `P_a` when the glue points in direction `e`. -/
theorem glueType_of_gluePoints {P : TypedPath 2 law} {a : ℕ} {e : Direction 2}
    (h : GluePoints P a e) : glueType P a = (pathNode P a).2 e := by
  rw [glueType, bondDir_of_gluePoints h]

theorem glueType_path {P : TypedPath 2 law} {a : ℕ} {e : Direction 2}
    (h : GluePoints P a e) : glueType (g.path P) a = glueType P a := by
  rw [glueType_of_gluePoints (gluePoints_map g h), glueType_of_gluePoints h, pathNode_path]
  exact LatticeSymmetry.tile_apply_dir g _ e

end Positions

section System

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

/-- `pathPos_path` at the image system's interaction law. -/
theorem pathPos_sys (a : ℕ) :
    pathPos (g.path P : TypedPath 2 (g.system S).glue.interactionLaw) a =
      g.pos (pathPos P a) :=
  pathPos_path g P a

theorem pathNode_sys (a : ℕ) :
    pathNode (g.path P : TypedPath 2 (g.system S).glue.interactionLaw) a =
      g.node (pathNode P a) :=
  pathNode_path g P a

theorem length_sys :
    (g.path P : TypedPath 2 (g.system S).glue.interactionLaw).nodes.length =
      P.nodes.length :=
  LatticeSymmetry.path_length g P

theorem head_sys :
    (g.path P : TypedPath 2 (g.system S).glue.interactionLaw).head.1 = g.pos P.head.1 := by
  have := LatticeSymmetry.path_head g P
  exact congrArg Prod.fst this

theorem glueType_sys {a : ℕ} {e : Direction 2} (h : GluePoints P a e) :
    glueType (g.path P : TypedPath 2 (g.system S).glue.interactionLaw) a = glueType P a :=
  glueType_path g h

/-- The repaired obstacle set of the image is contained in the image of the obstacle set. -/
theorem obstacles_path_subset :
    obstacles (g.system S) (g.path P) ⊆ g.segment '' obstacles S P := by
  have hsupp : (g.system S).seed.support = g.pos '' S.seed.support :=
    g.support_assembly S.seed
  rintro ⟨u, v⟩ ((hs | hs) | hs)
  · obtain ⟨a, ha, he⟩ := mem_pathObstacles_iff.1 hs
    rw [length_sys] at ha
    refine ⟨(pathPos P a, pathPos P (a + 1)), Or.inl (Or.inl (mem_pathObstacles_iff.2
      ⟨a, ha, rfl⟩)), ?_⟩
    rw [he, pathPos_sys, pathPos_sys]; rfl
  · obtain ⟨hadj, hu, hv⟩ := hs
    rw [hsupp] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact ⟨(u', v'), Or.inl (Or.inr ⟨(g.adjacent_pos_iff u' v').1 hadj, hu', hv'⟩), rfl⟩
  · obtain ⟨hu, hadj, hv⟩ := hs
    rw [hsupp] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    have hu' : u = g.pos P.head.1 := by
      rw [← head_sys g]; exact hu
    subst hu'
    exact ⟨(P.head.1, v'), Or.inr ⟨rfl, (g.adjacent_pos_iff _ _).1 hadj, hv'⟩, rfl⟩

/-- Repaired visibility is pushed forward together with the viewing direction. -/
theorem glueVisible_map {a : ℕ} {e : Direction 2} (h : GlueVisible S P a e) :
    GlueVisible (g.system S) (g.path P) a (g.dir e) := by
  refine ⟨by rw [length_sys]; exact h.1, ?_⟩
  rw [pathPos_sys, pathPos_sys]
  exact visibleFrom_mono (obstacles_path_subset g)
    ((LatticeSymmetry.visibleFrom_iff g _ e _ _).2 h.2)

/-- Producibility is pushed forward. -/
theorem producible_map (h : ProduciblePath S P) : ProduciblePath (g.system S) (g.path P) := by
  obtain ⟨parent, hp⟩ := h
  exact ⟨g.node parent, (g.seedAnchored_iff S parent P).2 hp⟩

/-- Fragility of the image path gives fragility of the path. -/
theorem fragilePath_of_map (h : FragilePath (g.system S) (g.path P)) : FragilePath S P := by
  obtain ⟨β, hβ, hc⟩ := h
  refine ⟨g.unstate S β, ?_, ?_⟩
  · rw [← g.finiteProduces_iff S, g.state_unstate S β]
    exact hβ
  · rw [← g.conflict_iff]
    have : (g.state S (g.unstate S β)).1 = β.1 := by rw [g.state_unstate S β]
    rw [show g.assembly (g.unstate S β).1 = (g.state S (g.unstate S β)).1 from rfl, this]
    exact hc

/-- Pumpability of the image path gives pumpability of the path (pump words correspond,
`path_pumpWord`; anchored rays correspond, `rayAnchored_iff`). -/
theorem pumpable_of_map (h : Pumpable (g.system S) (g.path P)) : Pumpable S P := by
  obtain ⟨i, j, hij, hj, parent, Q, hQ, hanch⟩ := h
  have hj' : j < P.nodes.length := by rw [length_sys] at hj; exact hj
  let Q' : TypedRay 2 S.glue.interactionLaw := Q
  have hpw := g.path_pumpWord P i j hij hj'
  refine ⟨i, j, hij, hj', g.symm.node parent, g.symm.ray Q', ?_, ?_⟩
  · funext n
    show g.symm.node (Q.node n) = _
    calc g.symm.node (Q.node n) = g.symm.node ((g.path P).pumpWord i j hij hj n) :=
          congrArg g.symm.node (congrFun hQ n)
      _ = g.symm.node (g.node (P.pumpWord i j hij hj' n)) := congrArg _ (congrFun hpw n)
      _ = _ := g.symm_node_node _
  · refine (g.rayAnchored_iff S S.seedState _ _).1 ?_
    have h1 : g.ray (law := (g.system S).glue.interactionLaw)
        (g.symm.ray (law := S.glue.interactionLaw) Q') = Q :=
      g.ray_symm_ray Q'
    rw [g.node_symm_node, h1]
    exact hanch

/-- The §4 conclusion is pulled back. -/
theorem pumpableOrFragile_of_map (h : PumpableOrFragile (g.system S) (g.path P)) :
    PumpableOrFragile S P :=
  h.imp (pumpable_of_map g) (fragilePath_of_map g)

end System

end LatticeTransport

end MRW20

end Tile



end

-- source: Tile.MRW20.VisibleEast
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths TwoEndedCut

/-- On a two-ended cut, a point strictly east of every cut point has the far-east parity
`ind (d0 = +) + ind (d1 = +)` (walk north to above the core, then G1.7). -/
theorem pointParity_far_east (κ : TwoEndedCut) (e : Point)
    (hx : ∀ p, κ.OnCut p → p.1 < e.1) :
    κ.pointParity e = ind (κ.d0 = .positive) + ind (κ.d1 = .positive) := by
  have hcore : ∀ i ≤ κ.m, κ.OnCut (κ.core.pt i) := fun i hi =>
    ⟨(i : ℤ), κ.cutPt_nat hi⟩
  obtain ⟨B, hBy⟩ : ∃ B : ℤ, ∀ i ≤ κ.m, (κ.core.pt i).2 ≤ B := by
    refine ⟨∑ i ∈ Finset.range (κ.m + 1), |(κ.core.pt i).2|, fun i hi => ?_⟩
    calc (κ.core.pt i).2 ≤ |(κ.core.pt i).2| := le_abs_self _
      _ ≤ _ := Finset.single_le_sum (f := fun i => |(κ.core.pt i).2|)
            (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  obtain ⟨R, hR⟩ : ∃ R : ℕ, B ≤ e.2 + R :=
    ⟨(B - e.2).toNat, by have := Int.self_le_toNat (B - e.2); omega⟩
  have hwalk := κ.pointParity_walk (fun n => (e.1, e.2 + n)) R
    (fun i _ => by unfold UnitStep; dsimp only; push_cast; omega)
    (fun i _ h => by have := hx _ h; dsimp only at this; omega) R le_rfl
  simp only [Nat.cast_zero, add_zero] at hwalk
  have hfar : κ.pointParity (e.1, e.2 + R) =
      ind (κ.d0 = .positive) + ind (κ.d1 = .positive) :=
    κ.g1_7.2.2.1 (e.1, e.2 + R)
      (fun i hi => (hx _ (hcore i hi)).le)
      (fun i hi => by have := hBy i hi; dsimp only; omega)
  calc κ.pointParity e = κ.pointParity (e.1, e.2) := rfl
    _ = κ.pointParity (e.1, e.2 + R) := hwalk.symm
    _ = _ := hfar

/-- Exactly one of two opposite vertical tails points north. -/
theorem ind_opposite_tails : ∀ d0 d1 : AxisSign, d0 ≠ d1 →
    ind (d0 = .positive) + ind (d1 = .positive) = 1 := by
  intro d0 d1 h
  cases d0 <;> cases d1
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

/-- **Row 38, lattice core.**  On a simple lattice path whose last vertex is strictly east of
every other vertex, there are no glues `a ≤ b` with opposite vertical visibility tails
(`d0 ≠ d1`, visibility against the bonds of the path) such that glue `b` points west. -/
theorem west_glue_cut_absurd (L : LatticePath 2) {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 < L.vertices.length) (d0 d1 : AxisSign) (hd : d0 ≠ d1)
    (hv0 : VisibleFrom (pathObstacles L) ⟨1, d0⟩ (L.vertexAt a) (L.vertexAt (a + 1)))
    (hv1 : VisibleFrom (pathObstacles L) ⟨1, d1⟩ (L.vertexAt b) (L.vertexAt (b + 1)))
    (hwest : (L.vertexAt (b + 1)) 0 = (L.vertexAt b) 0 - 1)
    (heast : ∀ c, c + 1 < L.vertices.length →
      (L.vertexAt c) 0 < (L.vertexAt (L.vertices.length - 1)) 0) : False := by
  obtain ⟨M, hM⟩ : ∃ M, L.vertices.length = M + 1 := ⟨L.vertices.length - 1, by omega⟩
  have hlast1 : L.vertices.length - 1 = M := by omega
  rw [hlast1] at heast
  have hL2 : 2 ≤ L.vertices.length := by omega
  -- glue `b` is not the last glue
  have hbM : b + 2 ≤ M := by
    by_contra hcon
    have h1 := heast b (by omega)
    rw [show M = b + 1 by omega] at h1
    omega
  set W := microWalk L with hW
  set κ := glueCut L hab hb d0 d1 hv0 hv1 (fun _ => hd) with hκ
  have Wbond : ∀ t ≤ 4 * M, ∃ s ∈ L.bonds, SegmentHits s (W.pt t) :=
    fun t ht => microWalk_hits L hL2 (by omega)
  have Winj : ∀ t t', t ≤ 4 * M → t' ≤ 4 * M → W.pt t = W.pt t' → t = t' :=
    fun t t' ht ht' h => (e4_micro L).2.2.2 t t' (by omega) (by omega) h
  have hbondB : Adjacent (L.vertexAt b) (L.vertexAt (b + 1)) := L.adjacent_vertexAt hb
  have hyb : (L.vertexAt (b + 1)) 1 = (L.vertexAt b) 1 := by
    rcases adjacent_coords hbondB with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  -- (1) micro points after glue `b` are off the cut
  have off1 : ∀ t, 4 * b + 2 < t → t ≤ 4 * M → ¬κ.OnCut (W.pt t) := by
    intro t ht1 ht2 hon
    rcases glueCut_onCut hon with ⟨t', h1, h2, he⟩ | hr | hr
    · have := Winj t' t (by omega) ht2 he; omega
    · obtain ⟨s, hs, hhit⟩ := Wbond t ht2
      exact hv0 s hs _ hr hhit
    · obtain ⟨s, hs, hhit⟩ := Wbond t ht2
      exact hv1 s hs _ hr hhit
  -- (2) every cut point is strictly west of the last micro point
  have hxle : ∀ c, c ≤ b + 1 → (L.vertexAt c) 0 ≤ (L.vertexAt M) 0 - 1 := by
    intro c hc
    have := heast c (by omega)
    omega
  have hend : W.pt (4 * M) = (4 * (L.vertexAt M) 0, 4 * (L.vertexAt M) 1) := by
    have e := microWalk_glue L (c := M - 1) (by omega) (k := 4) le_rfl
    rw [show 4 * (M - 1) + 4 = 4 * M by omega, show M - 1 + 1 = M by omega] at e
    rw [e]; simp only [segPt]; push_cast; ext <;> simp only <;> ring
  have hcutx : ∀ p, κ.OnCut p → p.1 < (W.pt (4 * M)).1 := by
    intro p hon
    rw [hend]; dsimp only
    rcases glueCut_onCut hon with ⟨t, h1, h2, rfl⟩ | hr | hr
    · obtain ⟨c, k, hk, rfl⟩ : ∃ c k, k < 4 ∧ t = 4 * c + k := ⟨t / 4, t % 4, by omega, by omega⟩
      have hc : c ≤ b := by omega
      rw [microWalk_glue L (c := c) (by omega) (by omega)]
      simp only [segPt]
      have hA := hxle c (by omega)
      have hB := hxle (c + 1) (by omega)
      have hadj := L.adjacent_vertexAt (s := c) (by omega)
      rcases adjacent_coords hadj with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;>
        rw [h0] <;> nlinarith
    · rw [onOpenRay_vert_iff] at hr
      rw [hr.1]; simp only [scale4Midpoint]
      have := hxle a (by omega); have := hxle (a + 1) (by omega); omega
    · rw [onOpenRay_vert_iff] at hr
      rw [hr.1]; simp only [scale4Midpoint]
      have := hxle b (by omega); have := hxle (b + 1) (by omega); omega
  have hfarE := pointParity_far_east κ _ hcutx
  -- (3) the parity of the micro point just after glue `b` is `0`
  obtain ⟨gb, hgb⟩ : ∃ g, g = scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1)) := ⟨_, rfl⟩
  have hgb1 : gb.1 = 4 * (L.vertexAt b) 0 - 2 := by rw [hgb]; simp only [scale4Midpoint]; omega
  have hgb2 : gb.2 = 4 * (L.vertexAt b) 1 := by rw [hgb]; simp only [scale4Midpoint]; omega
  have hq : W.pt (4 * b + 3) = (gb.1 - 1, gb.2) := by
    rw [microWalk_glue L hb (by norm_num)]
    simp only [segPt]
    rw [hgb1, hgb2, hwest, hyb]; push_cast; ext <;> simp only <;> ring
  have hoffq := off1 (4 * b + 3) (by omega) (by omega)
  have hstep := κ.g1_8.1 _ _ (glueCut_endStep (hv0 := hv0) (hv1 := hv1) (hnd := fun _ => hd))
  rw [← hgb] at hstep
  have hd0 : κ.d0 = d0 := rfl
  have hd1 : κ.d1 = d1 := rfl
  have hq0 : κ.pointParity (W.pt (4 * b + 3)) = 0 := by
    rcases (show d1 = .positive ∨ d1 = .negative by cases d1 <;> simp) with hd1p | hd1n
    · have hd0' : d0 = .negative := by
        rw [hd1p] at hd
        cases d0
        · rfl
        · exact absurd rfl hd
      have hlv : κ.leftValue = 0 := κ.g1_7.2.2.2.1 ⟨hd0.trans hd0', hd1.trans hd1p⟩
      rw [hd1p] at hstep
      have hlc : leftCell gb (gb.1, gb.2 + AxisSign.positive.coefficient) = (gb.1 - 1, gb.2) := by
        unfold leftCell
        rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
          if_pos (by dsimp only; exact ⟨rfl, rfl⟩)]
      have hinc : CellIncident (W.pt (4 * b + 3)) (gb.1 - 1, gb.2) := by
        rw [hq]; exact ⟨Or.inl rfl, Or.inl rfl⟩
      rw [← κ.g1_5.2.1 _ hoffq _ hinc, ← hlc, hstep.1, hlv]
    · have hd0' : d0 = .positive := by
        rw [hd1n] at hd
        cases d0
        · exact absurd rfl hd
        · rfl
      have hlv : κ.leftValue = 1 := κ.g1_7.2.2.2.2.1 ⟨hd0.trans hd0', hd1.trans hd1n⟩
      rw [hd1n] at hstep
      have hrc : rightCell gb (gb.1, gb.2 + AxisSign.negative.coefficient) =
          (gb.1 - 1, gb.2 - 1) := by
        unfold rightCell
        have hc : AxisSign.negative.coefficient = -1 := rfl
        rw [hc, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
          if_neg (by dsimp only; omega)]
      have hinc : CellIncident (W.pt (4 * b + 3)) (gb.1 - 1, gb.2 - 1) := by
        rw [hq]; exact ⟨Or.inl rfl, Or.inr rfl⟩
      rw [← κ.g1_5.2.1 _ hoffq _ hinc, ← hrc, hstep.2, hlv]
      decide
  -- (4) the walk after glue `b` keeps its parity up to the end
  have hchain : κ.pointParity (W.pt (4 * M)) = κ.pointParity (W.pt (4 * b + 3)) := by
    have := κ.pointParity_walk (fun n => W.pt (4 * b + 3 + n)) (4 * M - (4 * b + 3))
      (fun i hi => W.pt_unitStep (by unfold MicroPath.len; rw [hW, microWalk_length]; omega))
      (fun i hi => off1 _ (by omega) (by omega)) _ le_rfl
    simp only [add_zero] at this
    rwa [show 4 * b + 3 + (4 * M - (4 * b + 3)) = 4 * M by omega] at this
  rw [hchain, hq0, hd0, hd1, ind_opposite_tails d0 d1 hd] at hfarE
  exact absurd hfarE (by decide)

section Lemma41

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-- A vertically visible glue points east or west. -/
theorem GlueVisible.east_or_west {a : ℕ} {d : AxisSign} (h : GlueVisible S P a ⟨1, d⟩) :
    GluePoints P a east ∨ GluePoints P a west := by
  have hy : pathPos P (a + 1) 1 = pathPos P a 1 :=
    horizontal_of_visible (pathPos_adjacent P h.1)
      (pathObstacles_subset S P (bond_mem P h.1)) h.2
  have hadj := pathPos_adjacent P h.1
  rw [gluePoints_east_iff, gluePoints_west_iff]
  rcases adjacent_coords hadj with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · exact Or.inl ⟨h.1, h0, hy⟩
  · exact Or.inr ⟨h.1, h0, hy⟩
  · omega
  · omega

/-- **Row 38 — Lemma 4.1** (mrw. 2462–2485).  If the last tile of `P` is the unique
easternmost tile of `σ ∪ asm(P)`, then either all glues visible from the north point east
or all glues visible from the south point east.  (Producibility of `P` is not used.) -/
theorem lemma_4_1 (hlast : LastUniqueEast S P) :
    (∀ a, GlueVisible S P a north → GluePoints P a east) ∨
      (∀ a, GlueVisible S P a south → GluePoints P a east) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hn, hs⟩ := hcon
  simp only [not_forall] at hn hs
  obtain ⟨j, hvj, hej⟩ := hn
  obtain ⟨i, hvi, hei⟩ := hs
  have wj := (hvj.east_or_west).resolve_left hej
  have wi := (hvi.east_or_west).resolve_left hei
  have hlen := positionPath_length P
  have heast : ∀ c, c + 1 < (positionPath P).vertices.length →
      ((positionPath P).vertexAt c) 0 <
        ((positionPath P).vertexAt ((positionPath P).vertices.length - 1)) 0 := by
    intro c hc
    rw [hlen] at hc
    rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by rw [hlen]; omega), hlen,
      ← last_fst_eq]
    exact hlast.2 c hc
  rcases Nat.lt_or_ge j i with hji | hij
  · refine west_glue_cut_absurd (positionPath P) hji.le (by rw [hlen]; exact hvi.1)
      .positive .negative (by decide) hvj.lattice hvi.lattice ?_ heast
    have := ((gluePoints_west_iff P i).1 wi).2.1
    rw [positionPath_vertexAt P hvi.1, positionPath_vertexAt P (by have := hvi.1; omega)]
    exact this
  · refine west_glue_cut_absurd (positionPath P) hij (by rw [hlen]; exact hvj.1)
      .negative .positive (by decide) hvi.lattice hvj.lattice ?_ heast
    have := ((gluePoints_west_iff P j).1 wj).2.1
    rw [positionPath_vertexAt P hvj.1, positionPath_vertexAt P (by have := hvj.1; omega)]
    exact this

end Lemma41

end MRW20

end Tile



end

-- source: Tile.MRW20.SpanShield
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-- **Row 44, the shield of Lemma 4.5** (mrw. 2586–2597), up orientation. -/
theorem spans_shield_up (hlast : GlueVisible S P (P.nodes.length - 2) north)
    {s n s' n' : ℕ} (hS : IsSpan S P s n) (hS' : IsSpan S P s' n')
    (he : SpanPointsEast P s n) (he' : SpanPointsEast P s' n')
    (hup' : s' ≤ n') (htype : glueType P s = glueType P s')
    (hx : pathPos P s 0 < pathPos P s' 0) (hh : spanHeight P s n ≤ spanHeight P s' n') :
    IsShield S P s s' n' := by
  have hss' := (lemma23_east S P hlast hS.1 hS'.1 he.1 hx).1
  have es := (gluePoints_east_iff P s).1 he.1
  have es' := (gluePoints_east_iff P s').1 he'.1
  have en := hS.horizontal_n
  have en' := hS'.horizontal_n
  have hcol := hS.2.2
  have hcol' := hS'.2.2
  simp only [glueMid, scale4Midpoint] at hcol hcol'
  unfold spanHeight at hh
  refine
    { lt_ij := hss'
      le_jk := hup'
      lt_len := hS'.2.1.1
      east_i := he.1
      east_j := he'.1
      same_glue := by rw [← glueType_of_east he.1, ← glueType_of_east he'.1, htype]
      vis_i := hS.1
      vis_j := hS'.1
      vis_k := hS'.2.1
      clear := ?_ }
  intro a _ hak x hx' hhit
  obtain ⟨k, hk, hx1, hx2⟩ := hx'
  rw [stepVector_north] at hx1 hx2
  simp only [shieldBase, glueMid, scale4Midpoint, Prod.fst_add, Prod.snd_add, mul_zero,
    add_zero, mul_one] at hx1 hx2
  refine hS.2.1.2 _ (pathObstacles_subset S P (bond_mem P (a := a) (by
    have := hS'.2.1.1; omega))) x ?_ hhit
  refine ⟨k + 4 * ((pathPos P n' 1 - pathPos P s' 1) - (pathPos P n 1 - pathPos P s 1)),
    by omega, ?_, ?_⟩ <;> rw [stepVector_north] <;> simp only [scale4Midpoint] <;> omega

/-- **Row 44 — Lemma 4.5, up orientation** (mrw. 2580–2600).  Two up spans pointing east, of
one type, with `x_{P_s} < x_{P_{s'}}` and nondecreasing height make `P` pumpable or fragile. -/
theorem lemma_4_5_up (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {s n s' n' : ℕ}
    (hS : IsSpan S P s n) (hS' : IsSpan S P s' n')
    (he : SpanPointsEast P s n) (he' : SpanPointsEast P s' n')
    (hup : s ≤ n) (hcls : spanClass P s n = spanClass P s' n')
    (hx : pathPos P s 0 < pathPos P s' 0) (hh : spanHeight P s n ≤ spanHeight P s' n') :
    PumpableOrFragile S P := by
  have h2 : 2 ≤ P.nodes.length := by have := hS.1.1; omega
  have hcls' := hcls
  simp only [spanClass, Prod.mk.injEq] at hcls'
  have hup' : s' ≤ n' := by
    have h1 := hcls'.1
    rw [show spanUp s n = true from (spanUp_eq_true_iff s n).2 hup] at h1
    exact (spanUp_eq_true_iff s' n').1 h1.symm
  have htype : glueType P s = glueType P s' := by
    have := hcls'.2
    rwa [spanType_of_up hup, spanType_of_up hup'] at this
  exact pumpableOrFragile_of_shield shieldLemma htemp hP
    (spans_shield_up (hlast.last_visible_north h2) hS hS' he he' hup' htype hx hh)

@[simp] theorem vflip_pos_zero (p : Position 2) : vflip.pos p 0 = p 0 := by
  simp [vflip, LatticeSymmetry.d4, AxisSign.coefficient]

@[simp] theorem vflip_pos_one (p : Position 2) : vflip.pos p 1 = -p 1 := by
  simp [vflip, LatticeSymmetry.d4, AxisSign.coefficient]

section Flip

open LatticeTransport

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

theorem flip_glueVisible_south {a : ℕ} (h : GlueVisible S P a south) :
    GlueVisible (vflip.system S) (vflip.path P) a north := by
  have := glueVisible_map vflip h
  rwa [vflip_dir_south] at this

theorem flip_glueVisible_north {a : ℕ} (h : GlueVisible S P a north) :
    GlueVisible (vflip.system S) (vflip.path P) a south := by
  have := glueVisible_map vflip h
  rwa [vflip_dir_north] at this

theorem flip_gluePoints_east {a : ℕ} (h : GluePoints P a east) : GluePoints (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a east := by
  have := gluePoints_map vflip h
  rwa [vflip_dir_east] at this

theorem flip_pathPos (a : ℕ) (i : Fin 2) :
    pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a i = if i = 0 then pathPos P a 0 else -pathPos P a 1 := by
  rw [pathPos_sys]
  fin_cases i
  · show vflip.pos (pathPos P a) 0 = pathPos P a 0
    exact vflip_pos_zero _
  · show vflip.pos (pathPos P a) 1 = -pathPos P a 1
    exact vflip_pos_one _

/-- The vertical mirror maps a down span `(s, n)` to the up span `(n, s)`. -/
theorem flip_isSpan {s n : ℕ} (h : IsSpan S P s n) : IsSpan (vflip.system S) (vflip.path P) n s := by
  refine ⟨flip_glueVisible_north h.2.1, flip_glueVisible_south h.1, ?_⟩
  have := h.2.2
  simp only [glueMid, scale4Midpoint] at this ⊢
  rw [flip_pathPos, flip_pathPos, flip_pathPos, flip_pathPos]
  simp only [Fin.isValue, ↓reduceIte]
  omega

theorem flip_lastUniqueEast (h : LastUniqueEast S P) : LastUniqueEast (vflip.system S) (vflip.path P) := by
  have hlast : (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw).last.1 0 = P.last.1 0 := by
    rw [show (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw).last = vflip.node P.last from LatticeSymmetry.path_last vflip P]
    exact vflip_pos_zero _
  refine ⟨fun q hq => ?_, fun a ha => ?_⟩
  · rw [show (vflip.system S).seed.support = vflip.pos '' S.seed.support from
      vflip.support_assembly S.seed] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    rw [hlast, vflip_pos_zero]
    exact h.1 q0 hq0
  · rw [length_sys] at ha
    rw [hlast, pathPos_sys, vflip_pos_zero]
    exact h.2 a ha

/-- **Row 44 — Lemma 4.5** (mrw. 2580–2600; S12).  Two spans `S = (s, n)`, `S' = (s', n')`
of `P`, both pointing east, of the same orientation and type (`spanClass`), with
`x_{P_s} < x_{P_{s'}}` and `height(S) ≤ height(S')`, make `P` pumpable or fragile. -/
theorem lemma_4_5 (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {s n s' n' : ℕ}
    (hS : IsSpan S P s n) (hS' : IsSpan S P s' n')
    (he : SpanPointsEast P s n) (he' : SpanPointsEast P s' n')
    (hcls : spanClass P s n = spanClass P s' n')
    (hx : pathPos P s 0 < pathPos P s' 0) (hh : spanHeight P s n ≤ spanHeight P s' n') :
    PumpableOrFragile S P := by
  by_cases hup : s ≤ n
  · exact lemma_4_5_up shieldLemma htemp hP hlast hS hS' he he' hup hcls hx hh
  have hdown : n < s := not_le.1 hup
  have hcls' := hcls
  simp only [spanClass, Prod.mk.injEq] at hcls'
  have hdown' : n' < s' := by
    have h1 := hcls'.1
    rw [show spanUp s n = false by simp [spanUp, hup]] at h1
    exact not_le.1 fun hle => by simp [spanUp, hle] at h1
  have htype : glueType P n = glueType P n' := by
    have := hcls'.2
    rwa [spanType_of_down hdown, spanType_of_down hdown'] at this
  -- column facts: on an east span both glues sit at the same `x`
  have hcolx : ∀ {a b : ℕ}, IsSpan S P a b → SpanPointsEast P a b →
      pathPos P b 0 = pathPos P a 0 := by
    intro a b hab heab
    have h1 := (gluePoints_east_iff P a).1 heab.1
    have h2 := (gluePoints_east_iff P b).1 heab.2
    have := hab.2.2
    simp only [glueMid, scale4Midpoint] at this
    omega
  apply pumpableOrFragile_of_map vflip
  refine lemma_4_5_up shieldLemma htemp (producible_map vflip hP) (flip_lastUniqueEast hlast)
    (flip_isSpan hS) (flip_isSpan hS') ⟨flip_gluePoints_east he.2, flip_gluePoints_east he.1⟩
    ⟨flip_gluePoints_east he'.2, flip_gluePoints_east he'.1⟩ hdown.le ?_ ?_ ?_
  · simp only [spanClass, spanUp, spanType, Prod.mk.injEq]
    refine ⟨by simp [hdown.le, hdown'.le], ?_⟩
    rw [Nat.min_eq_left hdown.le, Nat.min_eq_left hdown'.le,
      glueType_sys vflip he.2, glueType_sys vflip he'.2]
    exact htype
  · rw [flip_pathPos, flip_pathPos]
    simp only [Fin.isValue, ↓reduceIte]
    rw [hcolx hS he, hcolx hS' he']
    exact hx
  · unfold spanHeight at hh ⊢
    rw [flip_pathPos, flip_pathPos, flip_pathPos, flip_pathPos]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    omega

end Flip

end MRW20

end Tile



end

-- source: Tile.MRW20.WestGlues
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-- Two south-visible glues on one glue column are the same glue. -/
theorem south_column_ne {i j : ℕ} (hi : GlueVisible S P i south) (hj : GlueVisible S P j south)
    (hcol : (glueMid P i).1 = (glueMid P j).1) : i = j := by
  have col := south_visible_column_ne (positionPath P) (a := i) (b := j)
    (by rw [positionPath_length]; exact hi.1) (by rw [positionPath_length]; exact hj.1)
    hi.lattice hj.lattice
  rw [positionPath_vertexAt P (by have := hi.1; omega), positionPath_vertexAt P hi.1,
    positionPath_vertexAt P (by have := hj.1; omega), positionPath_vertexAt P hj.1] at col
  exact col hcol

/-- **Row 39 (mrw. 2493–2497).**  For south-visible west glues `i < j`,
`x_{P_j} < x_{P_i}`. -/
theorem west_order (hlast : GlueVisible S P (P.nodes.length - 2) north) {i j : ℕ} (hij : i < j)
    (hi : GlueVisible S P i south) (hj : GlueVisible S P j south)
    (wi : GluePoints P i west) (wj : GluePoints P j west) :
    pathPos P j 0 < pathPos P i 0 := by
  rcases lt_trichotomy (pathPos P j 0) (pathPos P i 0) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have h1 := (gluePoints_west_iff P i).1 wi
    have h2 := (gluePoints_west_iff P j).1 wj
    have := south_column_ne hi hj (by simp only [glueMid, scale4Midpoint]; omega)
    omega
  · exfalso
    have := (lemma23_west S P hlast hj hi wj hgt).1
    omega

@[simp] theorem hflip_pos_zero (p : Position 2) : hflip.pos p 0 = -p 0 := by
  simp [hflip, LatticeSymmetry.d4, AxisSign.coefficient]

@[simp] theorem hflip_pos_one (p : Position 2) : hflip.pos p 1 = p 1 := by
  simp [hflip, LatticeSymmetry.d4, AxisSign.coefficient]

theorem hflip_pathPos (a : ℕ) (i : Fin 2) :
    pathPos (hflip.path P : TypedPath 2 (hflip.system S).glue.interactionLaw) a i =
      if i = 0 then -pathPos P a 0 else pathPos P a 1 := by
  rw [pathPos_sys]
  fin_cases i
  · show hflip.pos (pathPos P a) 0 = -pathPos P a 0
    exact hflip_pos_zero _
  · show hflip.pos (pathPos P a) 1 = pathPos P a 1
    exact hflip_pos_one _

/-- **Row 39, the shield of the mirrored path** (mrw. 2499–2510). -/
theorem west_shield (hlast : LastUniqueEast S P) {i j : ℕ} (hij : i < j)
    (hi : GlueVisible S P i south) (hj : GlueVisible S P j south)
    (wi : GluePoints P i west) (wj : GluePoints P j west)
    (htile : (pathNode P i).2 = (pathNode P j).2) :
    IsShield (hflip.system S) (hflip.path P) i j (P.nodes.length - 2) := by
  have h2 : 2 ≤ P.nodes.length := by have := hj.1; omega
  have hk := hlast.last_visible_north h2
  have hxj := west_order hk hij hi hj wi wj
  have hke := (gluePoints_east_iff P (P.nodes.length - 2)).1 (hlast.last_east h2)
  have hle : ∀ a, a < P.nodes.length → pathPos P a 0 ≤ pathPos P (P.nodes.length - 1) 0 := by
    intro a ha
    by_cases ha' : a + 1 < P.nodes.length
    · have := hlast.2 a ha'
      rw [last_fst_eq] at this
      omega
    · rw [show a = P.nodes.length - 1 by omega]
  have hsucc : P.nodes.length - 2 + 1 = P.nodes.length - 1 := by omega
  refine
    { lt_ij := hij
      le_jk := by have := hj.1; omega
      lt_len := by rw [length_sys]; omega
      east_i := by have := gluePoints_map hflip wi; rwa [hflip_dir_west] at this
      east_j := by have := gluePoints_map hflip wj; rwa [hflip_dir_west] at this
      same_glue := ?_
      vis_i := by have := glueVisible_map hflip hi; rwa [hflip_dir_south] at this
      vis_j := by have := glueVisible_map hflip hj; rwa [hflip_dir_south] at this
      vis_k := by
        have := glueVisible_map hflip hk
        rw [hflip_dir_north] at this
        convert this using 2
      clear := ?_ }
  · have e1 : (pathNode (hflip.path P : TypedPath 2 (hflip.system S).glue.interactionLaw) i).2
        east = (pathNode P i).2 west := by
      rw [pathNode_sys, ← hflip_dir_west]
      exact LatticeSymmetry.tile_apply_dir hflip _ west
    have e2 : (pathNode (hflip.path P : TypedPath 2 (hflip.system S).glue.interactionLaw) j).2
        east = (pathNode P j).2 west := by
      rw [pathNode_sys, ← hflip_dir_west]
      exact LatticeSymmetry.tile_apply_dir hflip _ west
    rw [e1, e2, htile]
  · intro a _ hak x hx hhit
    obtain ⟨k, hk0, hx1, -⟩ := hx
    rw [stepVector_north] at hx1
    simp only [shieldBase, glueMid, scale4Midpoint, Prod.fst_add, mul_zero, add_zero] at hx1
    rw [hflip_pathPos, hflip_pathPos, hflip_pathPos, hflip_pathPos] at hx1
    simp only [Fin.isValue, ↓reduceIte] at hx1
    rw [hsucc] at hx1
    have hsegx := hhit.1
    simp only [scale4Position] at hsegx
    rw [hflip_pathPos, hflip_pathPos] at hsegx
    simp only [Fin.isValue, ↓reduceIte] at hsegx
    have ha1 := hle a (by omega)
    have ha2 := hle (a + 1) (by omega)
    have hk1 : pathPos P (P.nodes.length - 1) 0 = pathPos P (P.nodes.length - 2) 0 + 1 := by
      rw [← hsucc]; exact hke.2.1
    omega

/-- **Row 39 — Lemma 4.2** (mrw. 2488–2510, S06: `|T| + 1`).  If the last tile of `P` is the
unique easternmost tile of `σ ∪ asm(P)` and at least `|T| + 1` glues of `P` are visible from
the south and point west, then `P` is pumpable or fragile. -/
theorem lemma_4_2 (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) (W : Finset ℕ)
    (hW : S.tileSet.card + 1 ≤ W.card)
    (hWv : ∀ a ∈ W, GlueVisible S P a south ∧ GluePoints P a west) :
    PumpableOrFragile S P := by
  classical
  obtain ⟨parent, hanch⟩ := hP
  have hmem : ∀ a ∈ W, (pathNode P a).2 ∈ S.tileSet := by
    intro a ha
    have hlen := (hWv a ha).1.1
    apply hanch.inventory
    rw [pathNode_eq_getElem P (by omega)]
    exact List.getElem_mem _
  -- pigeonhole over tile types
  have hcoll : ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ (pathNode P i).2 = (pathNode P j).2 := by
    by_contra hno
    push_neg at hno
    have := Finset.card_le_card_of_injOn (fun a => (pathNode P a).2) (fun a ha => hmem a ha)
      (fun a ha b hb hab => by
        by_contra hne
        exact hno a ha b hb hne hab)
    omega
  obtain ⟨i, hiW, j, hjW, hne, htile⟩ := hcoll
  have key : ∀ i j, i ∈ W → j ∈ W → i < j → (pathNode P i).2 = (pathNode P j).2 →
      PumpableOrFragile S P := by
    intro i j hiW hjW hij ht
    apply pumpableOrFragile_of_map hflip
    exact pumpableOrFragile_of_shield (S := hflip.system S) shieldLemma htemp
      (producible_map hflip ⟨parent, hanch⟩)
      (west_shield hlast hij (hWv i hiW).1 (hWv j hjW).1 (hWv i hiW).2 (hWv j hjW).2 ht)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j hiW hjW h htile
  · exact key j i hjW hiW h htile.symm

end MRW20

end Tile



end

-- source: Tile.MRW20.EastSpans
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

section Defs

variable {Label : Type*} [DecidableEq Label]

end Defs

/-- An adjacent pair on opposite sides of glue column `c` is a horizontal segment at `c`. -/
theorem horizontalAt_of_cross {u v : Position 2} (hadj : Adjacent u v) {c : ℤ}
    (h : (u 0 ≤ c ∧ c + 1 ≤ v 0) ∨ (v 0 ≤ c ∧ c + 1 ≤ u 0)) :
    HorizontalAt (u, v) c (u 1) := by
  show u 1 = u 1 ∧ v 1 = u 1 ∧ ((u 0 = c ∧ v 0 = c + 1) ∨ (u 0 = c + 1 ∧ v 0 = c))
  rcases adjacent_coords hadj with h' | h' | h' | h' <;> omega

/-- A grid walk from `x` to `y` crosses every glue column `c` with `x_0 ≤ c < y_0`. -/
theorem walk_crosses {V : Set (Position 2)} {x y : Position 2}
    (h : Relation.ReflTransGen (RestrictedEdge Adjacent V) x y) {c : ℤ} (hx : x 0 ≤ c)
    (hy : c < y 0) : ∃ u v, u ∈ V ∧ v ∈ V ∧ Adjacent u v ∧ HorizontalAt (u, v) c (u 1) := by
  revert hy
  induction h with
  | refl => intro hy; omega
  | @tail b z _ hbz ih =>
    intro hy
    by_cases hb : c < b 0
    · exact ih hb
    · exact ⟨b, z, hbz.1, hbz.2.1, hbz.2.2,
        horizontalAt_of_cross hbz.2.2 (Or.inl ⟨by omega, by omega⟩)⟩

section Path

variable {Label : Type*} [DecidableEq Label] {law : Model.InteractionLaw (GluePort Label)}

/-- A path crosses every glue column between two of its tiles (west to east). -/
theorem path_crosses (P : TypedPath 2 law) {c : ℤ} : ∀ n a, a + n < P.nodes.length →
    pathPos P a 0 ≤ c → c < pathPos P (a + n) 0 →
    ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1) := by
  intro n
  induction n with
  | zero => intro a _ h1 h2; simp only [Nat.add_zero] at h2; omega
  | succ n ih =>
    intro a ha h1 h2
    by_cases hb : pathPos P (a + 1) 0 ≤ c
    · exact ih (a + 1) (by omega) hb (by rw [show a + 1 + n = a + (n + 1) by omega]; exact h2)
    · exact ⟨a, by omega,
        horizontalAt_of_cross (pathPos_adjacent P (by omega)) (Or.inl ⟨h1, by omega⟩)⟩

end Path

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

theorem parent_mem_seed {parent : Node 2 (GluePort Label)} (hanch : SeedAnchored S parent P) :
    parent.1 ∈ S.seed.support := by
  have h := hanch.parent_occupied
  change S.seed parent.1 ≠ none
  change S.seed parent.1 = some parent.2 at h
  rw [h]
  exact Option.some_ne_none _

theorem head_adjacent_parent {parent : Node 2 (GluePort Label)}
    (hanch : SeedAnchored S parent P) : Adjacent P.head.1 parent.1 := by
  obtain ⟨e, hpos, -⟩ := hanch.parent_step
  exact ⟨e, hpos.symm⟩

/-- **Row 42, `|E| ≤ |σ|`** (P2 G3.1).  The seed together with `P_0` is grid-connected (seed
`IsAssembly`, the parent bond), has at most `|σ| + 1` cells, and every exceptional segment has
both endpoints in it. -/
theorem exceptionalColumns_card (hP : ProduciblePath S P) :
    (exceptionalColumns S P).Finite ∧
      (exceptionalColumns S P).ncard ≤ S.seed.support.ncard := by
  classical
  obtain ⟨parent, hanch⟩ := hP
  set V0 := S.seed_finite.toFinset with hV0
  have hmem : ∀ x, x ∈ V0 ↔ x ∈ S.seed.support := fun x => Set.Finite.mem_toFinset _
  have hpar := parent_mem_seed hanch
  have hadj := head_adjacent_parent hanch
  set V := insert P.head.1 V0 with hV
  have hseed : ∀ x ∈ S.seed.support, ∀ y ∈ S.seed.support,
      Relation.ReflTransGen (fun p q => p ∈ V ∧ q ∈ V ∧ Adjacent p q) x y := by
    intro x hx y hy
    have h := S.seed_isAssembly.connected hx hy
    clear hy
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      exact ih.tail ⟨Finset.mem_insert_of_mem ((hmem _).mpr hab.1),
        Finset.mem_insert_of_mem ((hmem _).mpr hab.2.1), hab.2.2⟩
  have hhp : P.head.1 ∈ V := Finset.mem_insert_self _ _
  have hpV : parent.1 ∈ V := Finset.mem_insert_of_mem ((hmem _).mpr hpar)
  have hconn : UnitConnected V := by
    intro x hx y hy
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head ⟨hhp, hpV, hadj⟩ (hseed _ hpar _ ((hmem _).1 hy))
    · exact (hseed _ ((hmem _).1 hx) _ hpar).tail ⟨hpV, hhp, hadj.symm⟩
    · exact hseed _ ((hmem _).1 hx) _ ((hmem _).1 hy)
  have hO : ∀ s ∈ seedObstacles S ∪ anchorObstacles S P, s.1 ∈ V ∧ s.2 ∈ V := by
    rintro s (hs | hs)
    · exact ⟨Finset.mem_insert_of_mem ((hmem _).mpr hs.2.1),
        Finset.mem_insert_of_mem ((hmem _).mpr hs.2.2)⟩
    · exact ⟨by rw [hs.1]; exact hhp, Finset.mem_insert_of_mem ((hmem _).mpr hs.2.2)⟩
  obtain ⟨hfin, hcard⟩ := crossedColumns_card_le V ⟨_, hhp⟩ hconn _ hO
  refine ⟨hfin, ?_⟩
  have h1 : V.card ≤ V0.card + 1 := Finset.card_insert_le _ _
  have h2 : S.seed.support.ncard = V0.card := Set.ncard_eq_toFinset_card S.seed.support S.seed_finite
  unfold exceptionalColumns
  omega

/-- **Row 42, no empty column** (P2 G3.1).  Every glue column `c` outside `E` between a tile
`q` of `σ ∪ asm(P)` and the last tile is crossed by a bond of `P`. -/
theorem crossed_of_not_exceptional (hP : ProduciblePath S P) {q : Position 2}
    (hq : q ∈ S.seed.support ∨ ∃ a, a < P.nodes.length ∧ pathPos P a = q) {c : ℤ}
    (hqc : q 0 ≤ c) (hcl : c < P.last.1 0) (hcE : c ∉ exceptionalColumns S P) :
    ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1) := by
  have hlen := P.nodes_length_pos
  have hlast := last_fst_eq P
  have hpath : ∀ a, a < P.nodes.length → pathPos P a 0 ≤ c → ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1) := by
    intro a ha h1
    refine path_crosses P (P.nodes.length - 1 - a) a (by omega) h1 ?_
    rw [show a + (P.nodes.length - 1 - a) = P.nodes.length - 1 by omega, ← hlast]
    exact hcl
  rcases hq with hq | ⟨a, ha, rfl⟩
  · obtain ⟨parent, hanch⟩ := hP
    have hpar := parent_mem_seed hanch
    have hadj := head_adjacent_parent hanch
    by_cases h1 : c < parent.1 0
    · exfalso
      obtain ⟨u, v, hu, hv, huv, hh⟩ := walk_crosses (S.seed_isAssembly.connected hq hpar) hqc h1
      exact hcE ⟨(u, v), Or.inl ⟨huv, hu, hv⟩, u 1, hh⟩
    · by_cases h2 : c < P.head.1 0
      · exfalso
        exact hcE ⟨(P.head.1, parent.1), Or.inr ⟨rfl, hadj, hpar⟩, P.head.1 1,
          horizontalAt_of_cross hadj (Or.inr ⟨by omega, by omega⟩)⟩
      · exact hpath 0 hlen (by rw [pathPos_zero]; omega)
  · exact hpath a ha hqc

theorem glueColumn_of_horizontalAt {b : ℕ} {c : ℤ}
    (h : HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) :
    glueColumn P b = c := by
  simp only [HorizontalAt] at h
  rcases h with ⟨-, -, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · rw [glueColumn, h0, h1]; exact min_eq_left (by omega)
  · rw [glueColumn, h0, h1]; exact min_eq_right (by omega)

/-- **Row 42, lowest crossing** (P2 G3.1).  On a glue column outside `E` crossed by `P`, the
lowest crossing bond is visible from the south under `O(P,σ)`. -/
theorem exists_south_visible_on_column {c : ℤ} (hcE : c ∉ exceptionalColumns S P)
    (hb : ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) :
    ∃ b, GlueVisible S P b south ∧ glueColumn P b = c := by
  classical
  set F := (Finset.range P.nodes.length).filter (fun b => b + 1 < P.nodes.length ∧
    HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) with hF
  have hne : F.Nonempty := by
    obtain ⟨b, hb1, hb2⟩ := hb
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hb1, hb2⟩⟩
  obtain ⟨b, hbF, hmin⟩ := F.exists_min_image (fun b => pathPos P b 1) hne
  obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hbF
  refine ⟨b, ⟨hb1, ?_⟩, glueColumn_of_horizontalAt hb2⟩
  have hb2' := hb2
  simp only [HorizontalAt] at hb2'
  intro s hs x hx hhit
  obtain ⟨k, hk, hx1, hx2⟩ := hx
  rw [stepVector_south] at hx1 hx2
  simp only [scale4Midpoint] at hx1 hx2
  have hcol : x.1 = 4 * c + 2 := by omega
  have hy : x.2 < 4 * pathPos P b 1 := by omega
  obtain ⟨u, v⟩ := s
  have hc := hits_column hhit hcol
  rcases hs with ((hs | hs) | hs)
  · obtain ⟨a, ha, he⟩ := mem_pathObstacles_iff.1 hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hh := horizontalAt_of_cross (pathPos_adjacent P ha) hc
    have haF : a ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ha, hh⟩
    have hm := hmin a haF
    simp only [HorizontalAt] at hh
    have hrow := hits_row hhit hh.2.1.symm
    omega
  · exact hcE ⟨(u, v), Or.inl hs, u 1, horizontalAt_of_cross hs.1 hc⟩
  · exact hcE ⟨(u, v), Or.inr hs, u 1, horizontalAt_of_cross hs.2.1 hc⟩

/-- **Row 42, highest crossing** (P2 G3.1): visible from the north. -/
theorem exists_north_visible_on_column {c : ℤ} (hcE : c ∉ exceptionalColumns S P)
    (hb : ∃ b, b + 1 < P.nodes.length ∧
      HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) :
    ∃ b, GlueVisible S P b north ∧ glueColumn P b = c := by
  classical
  set F := (Finset.range P.nodes.length).filter (fun b => b + 1 < P.nodes.length ∧
    HorizontalAt (pathPos P b, pathPos P (b + 1)) c (pathPos P b 1)) with hF
  have hne : F.Nonempty := by
    obtain ⟨b, hb1, hb2⟩ := hb
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hb1, hb2⟩⟩
  obtain ⟨b, hbF, hmax⟩ := F.exists_max_image (fun b => pathPos P b 1) hne
  obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hbF
  refine ⟨b, ⟨hb1, ?_⟩, glueColumn_of_horizontalAt hb2⟩
  have hb2' := hb2
  simp only [HorizontalAt] at hb2'
  intro s hs x hx hhit
  obtain ⟨k, hk, hx1, hx2⟩ := hx
  rw [stepVector_north] at hx1 hx2
  simp only [scale4Midpoint] at hx1 hx2
  have hcol : x.1 = 4 * c + 2 := by omega
  have hy : 4 * pathPos P b 1 < x.2 := by omega
  obtain ⟨u, v⟩ := s
  have hc := hits_column hhit hcol
  rcases hs with ((hs | hs) | hs)
  · obtain ⟨a, ha, he⟩ := mem_pathObstacles_iff.1 hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hh := horizontalAt_of_cross (pathPos_adjacent P ha) hc
    have haF : a ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ha, hh⟩
    have hm := hmax a haF
    simp only [HorizontalAt] at hh
    have hrow := hits_row hhit hh.2.1.symm
    omega
  · exact hcE ⟨(u, v), Or.inl hs, u 1, horizontalAt_of_cross hs.1 hc⟩
  · exact hcE ⟨(u, v), Or.inr hs, u 1, horizontalAt_of_cross hs.2.1 hc⟩

theorem flip_gluePoints_west {a : ℕ} (h : GluePoints P a west) :
    GluePoints (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a west := by
  have := gluePoints_map vflip h
  rwa [show vflip.dir west = west from rfl] at this

theorem gluePoints_east_of_flip {a : ℕ}
    (h : GluePoints (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a east) :
    GluePoints P a east := by
  rw [gluePoints_east_iff] at h ⊢
  rw [flip_pathPos, flip_pathPos, flip_pathPos, flip_pathPos, length_sys] at h
  simp only [Fin.isValue, ↓reduceIte] at h
  exact ⟨h.1, h.2.1, by have := h.2.2; omega⟩

/-- **Lemma 2.3, north version** (mrw. 625–671 mirrored): if the last glue is visible from
the south, `glue i` and `glue j` are visible from the north, `glue i` points east and
`x_{P_i} < x_{P_j}`, then `glue j` points east. -/
theorem lemma23_east_north (hlast : GlueVisible S P (P.nodes.length - 2) south) {i j : ℕ}
    (hvi : GlueVisible S P i north) (hvj : GlueVisible S P j north)
    (hei : GluePoints P i east) (hx : pathPos P i 0 < pathPos P j 0) :
    GluePoints P j east := by
  have hl : GlueVisible (vflip.system S) (vflip.path P)
      ((vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw).nodes.length - 2)
      north := by
    rw [length_sys]; exact flip_glueVisible_south hlast
  have hx' : pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) i 0 <
      pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) j 0 := by
    rw [flip_pathPos, flip_pathPos]
    simpa using hx
  exact gluePoints_east_of_flip (lemma23_east (vflip.system S) (vflip.path P) hl
    (flip_glueVisible_north hvi) (flip_glueVisible_north hvj) (flip_gluePoints_east hei) hx').2

/-- **Lemma 4.2, north version** (mrw. 2488–2510 mirrored; S06 `|T| + 1`). -/
theorem lemma_4_2_north (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) (W : Finset ℕ)
    (hW : S.tileSet.card + 1 ≤ W.card)
    (hWv : ∀ a ∈ W, GlueVisible S P a north ∧ GluePoints P a west) :
    PumpableOrFragile S P := by
  apply pumpableOrFragile_of_map vflip
  exact lemma_4_2 shieldLemma htemp (producible_map vflip hP) (flip_lastUniqueEast hlast) W
    (by rw [LatticeSymmetry.card_tileSet_system]; exact hW)
    (fun a ha => ⟨flip_glueVisible_north (hWv a ha).1, flip_gluePoints_west (hWv a ha).2⟩)

/-- **Row 42, counting core** (mrw. 2559–2566, P2 G3.1 fourth paragraph).  `V` is one
visibility side.  Among the columns `lo, …, lo + t + s`, at most `s` lie in `E`; if each
remaining column carries a `V`-glue and all of them point west, the Lemma 4.2 hypothesis
`h42` applies; otherwise the first east one at column `a` propagates east (Lemma 2.3,
`hprop`) to every column `≥ a` outside `E`. -/
theorem east_columns_core (V : ℕ → Prop) (E : Set ℤ) (hE : E.Finite) (t s : ℕ)
    (hEc : E.ncard ≤ s) (lo L : ℤ)
    (hcross : ∀ c, lo ≤ c → c < L → c ∉ E → ∃ a, V a ∧ glueColumn P a = c)
    (hhor : ∀ a, V a → GluePoints P a east ∨ GluePoints P a west)
    (hprop : ∀ i j, V i → V j → GluePoints P i east → pathPos P i 0 < pathPos P j 0 →
      GluePoints P j east)
    (h42 : ∀ W : Finset ℕ, t + 1 ≤ W.card → (∀ a ∈ W, V a ∧ GluePoints P a west) →
      PumpableOrFragile S P) :
    PumpableOrFragile S P ∨ ∃ a : ℤ, lo ≤ a ∧ a ≤ lo + t + s ∧ (a < L → a ∉ E) ∧
      ∀ c, a ≤ c → c < L → c ∉ E → ∃ i, V i ∧ glueColumn P i = c ∧ GluePoints P i east := by
  classical
  by_cases hshort : L ≤ lo + t + s
  · exact Or.inr ⟨lo + t + s, by omega, le_refl _, fun h => by omega, fun c h1 h2 _ => by omega⟩
  push_neg at hshort
  set C := (Finset.Icc lo (lo + t + s)).filter (fun c => c ∉ E) with hC
  have hCmem : ∀ c ∈ C, lo ≤ c ∧ c ≤ lo + t + s ∧ c < L ∧ c ∉ E := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_Icc] at hc
    exact ⟨hc.1.1, hc.1.2, by omega, hc.2⟩
  have hCcard : t + 1 ≤ C.card := by
    have hsub : Finset.Icc lo (lo + t + s) ⊆ C ∪ hE.toFinset := by
      intro c hc
      by_cases h : c ∈ E
      · exact Finset.mem_union_right _ (hE.mem_toFinset.2 h)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : hE.toFinset.card = E.ncard := (Set.ncard_eq_toFinset_card E hE).symm
    have h3 : (Finset.Icc lo (lo + t + s)).card = t + s + 1 := by
      rw [Int.card_Icc]; omega
    omega
  have hcross' : ∀ c ∈ C, ∃ a, V a ∧ glueColumn P a = c := fun c hc =>
    hcross c (hCmem c hc).1 (hCmem c hc).2.2.1 (hCmem c hc).2.2.2
  choose! g hg using hcross'
  by_cases hex : ∃ c ∈ C, GluePoints P (g c) east
  · obtain ⟨c0, hc0, he0⟩ := hex
    obtain ⟨hlo0, hhi0, -, hE0⟩ := hCmem c0 hc0
    refine Or.inr ⟨c0, hlo0, hhi0, fun _ => hE0, fun c h1 h2 h3 => ?_⟩
    by_cases hcc : c = c0
    · rw [hcc]; exact ⟨g c0, (hg c0 hc0).1, (hg c0 hc0).2, he0⟩
    · obtain ⟨i, hVi, hci⟩ := hcross c (by omega) h2 h3
      refine ⟨i, hVi, hci, hprop (g c0) i (hg c0 hc0).1 hVi he0 ?_⟩
      have e1 := glueColumn_of_east he0
      rw [(hg c0 hc0).2] at e1
      have e2 : glueColumn P i ≤ pathPos P i 0 := min_le_left _ _
      omega
  · push_neg at hex
    left
    have hinj : Set.InjOn g ↑C := by
      intro x hx y hy hxy
      calc x = glueColumn P (g x) := ((hg x (Finset.mem_coe.1 hx)).2).symm
        _ = glueColumn P (g y) := by rw [hxy]
        _ = y := (hg y (Finset.mem_coe.1 hy)).2
    refine h42 (C.image g) (by rw [Finset.card_image_of_injOn hinj]; exact hCcard) ?_
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨(hg c hc).1, ?_⟩
    rcases hhor _ (hg c hc).1 with h | h
    · exact absurd h (hex c hc)
    · exact h

/-- The microgrid `x` of the midpoint of an east glue on column `c` is `4c + 2`. -/
theorem glueMid_fst_of_east {a : ℕ} {c : ℤ} (he : GluePoints P a east)
    (hc : glueColumn P a = c) : (glueMid P a).1 = 4 * c + 2 := by
  rw [glueColumn_of_east he] at hc
  rw [gluePoints_east_iff] at he
  simp only [glueMid, scale4Midpoint]
  rw [he.2.1]
  omega

/-- **Row 42 — Lemma 4.3, hole-tolerant** (mrw. 2550–2566; P2 G3.1; S08, S09).  Let `P` be
producible and its last tile the unique easternmost tile of `σ ∪ asm(P)`, and let `q` be any
tile position of `σ ∪ asm(P)`.  Either `P` is pumpable or fragile, or there is a glue column
`a ≤ x_q + |T| + |σ|` such that for every glue column `x` with `a ≤ x ≤ X` (`X = x_last − 1`
the largest glue column) not in `E = exceptionalColumns S P`, the span of `P` on `x` exists
and points east; `a` itself is not exceptional when `a ≤ X` (P2: "the first such
nonexceptional column a").  `|E| ≤ |σ|` is `exceptionalColumns_card`. -/
theorem lemma_4_3 (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {q : Position 2}
    (hq : q ∈ S.seed.support ∨ ∃ a, a < P.nodes.length ∧ pathPos P a = q) :
    PumpableOrFragile S P ∨
      ∃ a : ℤ, q 0 ≤ a ∧ a ≤ q 0 + S.tileSet.card + S.seed.support.ncard ∧
        (a < P.last.1 0 → a ∉ exceptionalColumns S P) ∧
        ∀ x, a ≤ x → x < P.last.1 0 → x ∉ exceptionalColumns S P →
          ∃ s n, SpanOnColumn S P s n x ∧ SpanPointsEast P s n := by
  obtain ⟨hEfin, hEcard⟩ := exceptionalColumns_card hP
  have hS : ∀ c, q 0 ≤ c → c < P.last.1 0 → c ∉ exceptionalColumns S P →
      ∃ b, GlueVisible S P b south ∧ glueColumn P b = c := fun c h1 h2 h3 =>
    exists_south_visible_on_column h3 (crossed_of_not_exceptional hP hq h1 h2 h3)
  have hN : ∀ c, q 0 ≤ c → c < P.last.1 0 → c ∉ exceptionalColumns S P →
      ∃ b, GlueVisible S P b north ∧ glueColumn P b = c := fun c h1 h2 h3 =>
    exists_north_visible_on_column h3 (crossed_of_not_exceptional hP hq h1 h2 h3)
  rcases lemma_4_1 hlast with hA | hB
  · -- all north-visible glues point east; count south-visible glues
    rcases east_columns_core (fun a => GlueVisible S P a south) (exceptionalColumns S P) hEfin
        S.tileSet.card S.seed.support.ncard hEcard (q 0) (P.last.1 0) hS
        (fun a h => h.east_or_west)
        (fun i j hi hj hei hx =>
          (lemma23_east S P (hlast.last_visible_north (by have := hi.1; omega)) hi hj hei hx).2)
        (fun W hW hWv => lemma_4_2 shieldLemma htemp hP hlast W hW hWv) with h | ⟨a, hlo, ha, haE, hall⟩
    · exact Or.inl h
    · refine Or.inr ⟨a, hlo, ha, haE, fun x h1 h2 h3 => ?_⟩
      obtain ⟨s, hVs, hcs, hes⟩ := hall x h1 h2 h3
      obtain ⟨n, hVn, hcn⟩ := hN x (by omega) h2 h3
      refine ⟨s, n, ⟨⟨hVs, hVn, ?_⟩, hcs⟩, hes, hA n hVn⟩
      rw [glueMid_fst_of_east hes hcs, glueMid_fst_of_east (hA n hVn) hcn]
  · -- all south-visible glues point east; count north-visible glues
    rcases east_columns_core (fun a => GlueVisible S P a north) (exceptionalColumns S P) hEfin
        S.tileSet.card S.seed.support.ncard hEcard (q 0) (P.last.1 0) hN
        (fun a h => h.east_or_west)
        (fun i j hi hj hei hx =>
          lemma23_east_north (hlast.last_visible_south (by have := hi.1; omega)) hi hj hei hx)
        (fun W hW hWv => lemma_4_2_north shieldLemma htemp hP hlast W hW hWv)
        with h | ⟨a, hlo, ha, haE, hall⟩
    · exact Or.inl h
    · refine Or.inr ⟨a, hlo, ha, haE, fun x h1 h2 h3 => ?_⟩
      obtain ⟨n, hVn, hcn, hen⟩ := hall x h1 h2 h3
      obtain ⟨s, hVs, hcs⟩ := hS x (by omega) h2 h3
      refine ⟨s, n, ⟨⟨hVs, hVn, ?_⟩, hcs⟩, hB s hVs, hen⟩
      rw [glueMid_fst_of_east (hB s hVs) hcs, glueMid_fst_of_east hen hcn]

end MRW20

end Tile



end

-- source: Tile.MRW20.Theorem46
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

theorem pumpableOrFragile_of_take {m : ℕ} (hm : 0 < m)
    (h : PumpableOrFragile S (P.take m hm)) : PumpableOrFragile S P :=
  h.imp (pumpable_of_take P hm) (fragilePath_of_take P hm)

theorem one_le_card_tileSet (hP : ProduciblePath S P) : 1 ≤ S.tileSet.card := by
  obtain ⟨parent, hanch⟩ := hP
  exact Finset.card_pos.mpr ⟨_, hanch.inventory _ P.head_mem⟩

/-- A path crosses every glue column between two of its tiles (east to west). -/
theorem path_crosses_rev {law : Model.InteractionLaw (GluePort Label)} (Q : TypedPath 2 law)
    {c : ℤ} : ∀ n a, a + n < Q.nodes.length →
    c < pathPos Q a 0 → pathPos Q (a + n) 0 ≤ c →
    ∃ b, b + 1 < Q.nodes.length ∧
      HorizontalAt (pathPos Q b, pathPos Q (b + 1)) c (pathPos Q b 1) := by
  intro n
  induction n with
  | zero => intro a _ h1 h2; simp only [Nat.add_zero] at h2; omega
  | succ n ih =>
    intro a ha h1 h2
    by_cases hb : c < pathPos Q (a + 1) 0
    · exact ih (a + 1) (by omega) hb (by rw [show a + 1 + n = a + (n + 1) by omega]; exact h2)
    · exact ⟨a, by omega,
        horizontalAt_of_cross (pathPos_adjacent Q (by omega)) (Or.inr ⟨by omega, by omega⟩)⟩

/-- The tile type of a span with two east glues is the east port of an inventory tile. -/
theorem spanType_mem (hP : ProduciblePath S P) {s n : ℕ} (hs : s + 1 < P.nodes.length)
    (hn : n + 1 < P.nodes.length) (hes : GluePoints P s east) (hen : GluePoints P n east) :
    spanType P s n ∈ S.tileSet.image (fun T => T east) := by
  classical
  obtain ⟨parent, hanch⟩ := hP
  have key : ∀ b, b + 1 < P.nodes.length → GluePoints P b east →
      glueType P b ∈ S.tileSet.image (fun T => T east) := by
    intro b hb he
    rw [glueType_of_east he]
    exact Finset.mem_image_of_mem _ (hanch.inventory _
      (by rw [pathNode_eq_getElem P (by omega)]; exact List.getElem_mem _))
  unfold spanType
  rcases le_total s n with h | h
  · rw [min_eq_left h]; exact key s hs hes
  · rw [min_eq_right h]; exact key n hn hen

/-- Both glues of an east span sit on one column. -/
theorem span_x_eq {s n : ℕ} (hS : IsSpan S P s n) (hes : GluePoints P s east)
    (hen : GluePoints P n east) : pathPos P n 0 = pathPos P s 0 := by
  have h3 := hS.2.2
  rw [glueMid_fst_of_east hes rfl, glueMid_fst_of_east hen rfl, glueColumn_of_east hes,
    glueColumn_of_east hen] at h3
  omega

/-- An east span of height zero is a single glue (so it is "up"). -/
theorem span_eq_of_height_zero {s n : ℕ} (hS : IsSpan S P s n) (hes : GluePoints P s east)
    (hen : GluePoints P n east) (h0 : spanHeight P s n = 0) : s = n := by
  apply pathPos_inj P (by have := hS.1.1; omega) (by have := hS.2.1.1; omega)
  have hx := span_x_eq hS hes hen
  unfold spanHeight at h0
  funext i
  fin_cases i
  · exact hx.symm
  · show pathPos P s 1 = pathPos P n 1
    omega

/-- The vertical extent of the seed is at most `|σ| − 1` (seed connectivity). -/
theorem seed_y_extent (S : System 2 Label) :
    ∃ m M : ℤ, (∀ q ∈ S.seed.support, m ≤ q 1 ∧ q 1 ≤ M) ∧
      M - m ≤ (S.seed.support.ncard : ℤ) - 1 := by
  classical
  set V0 := S.seed_finite.toFinset with hV0
  have hmem : ∀ x, x ∈ V0 ↔ x ∈ S.seed.support := fun x => Set.Finite.mem_toFinset _
  have hne : V0.Nonempty := by
    obtain ⟨q, hq⟩ := S.seed_isAssembly.nonempty
    exact ⟨q, (hmem q).2 hq⟩
  obtain ⟨a, ha, hamin⟩ := V0.exists_min_image (fun v => v 1) hne
  obtain ⟨b, hb, hbmax⟩ := V0.exists_max_image (fun v => v 1) hne
  have hconn : UnitConnected V0 := by
    intro x hx y hy
    have h := S.seed_isAssembly.connected ((hmem x).mp hx) ((hmem y).mp hy)
    clear hx hy
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.tail ⟨(hmem _).mpr hab.1, (hmem _).mpr hab.2.1, hab.2.2⟩
  have hspan := coord_span_le V0 hconn 1 ha hb
  have hcard : (V0.card : ℤ) = S.seed.support.ncard := by
    rw [Set.ncard_eq_toFinset_card S.seed.support S.seed_finite]
  refine ⟨a 1, b 1, fun q hq => ⟨hamin q ((hmem q).2 hq), hbmax q ((hmem q).2 hq)⟩, ?_⟩
  rw [← hcard]
  exact hspan

theorem flip_pathPos_zero (a : ℕ) :
    pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a 0 =
      pathPos P a 0 := by
  rw [pathPos_sys]; exact vflip_pos_zero _

theorem flip_pathPos_one (a : ℕ) :
    pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a 1 =
      -pathPos P a 1 := by
  rw [pathPos_sys]; exact vflip_pos_one _

theorem flip_spanHeight (s n : ℕ) :
    spanHeight (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) n s =
      spanHeight P s n := by
  unfold spanHeight
  rw [flip_pathPos_one, flip_pathPos_one]
  ring

theorem flip_card_tileSet : (vflip.system S).tileSet.card = S.tileSet.card :=
  LatticeSymmetry.card_tileSet_system vflip S

theorem flip_ncard_seed : (vflip.system S).seed.support.ncard = S.seed.support.ncard :=
  LatticeSymmetry.ncard_support vflip S.seed

@[simp] theorem rot_pos_zero (p : Position 2) : rot.pos p 0 = p 1 := by
  simp [rot, LatticeSymmetry.d4, AxisSign.coefficient]

@[simp] theorem rot_pos_one (p : Position 2) : rot.pos p 1 = -p 0 := by
  simp [rot, LatticeSymmetry.d4, AxisSign.coefficient]

/-- **Row 45d — Case 1a** (mrw. 2660–2712; P2 G3.3; S46).  `i0` is the south-visible east glue
on the first good column `x_lo + aR`; `nc` is the north-visible east glue of the tall span on
column `x_lo + xc`; `Q` = the prefix through `P_{nc+1}` reaches column `x_lo + X′ + 1`.  If
`t(xc + 1) + aR + s < X′` (from `case1a_reach`, `case1a_count`), then `Q` has a shield, so
`P` is pumpable or fragile. -/
theorem case1a_core (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) {x_lo : ℤ} {i0 nc aR xc X' : ℕ}
    (hv0 : GlueVisible S P i0 south) (he0 : GluePoints P i0 east)
    (hcol0 : pathPos P i0 0 = x_lo + aR) (hi0 : i0 ≤ nc)
    (hvn : GlueVisible S P nc north) (hen : GluePoints P nc east)
    (hcoln : pathPos P nc 0 = x_lo + xc)
    (hlo : ∀ b, b ≤ nc + 1 → x_lo ≤ pathPos P b 0)
    (hX : ∃ b, b ≤ nc + 1 ∧ pathPos P b 0 = x_lo + X' + 1)
    (hcount : S.tileSet.card * (xc + 1) + aR + S.seed.support.ncard < X') :
    PumpableOrFragile S P := by
  classical
  have hlenP : nc + 1 < P.nodes.length := hvn.1
  have hQm : 0 < nc + 2 := by omega
  have hPQ := hP.take (nc + 2) hQm
  obtain ⟨hEfin, hEc⟩ := exceptionalColumns_card hP
  obtain ⟨parent, hanch⟩ := hP
  apply pumpableOrFragile_of_take hQm
  set Q := P.take (nc + 2) hQm with hQ
  have hlenQ : Q.nodes.length = nc + 2 := by simp only [Q]; simp; omega
  have hpos : ∀ b, b < nc + 2 → pathPos Q b = pathPos P b := fun b hb =>
    pathPos_take P hQm hb (by omega)
  have hnodeQ : ∀ b, b < nc + 2 → pathNode Q b = pathNode P b := fun b hb =>
    pathNode_take P hQm hb (by omega)
  have hEQ : exceptionalColumns S Q = exceptionalColumns S P := by
    simp only [exceptionalColumns, anchorObstacles, Q, TypedPath.take_head]
  have hvnQ : GlueVisible S Q nc north := GlueVisible.take hvn hQm (by omega)
  have hv0Q : GlueVisible S Q i0 south := GlueVisible.take hv0 hQm (by omega)
  have he0Q : GluePoints Q i0 east := by
    rw [gluePoints_east_iff] at he0 ⊢
    rw [hpos i0 (by omega), hpos (i0 + 1) (by omega), hlenQ]
    exact ⟨by omega, he0.2.1, he0.2.2⟩
  have hlastQ : GlueVisible S Q (Q.nodes.length - 2) north := by
    rw [hlenQ, show nc + 2 - 2 = nc by omega]; exact hvnQ
  obtain ⟨bX, hbX, hbXpos⟩ := hX
  -- the good relative columns `aR < u ≤ X'`
  set G := (Finset.Ioc aR X').filter (fun u : ℕ => x_lo + (u : ℤ) ∉ exceptionalColumns S P)
    with hG
  have hGcard : S.tileSet.card * (xc + 1) < G.card := by
    have hsub : Finset.Ioc aR X' ⊆ G ∪ (Finset.Ioc aR X').filter
        (fun u : ℕ => x_lo + (u : ℤ) ∈ exceptionalColumns S P) := by
      intro u hu
      by_cases h : x_lo + (u : ℤ) ∈ exceptionalColumns S P
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : ((Finset.Ioc aR X').filter
        (fun u : ℕ => x_lo + (u : ℤ) ∈ exceptionalColumns S P)).card ≤ S.seed.support.ncard := by
      calc _ ≤ hEfin.toFinset.card :=
            Finset.card_le_card_of_injOn (fun u : ℕ => x_lo + (u : ℤ))
              (fun u hu => hEfin.mem_toFinset.2 (Finset.mem_filter.1 hu).2)
              (fun u _ v _ h => by simpa using h)
        _ = _ := (Set.ncard_eq_toFinset_card _ hEfin).symm
        _ ≤ _ := hEc
    rw [Nat.card_Ioc] at h1
    omega
  -- on each good column, the lowest crossing of `Q` is south-visible in `Q` and points east
  have hcolG : ∀ u ∈ G, ∃ g, GlueVisible S Q g south ∧ glueColumn Q g = x_lo + u ∧
      GluePoints Q g east := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
    rw [Finset.mem_Ioc] at hu1
    have hcr : ∃ b, b + 1 < Q.nodes.length ∧
        HorizontalAt (pathPos Q b, pathPos Q (b + 1)) (x_lo + u) (pathPos Q b 1) := by
      rcases Nat.lt_or_ge i0 bX with h | h
      · refine path_crosses Q (bX - i0) i0 (by rw [hlenQ]; omega)
          (by rw [hpos i0 (by omega)]; omega) ?_
        rw [show i0 + (bX - i0) = bX by omega, hpos bX (by omega)]; omega
      · refine path_crosses_rev Q (i0 - bX) bX (by rw [hlenQ]; omega)
          (by rw [hpos bX (by omega)]; omega) ?_
        rw [show bX + (i0 - bX) = i0 by omega, hpos i0 (by omega)]; omega
    obtain ⟨g, hgv, hgc⟩ :=
      exists_south_visible_on_column (P := Q) (by rw [hEQ]; exact hu2) hcr
    refine ⟨g, hgv, hgc, (lemma23_east S Q hlastQ hv0Q hgv he0Q ?_).2⟩
    rw [hpos i0 (by omega), hcol0]
    have : glueColumn Q g ≤ pathPos Q g 0 := min_le_left _ _
    omega
  choose! gg hgg using hcolG
  have hlab : ∀ u ∈ G, (pathNode Q (gg u)).2 east ∈ S.tileSet.image (fun T => T east) := by
    intro u hu
    have hlt := (hgg u hu).1.1
    rw [hlenQ] at hlt
    rw [hnodeQ _ (by omega)]
    exact Finset.mem_image_of_mem _ (hanch.inventory _
      (by rw [pathNode_eq_getElem P (by omega)]; exact List.getElem_mem _))
  obtain ⟨u, hu, v, hv, hlabuv, huv⟩ := exists_far_pair S.tileSet.card xc G
    (fun u => (pathNode Q (gg u)).2 east) _ Finset.card_image_le hlab hGcard
  obtain ⟨hvi, hci, hei⟩ := hgg u hu
  obtain ⟨hvj, hcj, hej⟩ := hgg v hv
  have hxi : pathPos Q (gg u) 0 = x_lo + u := by rw [← glueColumn_of_east hei]; exact hci
  have hxj : pathPos Q (gg v) 0 = x_lo + v := by rw [← glueColumn_of_east hej]; exact hcj
  have hij : gg u < gg v := (lemma23_east S Q hlastQ hvi hvj hei (by rw [hxi, hxj]; omega)).1
  have hjk : gg v ≤ nc := by have := hvj.1; rw [hlenQ] at this; omega
  have hnc : pathPos Q nc 0 = x_lo + xc := by rw [hpos nc (by omega)]; exact hcoln
  have hnc1 : pathPos Q (nc + 1) 0 = x_lo + xc + 1 := by
    rw [hpos _ (by omega)]
    have := ((gluePoints_east_iff P nc).1 hen).2.1
    omega
  have hshield : IsShield S Q (gg u) (gg v) nc :=
    { lt_ij := hij
      le_jk := hjk
      lt_len := by rw [hlenQ]; omega
      east_i := hei
      east_j := hej
      same_glue := hlabuv
      vis_i := hvi
      vis_j := hvj
      vis_k := hvnQ
      clear := by
        intro b _ hbk x hx hhit
        obtain ⟨k, hk0, hx1, -⟩ := hx
        rw [stepVector_north] at hx1
        simp only [shieldBase, glueMid, scale4Midpoint, Prod.fst_add, mul_zero,
          add_zero] at hx1
        rw [hnc, hnc1, hxi, hxj] at hx1
        have hsegx := hhit.1
        simp only [scale4Position] at hsegx
        have h1 := hlo b (by omega)
        have h2 := hlo (b + 1) (by omega)
        rw [← hpos b (by omega)] at h1
        rw [← hpos (b + 1) (by omega)] at h2
        omega }
  exact pumpableOrFragile_of_shield shieldLemma htemp hPQ hshield

/-- **Row 45e — Case 1b in the rotated frame** (P2 G3.4; X7 D's count; S47).  `P` has a
unique easternmost last tile at `x ≥ M + D`, every exceptional column is `≤ M`, some seed tile
has `x ≤ M`, and all tiles of `P` have `y` in a window of width `W`.  If
`t(2W + 1) + t + s < D`, then `P` is pumpable or fragile: Lemma 4.3 gives east spans on the
`≥ D − t − s` columns `max(M + 1, a), …, M + D − 1`; their `(type, signed height)`
signatures number at most `t(2W + 1)` (height `0` forces `s = n`, i.e. "up"); two columns
share one, and Lemma 4.5 applies. -/
theorem case1b_east (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {M y_lo : ℤ} {W D : ℕ}
    (hD : S.tileSet.card * (2 * W + 1) + S.tileSet.card + S.seed.support.ncard < D)
    (hE : ∀ c ∈ exceptionalColumns S P, c ≤ M)
    {q : Position 2} (hq : q ∈ S.seed.support) (hqM : q 0 ≤ M)
    (hreach : M + D ≤ P.last.1 0)
    (hheight : ∀ b, b < P.nodes.length → y_lo ≤ pathPos P b 1 ∧ pathPos P b 1 ≤ y_lo + W) :
    PumpableOrFragile S P := by
  classical
  have ht1 := one_le_card_tileSet hP
  rcases lemma_4_3 shieldLemma htemp hP hlast (Or.inl hq) with h | ⟨a, -, ha, -, hall⟩
  · exact h
  set G := Finset.Icc (max (M + 1) a) (M + D - 1) with hG
  have hgood : ∀ c ∈ G, ∃ sn : ℕ × ℕ, SpanOnColumn S P sn.1 sn.2 c ∧
      SpanPointsEast P sn.1 sn.2 := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    obtain ⟨s', n', h1, h2⟩ := hall c (by omega) (by omega)
      (fun hcE => by have := hE c hcE; omega)
    exact ⟨(s', n'), h1, h2⟩
  choose! f hf using hgood
  obtain ⟨sig, hsig⟩ : ∃ sig : ℤ → GluePort Label × ℤ, ∀ c, sig c =
      (spanType P (f c).1 (f c).2, if spanUp (f c).1 (f c).2 then spanHeight P (f c).1 (f c).2
        else -spanHeight P (f c).1 (f c).2) := ⟨_, fun c => rfl⟩
  set T := (S.tileSet.image (fun T => T east)) ×ˢ Finset.Icc (-(W : ℤ)) W with hT
  have hmaps : ∀ c ∈ G, sig c ∈ T := by
    intro c hc
    obtain ⟨⟨⟨hvs, hvn, -⟩, -⟩, hes, hen⟩ := hf c hc
    rw [hsig]
    refine Finset.mem_product.2 ⟨spanType_mem hP hvs.1 hvn.1 hes hen, ?_⟩
    have h1 := hheight _ (by have := hvs.1; omega : (f c).1 < P.nodes.length)
    have h2 := hheight _ (by have := hvn.1; omega : (f c).2 < P.nodes.length)
    rw [Finset.mem_Icc]
    unfold spanHeight
    split_ifs <;> constructor <;> omega
  have hTcard : T.card ≤ S.tileSet.card * (2 * W + 1) := by
    rw [Finset.card_product, Int.card_Icc]
    have e : ((W : ℤ) + 1 - -(W : ℤ)).toNat = 2 * W + 1 := by omega
    rw [e]
    exact Nat.mul_le_mul_right _ Finset.card_image_le
  have hGcard : S.tileSet.card * (2 * W + 1) < G.card := by
    rw [hG, Int.card_Icc]
    have := hq
    omega
  obtain ⟨c1, hc1, c2, hc2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (lt_of_le_of_lt hTcard hGcard) hmaps
  have key : ∀ c1 ∈ G, ∀ c2 ∈ G, c1 < c2 → sig c1 = sig c2 → PumpableOrFragile S P := by
    intro c1 hc1 c2 hc2 hlt heq
    obtain ⟨⟨hS1, hcol1⟩, hes1, hen1⟩ := hf c1 hc1
    obtain ⟨⟨hS2, hcol2⟩, hes2, hen2⟩ := hf c2 hc2
    rw [hsig, hsig] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨htype, hh⟩ := heq
    have hn1 := hS1.height_nonneg
    have hn2 := hS2.height_nonneg
    have hz1 : spanHeight P (f c1).1 (f c1).2 = 0 → spanUp (f c1).1 (f c1).2 = true := fun h0 =>
      by rw [spanUp_eq_true_iff, span_eq_of_height_zero hS1 hes1 hen1 h0]
    have hz2 : spanHeight P (f c2).1 (f c2).2 = 0 → spanUp (f c2).1 (f c2).2 = true := fun h0 =>
      by rw [spanUp_eq_true_iff, span_eq_of_height_zero hS2 hes2 hen2 h0]
    have hup : spanUp (f c1).1 (f c1).2 = spanUp (f c2).1 (f c2).2 ∧
        spanHeight P (f c1).1 (f c1).2 = spanHeight P (f c2).1 (f c2).2 := by
      cases hu1 : spanUp (f c1).1 (f c1).2 <;> cases hu2 : spanUp (f c2).1 (f c2).2 <;>
        rw [hu1, hu2] at hh <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh
      · exact ⟨rfl, by omega⟩
      · exfalso
        have h0 : spanHeight P (f c1).1 (f c1).2 = 0 := by omega
        rw [hz1 h0] at hu1; exact Bool.noConfusion hu1
      · exfalso
        have h0 : spanHeight P (f c2).1 (f c2).2 = 0 := by omega
        rw [hz2 h0] at hu2; exact Bool.noConfusion hu2
      · exact ⟨rfl, hh⟩
    refine lemma_4_5 shieldLemma htemp hP hlast hS1 hS2 ⟨hes1, hen1⟩ ⟨hes2, hen2⟩ ?_ ?_
      (le_of_eq hup.2)
    · unfold spanClass; rw [hup.1, htype]
    · rw [← glueColumn_of_east hes1, ← glueColumn_of_east hes2, hcol1, hcol2]; exact hlt
  rcases lt_or_gt_of_ne hne with h | h
  · exact key c1 hc1 c2 hc2 h heq
  · exact key c2 hc2 c1 hc1 h heq.symm

/-- **Row 45e — Case 1b** (mrw. 2713–2740; P2 G3.4).  If some tile `P_m` lies at least `D`
above every seed tile and `P_0 … P_m` stay in a column window of width `W`, with
`t(2W + 1) + t + s < D`, then `P` is pumpable or fragile.  `Q′` = shortest prefix reaching
`M + D` has a unique northernmost last tile; after `rot` it has a unique easternmost last
tile, the exceptional columns of `rot Q′` are rows `≤ M`, and `case1b_east` applies. -/
theorem case1b_core (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) {M x_lo : ℤ} {W m D : ℕ}
    (hD : S.tileSet.card * (2 * W + 1) + S.tileSet.card + S.seed.support.ncard < D)
    (hseedM : ∀ q ∈ S.seed.support, q 1 ≤ M) (hm : m < P.nodes.length)
    (hreach : M + D ≤ pathPos P m 1)
    (hwidth : ∀ b, b ≤ m → x_lo ≤ pathPos P b 0 ∧ pathPos P b 0 ≤ x_lo + W) :
    PumpableOrFragile S P := by
  classical
  obtain ⟨q0, hq0⟩ := S.seed_isAssembly.nonempty
  have hex : ∃ b, b < P.nodes.length ∧ M + D ≤ pathPos P b 1 := ⟨m, hm, hreach⟩
  obtain ⟨m0, ⟨hm0len, hm0y⟩, hm0m, hbelow⟩ : ∃ m0, (m0 < P.nodes.length ∧
      M + D ≤ pathPos P m0 1) ∧ m0 ≤ m ∧ ∀ b, b < m0 → pathPos P b 1 < M + D :=
    ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex ⟨hm, hreach⟩, fun b hb => by
      have h := Nat.find_min hex hb
      have hl := (Nat.find_spec hex).1
      push_neg at h
      exact h (by omega)⟩
  have hQm : 0 < m0 + 1 := Nat.succ_pos _
  obtain ⟨parent, hanch⟩ := hP
  have hPQ : ProduciblePath S (P.take (m0 + 1) hQm) := ProduciblePath.take ⟨parent, hanch⟩ _ hQm
  apply pumpableOrFragile_of_take hQm
  apply pumpableOrFragile_of_map rot
  have hlenQ : (P.take (m0 + 1) hQm).nodes.length = m0 + 1 := by simp; omega
  have hpos : ∀ b, b < m0 + 1 →
      pathPos (rot.path (P.take (m0 + 1) hQm) : TypedPath 2 (rot.system S).glue.interactionLaw)
        b = rot.pos (pathPos P b) := by
    intro b hb
    rw [pathPos_sys, pathPos_take P hQm hb (by omega)]
  have hlenR : (rot.path (P.take (m0 + 1) hQm) :
      TypedPath 2 (rot.system S).glue.interactionLaw).nodes.length = m0 + 1 := by
    rw [length_sys, hlenQ]
  have hlastR : (rot.path (P.take (m0 + 1) hQm) :
      TypedPath 2 (rot.system S).glue.interactionLaw).last.1 0 = pathPos P m0 1 := by
    rw [last_fst_eq, hlenR, Nat.add_sub_cancel, hpos m0 (by omega), rot_pos_zero]
  have hsupp : (rot.system S).seed.support = rot.pos '' S.seed.support :=
    rot.support_assembly S.seed
  have hDpos : 0 < D := by omega
  have hlastU : LastUniqueEast (rot.system S)
      (rot.path (P.take (m0 + 1) hQm) : TypedPath 2 (rot.system S).glue.interactionLaw) := by
    refine ⟨fun q hq => ?_, fun a ha => ?_⟩
    · rw [hsupp] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      rw [rot_pos_zero, hlastR]
      have := hseedM q' hq'
      omega
    · rw [hlenR] at ha
      rw [hpos a (by omega), rot_pos_zero, hlastR]
      exact lt_of_lt_of_le (hbelow a (by omega)) hm0y
  have hE : ∀ c ∈ exceptionalColumns (rot.system S)
      (rot.path (P.take (m0 + 1) hQm) : TypedPath 2 (rot.system S).glue.interactionLaw),
      c ≤ M := by
    intro c hc
    obtain ⟨⟨u, v⟩, hs, r, hh⟩ := hc
    simp only [HorizontalAt] at hh
    rcases hs with ⟨-, hu, hv⟩ | ⟨hu, -, hv⟩
    · rw [hsupp] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      simp only [rot_pos_zero] at hh
      have := hseedM u' hu'
      have := hseedM v' hv'
      omega
    · rw [hsupp] at hv
      obtain ⟨v', hv', rfl⟩ := hv
      have hu' : u = rot.pos P.head.1 := by
        have h := hu
        simp only at h
        rw [h, head_sys, TypedPath.take_head]
      subst hu'
      simp only [rot_pos_zero] at hh
      have hp := hseedM _ (parent_mem_seed hanch)
      have hhd := PositiveRouteStep.coord_le hanch.parent_step 1
      have := hseedM v' hv'
      omega
  refine case1b_east (S := rot.system S) shieldLemma htemp (producible_map rot hPQ) hlastU
    (M := M) (y_lo := -(x_lo + W)) (W := W) (D := D) ?_ hE (q := rot.pos q0)
    (by rw [hsupp]; exact ⟨q0, hq0, rfl⟩) (by rw [rot_pos_zero]; exact hseedM q0 hq0)
    (by rw [hlastR]; exact hm0y) ?_
  · rw [LatticeSymmetry.card_tileSet_system, LatticeSymmetry.system_seed,
      LatticeSymmetry.ncard_support]
    exact hD
  · intro b hb
    rw [hlenR] at hb
    rw [hpos b hb, rot_pos_one]
    have := hwidth b (by omega)
    omega

/-- **Rows 45d/45e — Case 1 for an up span** (mrw. 2626–2740; P2 G3.2–G3.4).  `i0` is the
south-visible east glue on the first good column `x_lo + aR` (`aR ≤ t + s`), and `(sc, nc)`
an east up span on column `x_lo + xc ≥ x_lo + aR` with height `> 4t²(xc + 4s + 6)`.  Then `P`
is pumpable or fragile: Case 1a if the prefix `Q` through `P_{nc+1}` is wide
(`h < 4t(X′ + 2) + 3s + 1`), else Case 1b above or (mirrored) below the seed. -/
theorem case1_up (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {x_lo : ℤ}
    (hlo : ∀ b, b < P.nodes.length → x_lo ≤ pathPos P b 0)
    {i0 sc nc aR xc : ℕ}
    (hv0 : GlueVisible S P i0 south) (he0 : GluePoints P i0 east)
    (hcol0 : pathPos P i0 0 = x_lo + aR)
    (haR : aR ≤ S.tileSet.card + S.seed.support.ncard) (haxc : aR ≤ xc)
    (hc : IsSpan S P sc nc) (hesc : GluePoints P sc east) (henc : GluePoints P nc east)
    (hcolc : pathPos P sc 0 = x_lo + xc) (hup : sc ≤ nc)
    (htall : 4 * S.tileSet.card ^ 2 * (xc + 4 * S.seed.support.ncard + 6) <
      (spanHeight P sc nc).toNat) :
    PumpableOrFragile S P := by
  classical
  set t := S.tileSet.card with ht
  set s := S.seed.support.ncard with hs
  have ht1 : 1 ≤ t := one_le_card_tileSet hP
  have hlenP : nc + 1 < P.nodes.length := hc.2.1.1
  have hcoln : pathPos P nc 0 = x_lo + xc := by rw [span_x_eq hc hesc henc, hcolc]
  have hi0 : i0 ≤ nc := by
    rcases Nat.lt_or_ge aR xc with h | h
    · have := (lemma23_east S P (hlast.last_visible_north (by omega)) hv0 hc.1 he0
        (by rw [hcol0, hcolc]; omega)).1
      omega
    · have : i0 = sc := south_column_ne hv0 hc.1 (by
        rw [glueMid_fst_of_east he0 rfl, glueMid_fst_of_east hesc rfl, glueColumn_of_east he0,
          glueColumn_of_east hesc, hcol0, hcolc]; omega)
      omega
  obtain ⟨bX, hbXmem, hbXmax⟩ :=
    (Finset.range (nc + 2)).exists_max_image (fun b => pathPos P b 0) ⟨0, by simp⟩
  rw [Finset.mem_range] at hbXmem
  have hnc1 : pathPos P (nc + 1) 0 = x_lo + xc + 1 := by
    have := ((gluePoints_east_iff P nc).1 henc).2.1
    omega
  have hXt : x_lo + xc + 1 ≤ pathPos P bX 0 := by
    rw [← hnc1]; exact hbXmax (nc + 1) (by simp)
  set X' := (pathPos P bX 0 - x_lo - 1).toNat with hX'
  have hX'eq : (X' : ℤ) = pathPos P bX 0 - x_lo - 1 := by omega
  have hhe : ((spanHeight P sc nc).toNat : ℤ) = spanHeight P sc nc :=
    Int.toNat_of_nonneg hc.height_nonneg
  by_cases hshort : (spanHeight P sc nc).toNat < 4 * t * (X' + 2) + 3 * s + 1
  · have hreach := case1a_reach t s xc _ X' ht1 htall hshort
    have hcnt := case1a_count t s xc aR X' haR hreach
    exact case1a_core shieldLemma htemp hP hv0 he0 hcol0 hi0 hc.2.1 henc hcoln
      (fun b hb => hlo b (by omega)) ⟨bX, by omega, by omega⟩ hcnt
  · push_neg at hshort
    obtain ⟨m, M, hseed, hmM⟩ := seed_y_extent S
    have hlong : (4 * t * (X' + 2) + 3 * s + 1 : ℤ) ≤ pathPos P nc 1 - pathPos P sc 1 := by
      have h1 : ((4 * t * (X' + 2) + 3 * s + 1 : ℕ) : ℤ) ≤
          ((spanHeight P sc nc).toNat : ℤ) := by exact_mod_cast hshort
      rw [hhe] at h1
      push_cast at h1
      exact h1
    have e1 : t * (2 * (X' + 1) + 1) = 2 * (t * X') + 3 * t := by ring
    have e2 : 2 * t * (X' + 2) = 2 * (t * X') + 4 * t := by ring
    have hDc : t * (2 * (X' + 1) + 1) + t + s < 2 * t * (X' + 2) + s + 1 := by
      rw [e1, e2]; omega
    rcases case1b_extreme t s X' m M (pathPos P sc 1) (pathPos P nc 1) hmM hlong with hN | hS
    · refine case1b_core shieldLemma htemp hP (M := M) (x_lo := x_lo) (W := X' + 1) (m := nc)
        (D := 2 * t * (X' + 2) + s + 1) hDc (fun q hq => (hseed q hq).2) (by omega) ?_ ?_
      · push_cast; linarith
      · intro b hb
        refine ⟨hlo b (by omega), ?_⟩
        have := hbXmax b (by simp; omega)
        push_cast
        omega
    · apply pumpableOrFragile_of_map vflip
      have hsupp : (vflip.system S).seed.support = vflip.pos '' S.seed.support :=
        vflip.support_assembly S.seed
      refine case1b_core (S := vflip.system S) (P := vflip.path P) shieldLemma htemp
        (producible_map vflip hP) (M := -m) (x_lo := x_lo) (W := X' + 1) (m := sc)
        (D := 2 * t * (X' + 2) + s + 1) ?_ ?_ (by rw [length_sys]; omega) ?_ ?_
      · rw [flip_card_tileSet, flip_ncard_seed]; exact hDc
      · intro q hq
        rw [hsupp] at hq
        obtain ⟨q', hq', rfl⟩ := hq
        rw [vflip_pos_one]
        have := (hseed q' hq').1
        omega
      · rw [flip_pathPos_one]; push_cast; linarith
      · intro b hb
        rw [flip_pathPos_zero]
        refine ⟨hlo b (by omega), ?_⟩
        have := hbXmax b (by simp; omega)
        push_cast
        omega

/-- **Row 45 — Theorem 4.6** (mrw. 2605–2844; P2 G3 with the printed constant
`K = (4|T|)^(4|T|+1)(4|σ|+6)`), in the shape consumed by node 37 (`Theorem46 Label`).  Let
`P` be producible at temperature one, every other node of `P` strictly west of its last tile,
and the last tile at least `K` east of every seed tile.  Then `P` is pumpable or fragile.
The Lemma 3.1 interface `shieldLemma` is the only extra hypothesis. -/
theorem theorem_4_6_of_shieldLemma (shieldLemma : ShieldLemmaStatement Label) (S : System 2 Label)
    (P : TypedPath 2 S.glue.interactionLaw) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P)
    (heast : ∀ z ∈ P.nodes, z ≠ P.last → z.1 0 < P.last.1 0)
    (hfar : ∀ q ∈ S.seed.support,
      (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) :
    Pumpable S P ∨ FragilePath S P := by
  classical
  set t := S.tileSet.card with ht
  set s := S.seed.support.ncard with hs
  have ht1 : 1 ≤ t := one_le_card_tileSet hP
  have hK : t + s < theorem46Bound t s := by
    unfold theorem46Bound
    have h1 : 4 * t ≤ (4 * t) ^ (4 * t + 1) := Nat.le_self_pow (by omega) _
    have h2 : 4 * t * (4 * s + 6) ≤ (4 * t) ^ (4 * t + 1) * (4 * s + 6) :=
      Nat.mul_le_mul_right _ h1
    nlinarith
  -- the unique easternmost last tile (row 45a)
  have hlast : LastUniqueEast S P := by
    refine ⟨fun q hq => by have := hfar q hq; omega, fun a ha => ?_⟩
    have hmem : pathNode P a ∈ P.nodes := by
      rw [pathNode_eq_getElem P (by omega)]; exact List.getElem_mem _
    have hne : pathNode P a ≠ P.last := by
      intro h
      have h1 : pathPos P a = pathPos P (P.nodes.length - 1) := by
        rw [← last_fst_eq, ← h]; rfl
      have := pathPos_inj P (by omega) (by omega) h1
      omega
    exact heast _ hmem hne
  -- a westernmost tile of `σ ∪ asm(P)` (row 45a, relative coordinates)
  obtain ⟨q0, hq0⟩ := S.seed_isAssembly.nonempty
  set U : Finset (Position 2) :=
    S.seed_finite.toFinset ∪ (Finset.range P.nodes.length).image (pathPos P) with hU
  obtain ⟨qs, hqsU, hqsmin⟩ := U.exists_min_image (fun p => p 0)
    ⟨q0, Finset.mem_union_left _ (S.seed_finite.mem_toFinset.2 hq0)⟩
  have hqs : qs ∈ S.seed.support ∨ ∃ a, a < P.nodes.length ∧ pathPos P a = qs := by
    rcases Finset.mem_union.1 hqsU with h | h
    · exact Or.inl (S.seed_finite.mem_toFinset.1 h)
    · obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨a, Finset.mem_range.1 ha, he⟩
  have hlo : ∀ b, b < P.nodes.length → qs 0 ≤ pathPos P b 0 := fun b hb =>
    hqsmin _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
  have hlo0 : qs 0 ≤ q0 0 :=
    hqsmin _ (Finset.mem_union_left _ (S.seed_finite.mem_toFinset.2 hq0))
  have hfar0 := hfar q0 hq0
  -- Lemma 4.3 (row 42)
  rcases lemma_4_3 shieldLemma htemp hP hlast hqs with hPF | ⟨a, hla, ha, haE, hall⟩
  · exact hPF
  obtain ⟨hEfin, hEc⟩ := exceptionalColumns_card hP
  -- relative frame
  set aR := (a - qs 0).toNat with haRdef
  set XR := (P.last.1 0 - 1 - qs 0).toNat with hXRdef
  set ER : Finset ℕ := hEfin.toFinset.image (fun c => (c - qs 0).toNat) with hERdef
  have hERc : ER.card ≤ s := Finset.card_image_le.trans
    (by rw [← Set.ncard_eq_toFinset_card _ hEfin]; exact hEc)
  have hgoodE : ∀ u : ℕ, u ∉ ER → qs 0 + u ∉ exceptionalColumns S P := by
    intro u hu hE
    exact hu (Finset.mem_image.2 ⟨qs 0 + u, hEfin.mem_toFinset.2 hE, by omega⟩)
  have hgood : ∀ u, GoodColumn aR XR ER u → ∃ sn : ℕ × ℕ,
      SpanOnColumn S P sn.1 sn.2 (qs 0 + u) ∧ SpanPointsEast P sn.1 sn.2 := by
    rintro u ⟨h1, h2, h3⟩
    obtain ⟨s', n', hsp, he⟩ := hall (qs 0 + u) (by omega) (by omega) (hgoodE u h3)
    exact ⟨(s', n'), hsp, he⟩
  choose! f hf using hgood
  set Lc : Finset (Bool × GluePort Label) :=
    (Finset.univ : Finset Bool) ×ˢ (S.tileSet.image (fun T => T east)) with hLcdef
  have hLc : Lc.card ≤ 2 * t := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left _ Finset.card_image_le
  have hcls : ∀ u, GoodColumn aR XR ER u → spanClass P (f u).1 (f u).2 ∈ Lc := by
    intro u hu
    obtain ⟨⟨⟨hvs, hvn, -⟩, -⟩, hes, hen⟩ := hf u hu
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, spanType_mem hP hvs.1 hvn.1 hes hen⟩
  have haR : aR ≤ t + s := by omega
  have hX : theorem46Bound t s ≤ XR + 1 := by omega
  rcases cone_count t s aR XR ht1 haR ER hERc (fun u => spanClass P (f u).1 (f u).2)
      (fun u => (spanHeight P (f u).1 (f u).2).toNat) Lc hLc hcls hX with
    ⟨x, y, gx, gy, hxy, hc, hh⟩ | ⟨x, hfirst, htall⟩
  · -- class repeat: Lemma 4.5 (row 44)
    obtain ⟨⟨hSx, hcx⟩, hex⟩ := hf x gx
    obtain ⟨⟨hSy, hcy⟩, hey⟩ := hf y gy
    have hh' : (spanHeight P (f x).1 (f x).2).toNat ≤ (spanHeight P (f y).1 (f y).2).toNat := hh
    have hnx := hSx.height_nonneg
    have hny := hSy.height_nonneg
    exact lemma_4_5 shieldLemma htemp hP hlast hSx hSy hex hey hc
      (by rw [← glueColumn_of_east hex.1, ← glueColumn_of_east hey.1, hcx, hcy]; omega)
      (by omega)
  · -- Case 1: a tall first occurrence
    have htall' : 4 * t ^ 2 * (x + 4 * s + 6) < (spanHeight P (f x).1 (f x).2).toNat := htall
    obtain ⟨⟨hSx, hcx⟩, hex⟩ := hf x hfirst.1
    have hax : aR ≤ x := hfirst.1.1
    -- the span on the first good column `a`
    obtain ⟨s0, n0, ⟨hS0, hc0⟩, he0⟩ := hall a le_rfl (by omega) (haE (by omega))
    have hcol0 : pathPos P s0 0 = qs 0 + aR := by
      rw [← glueColumn_of_east he0.1, hc0]; omega
    have hcolc : pathPos P (f x).1 0 = qs 0 + x := by
      rw [← glueColumn_of_east hex.1, hcx]
    by_cases hup : (f x).1 ≤ (f x).2
    · exact case1_up shieldLemma htemp hP hlast hlo hS0.1 he0.1 hcol0 haR hax hSx hex.1 hex.2
        hcolc hup htall'
    · apply pumpableOrFragile_of_map vflip
      refine case1_up (S := vflip.system S) (P := vflip.path P) shieldLemma htemp
        (producible_map vflip hP) (flip_lastUniqueEast hlast) (x_lo := qs 0) ?_
        (flip_glueVisible_north hS0.2.1) (flip_gluePoints_east he0.2) ?_ ?_ hax
        (flip_isSpan hSx) (flip_gluePoints_east hex.2) (flip_gluePoints_east hex.1) ?_
        (by omega) ?_
      · intro b hb
        rw [flip_pathPos_zero]
        exact hlo b (by rw [length_sys] at hb; exact hb)
      · rw [flip_pathPos_zero, span_x_eq hS0 he0.1 he0.2]; exact hcol0
      · rw [flip_card_tileSet, flip_ncard_seed]; exact haR
      · rw [flip_pathPos_zero, span_x_eq hSx hex.1 hex.2]; exact hcolc
      · rw [flip_card_tileSet, flip_ncard_seed, flip_spanHeight]; exact htall'

/-- **Row 45, node-37 form.**  The body of `Theorem46 Label` (branch `lean/mrw20-sl4`,
`Tile/MRW20/Main.lean`, line 220) verbatim, from the Lemma 3.1 interface. -/
theorem theorem_4_6_forall_of_shieldLemma (shieldLemma : ShieldLemmaStatement Label) :
    ∀ (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw),
      S.TemperatureOne → ProduciblePath S P →
      (∀ z ∈ P.nodes, z ≠ P.last → z.1 0 < P.last.1 0) →
      (∀ q ∈ S.seed.support,
        (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) →
      Pumpable S P ∨ FragilePath S P :=
  fun S P htemp hP heast hfar => theorem_4_6_of_shieldLemma shieldLemma S P htemp hP heast hfar

end MRW20

end Tile



end

theorem solution.{u} {Label : Type u} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw)
    (htemperature : S.TemperatureOne) (hP : Tile.MRW20.ProduciblePath S P)
    (heast : ∀ z ∈ P.nodes, z ≠ P.last → z.1 0 < P.last.1 0)
    (hfar : ∀ q ∈ S.seed.support,
      (Tile.MRW20.theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) :
    Tile.MRW20.Pumpable S P ∨ Tile.MRW20.FragilePath S P :=
  Tile.MRW20.theorem_4_6_forall_of_shieldLemma MRW20.lemma_3_1 S P htemperature hP heast hfar
