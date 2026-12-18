-- Prove2me | solution 1 for ColourApproxDecode.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:44:45.913512+00:00
-- url     : https://prove2.me/submissions/ead795f1-fea9-4b76-808c-dc09bfcb215b

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree
import Theorems.hex_b0.hex_ee.Thm_ColourApproxDecode_lemma_5
import Theorems.hex_7d.hex_bb.Thm_ColourApproxDecode_lemma_8

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ColourApproxDecode

namespace CAD10

lemma mem_syndrome_iff (X : Finset Tri) (p : Node) :
    p ∈ syndrome X ↔ (X.filter (fun t => p ∈ verts t)).card % 2 = 1 := by
  unfold syndrome incidence
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hpos : 0 < (X.filter (fun t => p ∈ verts t)).card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ht
    exact Finset.mem_biUnion.mpr ⟨t, ht.1, ht.2⟩

lemma card_symmDiff_mod (A B : Finset Tri) : (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  classical
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have h2 := Finset.card_sdiff_add_card_inter A B
  have h3 := Finset.card_sdiff_add_card_inter B A
  rw [h1, Finset.card_union_of_disjoint hd]
  rw [Finset.inter_comm] at h3
  omega

lemma syndrome_symmDiff (X Y : Finset Tri) :
    syndrome (symmDiff X Y) = symmDiff (syndrome X) (syndrome Y) := by
  ext p
  rw [Finset.mem_symmDiff, mem_syndrome_iff, mem_syndrome_iff, mem_syndrome_iff]
  have : (symmDiff X Y).filter (fun t => p ∈ verts t) =
      symmDiff (X.filter (fun t => p ∈ verts t)) (Y.filter (fun t => p ∈ verts t)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [this, card_symmDiff_mod]
  omega

lemma syndrome_single (t : Tri) : syndrome {t} = verts t := by
  ext p
  rw [mem_syndrome_iff]
  by_cases hp : p ∈ verts t
  · rw [Finset.filter_singleton, if_pos hp]
    simp [hp]
  · rw [Finset.filter_singleton, if_neg hp]
    simp [hp]

lemma syndrome_empty : syndrome (∅ : Finset Tri) = ∅ := by
  ext p
  simp [syndrome]

lemma mem_of_mem_symmDiff {A B : Finset Tri} {t : Tri} (h : t ∈ symmDiff A B) : t ∈ A ∨ t ∈ B := by
  rw [Finset.mem_symmDiff] at h
  tauto

lemma card_symmDiff_le' (A B : Finset Tri) : (symmDiff A B).card ≤ A.card + B.card := by
  classical
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [h1]
  refine (Finset.card_union_le _ _).trans ?_
  exact Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card Finset.sdiff_subset)

/-- Translation of nodes and faces. -/
def trN (w : ℤ × ℤ) (p : Node) : Node := (p.1 + w.1, p.2 + w.2)
def trT (w : ℤ × ℤ) (t : Tri) : Tri := (t.1, (t.2.1 + w.1, t.2.2 + w.2))

lemma mem_verts_trT (w : ℤ × ℤ) (t : Tri) (p : Node) :
    p ∈ verts (trT w t) ↔ ((p.1 - w.1, p.2 - w.2) : Node) ∈ verts t := by
  obtain ⟨c, u, v⟩ := t
  obtain ⟨p1, p2⟩ := p
  cases c <;>
  · simp only [trT, verts, QECDecodingHardness.AllThree.triangleVertices, Bool.false_eq_true,
      if_false, if_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor <;> intro h <;> omega

lemma trT_injective (w : ℤ × ℤ) : Function.Injective (trT w) := by
  intro t1 t2 h
  obtain ⟨c1, u1, v1⟩ := t1
  obtain ⟨c2, u2, v2⟩ := t2
  simp only [trT, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1
  simp only [Prod.mk.injEq, true_and]
  exact ⟨by omega, by omega⟩

lemma syndrome_image_trT (w : ℤ × ℤ) (F : Finset Tri) :
    syndrome (F.image (trT w)) = (syndrome F).image (trN w) := by
  ext p
  rw [mem_syndrome_iff, Finset.mem_image]
  have hfil : (F.image (trT w)).filter (fun t => p ∈ verts t) =
      (F.filter (fun t => ((p.1 - w.1, p.2 - w.2) : Node) ∈ verts t)).image (trT w) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨t0, ht0, rfl⟩, hp⟩
      exact ⟨t0, Finset.mem_filter.mpr ⟨ht0, (mem_verts_trT w t0 p).mp hp⟩, rfl⟩
    · rintro ⟨t0, ht0', rfl⟩
      rw [Finset.mem_filter] at ht0'
      exact ⟨⟨t0, ht0'.1, rfl⟩, (mem_verts_trT w t0 p).mpr ht0'.2⟩
  rw [hfil, Finset.card_image_of_injective _ (trT_injective w), ← mem_syndrome_iff]
  constructor
  · intro h
    exact ⟨_, h, by simp [trN]⟩
  · rintro ⟨q, hq, rfl⟩
    simpa [trN] using hq

/-- Concrete defect moves. -/
def mL0 : Finset Tri := {(true, (-1, 0)), (false, (-1, 1)), (false, (-1, 2)), (true, (-1, 2))}
def mR0 : Finset Tri := {(false, (0, 0)), (true, (0, 0)), (true, (0, 1)), (false, (0, 2))}

lemma syndrome_mL0 : syndrome mL0 = {((0 : ℤ), (0 : ℤ)), (0, 3)} := by decide
lemma syndrome_mR0 : syndrome mR0 = {((0 : ℤ), (0 : ℤ)), (0, 3)} := by decide
lemma card_mL0 : mL0.card = 4 := by decide
lemma card_mR0 : mR0.card = 4 := by decide
lemma nodes_mL0 : ∀ t ∈ mL0, ∀ q ∈ verts t, (q.1 = -1 ∨ q.1 = 0) ∧ 0 ≤ q.2 ∧ q.2 ≤ 3 := by decide
lemma nodes_mR0 : ∀ t ∈ mR0, ∀ q ∈ verts t, (q.1 = 0 ∨ q.1 = 1) ∧ 0 ≤ q.2 ∧ q.2 ≤ 3 := by decide

/-- Moving a defect from `(x, y)` to `(x, y + 3)` with faces in columns `x - 1, x` (`L`) or
`x, x + 1` (`R`). -/
def moveL (x y : ℤ) : Finset Tri := mL0.image (trT (x, y))
def moveR (x y : ℤ) : Finset Tri := mR0.image (trT (x, y))

lemma pair_symmDiff (a b : Node) (h : a ≠ b) : ({a, b} : Finset Node) = symmDiff {a} {b} := by
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_symmDiff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, Ne.symm h⟩
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inl h1
    · exact Or.inr h1

lemma syndrome_moveL (x y : ℤ) :
    syndrome (moveL x y) = symmDiff {((x, y) : Node)} {((x, y + 3) : Node)} := by
  unfold moveL
  rw [syndrome_image_trT, syndrome_mL0]
  rw [← pair_symmDiff _ _ (by simp)]
  simp only [trN, Finset.image_insert, Finset.image_singleton, zero_add]
  rw [add_comm (3 : ℤ) y]

lemma syndrome_moveR (x y : ℤ) :
    syndrome (moveR x y) = symmDiff {((x, y) : Node)} {((x, y + 3) : Node)} := by
  unfold moveR
  rw [syndrome_image_trT, syndrome_mR0]
  rw [← pair_symmDiff _ _ (by simp)]
  simp only [trN, Finset.image_insert, Finset.image_singleton, zero_add]
  rw [add_comm (3 : ℤ) y]

lemma nodes_moveL (x y : ℤ) : ∀ t ∈ moveL x y, ∀ q ∈ verts t,
    (q.1 = x - 1 ∨ q.1 = x) ∧ y ≤ q.2 ∧ q.2 ≤ y + 3 := by
  intro t ht q hq
  unfold moveL at ht
  rw [Finset.mem_image] at ht
  obtain ⟨t0, ht0, rfl⟩ := ht
  rw [mem_verts_trT] at hq
  have := nodes_mL0 t0 ht0 _ hq
  simp only at this
  omega

lemma nodes_moveR (x y : ℤ) : ∀ t ∈ moveR x y, ∀ q ∈ verts t,
    (q.1 = x ∨ q.1 = x + 1) ∧ y ≤ q.2 ∧ q.2 ≤ y + 3 := by
  intro t ht q hq
  unfold moveR at ht
  rw [Finset.mem_image] at ht
  obtain ⟨t0, ht0, rfl⟩ := ht
  rw [mem_verts_trT] at hq
  have := nodes_mR0 t0 ht0 _ hq
  simp only at this
  omega

lemma card_moveL (x y : ℤ) : (moveL x y).card ≤ 4 := by
  unfold moveL; exact (Finset.card_image_le).trans (by rw [card_mL0])

lemma card_moveR (x y : ℤ) : (moveR x y).card ≤ 4 := by
  unfold moveR; exact (Finset.card_image_le).trans (by rw [card_mR0])

/-- Iterated moves (`k` steps upward from `(x, y)`). -/
def pathN (isL : Bool) (x y : ℤ) : ℕ → Finset Tri
  | 0 => ∅
  | k + 1 => symmDiff (pathN isL x y k) (if isL then moveL x (y + 3 * k) else moveR x (y + 3 * k))

lemma syndrome_pathN (isL : Bool) (x y : ℤ) (k : ℕ) :
    syndrome (pathN isL x y k) = symmDiff {((x, y) : Node)} {((x, y + 3 * k) : Node)} := by
  induction k with
  | zero => simp [pathN, syndrome_empty]
  | succ k ih =>
    rw [pathN, syndrome_symmDiff, ih]
    have hm : syndrome (if isL then moveL x (y + 3 * k) else moveR x (y + 3 * k)) =
        symmDiff {((x, y + 3 * k) : Node)} {((x, y + 3 * k + 3) : Node)} := by
      cases isL
      · simp only [Bool.false_eq_true, if_false]; exact syndrome_moveR _ _
      · simp only [if_true]; exact syndrome_moveL _ _
    rw [hm, symmDiff_assoc, ← symmDiff_assoc {((x, y + 3 * k) : Node)}, symmDiff_self,
      bot_symmDiff]
    congr 2
    push_cast
    ring

lemma card_pathN (isL : Bool) (x y : ℤ) (k : ℕ) : (pathN isL x y k).card ≤ 4 * k := by
  induction k with
  | zero => simp [pathN]
  | succ k ih =>
    rw [pathN]
    refine (card_symmDiff_le' _ _).trans ?_
    have : (if isL then moveL x (y + 3 * k) else moveR x (y + 3 * k)).card ≤ 4 := by
      cases isL
      · simp only [Bool.false_eq_true, if_false]; exact card_moveR _ _
      · simp only [if_true]; exact card_moveL _ _
    omega

lemma nodes_pathN (isL : Bool) (x y : ℤ) (k : ℕ) : ∀ t ∈ pathN isL x y k, ∀ q ∈ verts t,
    (if isL then (q.1 = x - 1 ∨ q.1 = x) else (q.1 = x ∨ q.1 = x + 1)) ∧
      y ≤ q.2 ∧ q.2 ≤ y + 3 * k := by
  induction k with
  | zero => intro t ht; simp [pathN] at ht
  | succ k ih =>
    intro t ht q hq
    rw [pathN] at ht
    rcases mem_of_mem_symmDiff ht with ht | ht
    · obtain ⟨h1, h2, h3⟩ := ih t ht q hq
      refine ⟨h1, h2, by push_cast; linarith⟩
    · cases isL
      · simp only [Bool.false_eq_true, if_false] at ht ⊢
        have := nodes_moveR x _ t ht q hq
        refine ⟨this.1, by linarith [this.2.1], by push_cast; linarith [this.2.2]⟩
      · simp only [if_true] at ht ⊢
        have := nodes_moveL x _ t ht q hq
        refine ⟨this.1, by linarith [this.2.1], by push_cast; linarith [this.2.2]⟩

/-- A signed path moving a defect from `(x, y)` to `(x, y + 3q)`. -/
def pathZ (isL : Bool) (x y q : ℤ) : Finset Tri :=
  if 0 ≤ q then pathN isL x y q.toNat else pathN isL x (y + 3 * q) (-q).toNat

lemma syndrome_pathZ (isL : Bool) (x y q : ℤ) :
    syndrome (pathZ isL x y q) = symmDiff {((x, y) : Node)} {((x, y + 3 * q) : Node)} := by
  unfold pathZ
  split_ifs with hq
  · rw [syndrome_pathN, Int.toNat_of_nonneg hq]
  · rw [syndrome_pathN, Int.toNat_of_nonneg (by omega), symmDiff_comm]
    congr 2
    ring

lemma card_pathZ (isL : Bool) (x y q : ℤ) : ((pathZ isL x y q).card : ℤ) ≤ 4 * |q| := by
  unfold pathZ
  split_ifs with hq
  · have := card_pathN isL x y q.toNat
    rw [abs_of_nonneg hq]
    have h2 : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq
    have : ((pathN isL x y q.toNat).card : ℤ) ≤ 4 * (q.toNat : ℤ) := by exact_mod_cast this
    linarith
  · have := card_pathN isL x (y + 3 * q) (-q).toNat
    rw [abs_of_neg (by omega)]
    have h2 : (((-q).toNat : ℕ) : ℤ) = -q := Int.toNat_of_nonneg (by omega)
    have : ((pathN isL x (y + 3 * q) (-q).toNat).card : ℤ) ≤ 4 * ((-q).toNat : ℤ) := by
      exact_mod_cast this
    linarith

lemma nodes_pathZ (isL : Bool) (x y q : ℤ) : ∀ t ∈ pathZ isL x y q, ∀ p ∈ verts t,
    (if isL then (p.1 = x - 1 ∨ p.1 = x) else (p.1 = x ∨ p.1 = x + 1)) ∧
      min y (y + 3 * q) ≤ p.2 ∧ p.2 ≤ max y (y + 3 * q) := by
  intro t ht p hp
  unfold pathZ at ht
  split_ifs at ht with hq
  · obtain ⟨h1, h2, h3⟩ := nodes_pathN isL x y q.toNat t ht p hp
    rw [Int.toNat_of_nonneg hq] at h3
    exact ⟨h1, le_trans (min_le_left _ _) h2, le_trans h3 (le_max_right _ _)⟩
  · obtain ⟨h1, h2, h3⟩ := nodes_pathN isL x (y + 3 * q) (-q).toNat t ht p hp
    rw [Int.toNat_of_nonneg (by omega)] at h3
    exact ⟨h1, le_trans (min_le_right _ _) h2, le_trans (by linarith) (le_max_left _ _)⟩

end CAD10

namespace CAD10

lemma symmDiff_six (a b c a' b' c' : Finset Node) :
    symmDiff (symmDiff (symmDiff (symmDiff (symmDiff a' b') c') (symmDiff a a')) (symmDiff b b'))
      (symmDiff c c') = symmDiff (symmDiff a b) c := by
  ext x
  simp only [Finset.mem_symmDiff]
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> by_cases hc : x ∈ c <;>
    by_cases ha' : x ∈ a' <;> by_cases hb' : x ∈ b' <;> by_cases hc' : x ∈ c' <;>
    simp [ha, hb, hc, ha', hb', hc']

lemma triple_symmDiff (p q r : Node) (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) :
    ({p, q, r} : Finset Node) = symmDiff (symmDiff {p} {q}) {r} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_symmDiff]
  by_cases hp : x = p <;> by_cases hq : x = q <;> by_cases hr : x = r <;> simp_all

lemma ediv_eq_of_bounds (x d a : ℤ) (hd : 0 < d) (h1 : a * d ≤ x) (h2 : x < (a + 1) * d) :
    x / d = a := by
  have : x = (x - a * d) + d * a := by ring
  rw [this, Int.add_mul_ediv_left _ _ hd.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]
  ring

lemma ediv_ediv' (x : ℤ) (A B : ℕ) :
    x / (2 ^ A : ℤ) / (2 ^ B : ℤ) = x / (2 ^ (A + B) : ℤ) := by
  rw [Int.ediv_ediv_of_nonneg (by positivity), pow_add]

/-- Choice of the target portal row. -/
lemma exists_target (K D B0 : ℤ) (hD : 2 ≤ D) (hDK : D ∣ K) (hK : 0 < K) (hB0 : 0 ≤ B0 ∧ B0 < K) :
    ∃ T : ℤ, 0 ≤ T ∧ T < K ∧ (D ∣ T ∨ T = K - 1) ∧ 2 * |T - B0| ≤ D := by
  set r := B0 % D with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < D := Int.emod_lt_of_pos _ (by omega)
  have hdec : B0 = D * (B0 / D) + r := (Int.mul_ediv_add_emod B0 D).symm
  have hdvd1 : D ∣ B0 - r := ⟨B0 / D, by linarith⟩
  have hq0 : 0 ≤ B0 / D := Int.ediv_nonneg hB0.1 (by omega)
  have hmul : 0 ≤ D * (B0 / D) := mul_nonneg (by omega) hq0
  by_cases h2r : 2 * r ≤ D
  · refine ⟨B0 - r, by omega, by omega, Or.inl hdvd1, ?_⟩
    rw [show B0 - r - B0 = -r by ring, abs_neg, abs_of_nonneg hr0]
    exact h2r
  · by_cases hlt : B0 - r + D < K
    · refine ⟨B0 - r + D, by omega, hlt, Or.inl (dvd_add hdvd1 (dvd_refl D)), ?_⟩
      rw [show B0 - r + D - B0 = D - r by ring, abs_of_nonneg (by omega)]
      omega
    · refine ⟨K - 1, by omega, by omega, Or.inr rfl, ?_⟩
      rw [abs_of_nonneg (by omega)]
      omega

end CAD10

namespace CAD10

lemma path_ok (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (m i : ℕ) (hi : i + 2 ≤ ℓ) (K X Ak yb a b : ℤ)
    (hK : K = 2 ^ (ℓ - 1 - (i + 1))) (hAk : Ak = (a + 1) * K)
    (ha : 0 ≤ a ∧ a + 1 < 2 ^ (i + 1)) (hb : 0 ≤ b ∧ b < 2 ^ (i + 1))
    (hleft : ∀ p : Node, (p.1 = X - 2 ∨ p.1 = X - 1) → yb ≤ p.2 → p.2 < yb + 4 * K →
      InR0 ℓ o p ∧ rhombusIdx ℓ o (i + 1) p = (a, b) ∧
        (tileIdx o p).1 = Ak - 1 ∧ (tileIdx o p).2 % K = (p.2 - yb) / 4)
    (hright : ∀ p : Node, (p.1 = X ∨ p.1 = X + 1) → yb ≤ p.2 → p.2 < yb + 4 * K →
      InR0 ℓ o p ∧ rhombusIdx ℓ o (i + 1) p = (a + 1, b) ∧
        (tileIdx o p).1 = Ak ∧ (tileIdx o p).2 % K = (p.2 - yb) / 4)
    (f : Tri) (nL nR : Node) (hnL : nL ∈ verts f)
    (hnLi : InR0 ℓ o nL ∧ rhombusIdx ℓ o (i + 1) nL = (a, b)) (hnR : nR ∈ verts f)
    (hnRi : InR0 ℓ o nR ∧ rhombusIdx ℓ o (i + 1) nR = (a + 1, b))
    (n : Node) (l : Bool) (q : ℤ) (hcol : n.1 = if l then X - 1 else X)
    (hrb : yb ≤ min n.2 (n.2 + 3 * q) ∧ max n.2 (n.2 + 3 * q) < yb + 4 * K) :
    ∀ t ∈ pathZ l n.1 n.2 q, (∀ j : ℕ, j + 2 ≤ ℓ → ¬ IsForbidden ℓ o (2 ^ m) j t) ∧
      (∀ p ∈ verts t, InR0 ℓ o p ∧ ∃ q' ∈ verts f, InR0 ℓ o q' ∧
        rhombusIdx ℓ o (i + 1) p = rhombusIdx ℓ o (i + 1) q') := by
  intro t ht
  have hnodes := nodes_pathZ l n.1 n.2 q t ht
  cases l with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hcol hnodes
    have hn : ∀ p ∈ verts t, InR0 ℓ o p ∧ rhombusIdx ℓ o (i + 1) p = (a + 1, b) ∧
        (tileIdx o p).1 = Ak := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hnodes p hp
      have := hright p (by rw [hcol] at h1; exact h1) (le_trans hrb.1 h2)
        (lt_of_le_of_lt h3 hrb.2)
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    refine ⟨?_, fun p hp => ⟨(hn p hp).1, nR, hnR, hnRi.1, by rw [(hn p hp).2.1, hnRi.2]⟩⟩
    apply ColourApproxDecode.lemma_8 ℓ hℓ o (2 ^ m) ⟨m, rfl⟩ (i + 1) (by omega) (a + 1) b
      ⟨by omega, ha.2⟩ hb 2 t
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hn p hp
    refine ⟨h1, h2, ?_⟩
    show (tileIdx o p).1 = (a + 1) * 2 ^ (ℓ - 1 - (i + 1))
    rw [← hK, h3, hAk]
  | true =>
    simp only [if_true] at hcol hnodes
    have hn : ∀ p ∈ verts t, InR0 ℓ o p ∧ rhombusIdx ℓ o (i + 1) p = (a, b) ∧
        (tileIdx o p).1 = Ak - 1 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hnodes p hp
      have h1' : p.1 = X - 2 ∨ p.1 = X - 1 := by
        rw [hcol] at h1
        rcases h1 with h | h
        · left; rw [h]; ring
        · right; exact h
      have := hleft p h1' (le_trans hrb.1 h2) (lt_of_le_of_lt h3 hrb.2)
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    refine ⟨?_, fun p hp => ⟨(hn p hp).1, nL, hnL, hnLi.1, by rw [(hn p hp).2.1, hnLi.2]⟩⟩
    apply ColourApproxDecode.lemma_8 ℓ hℓ o (2 ^ m) ⟨m, rfl⟩ (i + 1) (by omega) a b
      ⟨ha.1, by omega⟩ hb 3 t
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hn p hp
    refine ⟨h1, h2, ?_⟩
    show (tileIdx o p).1 = a * 2 ^ (ℓ - 1 - (i + 1)) + 2 ^ (ℓ - 1 - (i + 1)) - 1
    rw [← hK, h3, hAk]
    ring

end CAD10

namespace CAD10

lemma nest (ℓ : ℕ) (o : ℤ × ℤ) {n n' : ℕ} (hn' : n' ≤ n) (hn : n ≤ ℓ + 1) {p q : Node}
    (h : rhombusIdx ℓ o n p = rhombusIdx ℓ o n q) : rhombusIdx ℓ o n' p = rhombusIdx ℓ o n' q := by
  have hnest : ∀ x : ℤ, x / (2 : ℤ) ^ (ℓ + 1 - n') =
      x / (2 : ℤ) ^ (ℓ + 1 - n) / (2 : ℤ) ^ (n - n') := by
    intro x
    rw [ediv_ediv', show ℓ + 1 - n + (n - n') = ℓ + 1 - n' by omega]
  simp only [rhombusIdx, Prod.mk.injEq] at h ⊢
  rw [hnest, hnest (p.2 - o.2), hnest (q.1 - o.1), hnest (q.2 - o.2), h.1, h.2]
  exact ⟨rfl, rfl⟩

lemma tile_bounds (ℓ : ℕ) (o : ℤ × ℤ) (hℓ : 1 ≤ ℓ) {q : Node} (hq : InR0 ℓ o q) :
    (0 ≤ (q.1 - o.1) / 4 ∧ (q.1 - o.1) / 4 < 2 ^ (ℓ - 1)) ∧
      (0 ≤ (q.2 - o.2) / 4 ∧ (q.2 - o.2) / 4 < 2 ^ (ℓ - 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hL : (2 : ℤ) * 2 ^ ℓ = 4 * 2 ^ (ℓ - 1) := by
    rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨⟨Int.ediv_nonneg (by linarith) (by norm_num), ?_⟩,
    ⟨Int.ediv_nonneg (by linarith) (by norm_num), ?_⟩⟩
  · rw [Int.ediv_lt_iff_lt_mul (by norm_num)]; linarith
  · rw [Int.ediv_lt_iff_lt_mul (by norm_num)]; linarith

lemma row_calc (o : ℤ × ℤ) (K yb Bk b : ℤ) (hK : 0 < K) (hyb : yb = o.2 + 4 * Bk)
    (hbK : b * (4 * K) = 4 * Bk) (p2 : ℤ) (h1 : yb ≤ p2) (h2 : p2 < yb + 4 * K) :
    (p2 - o.2) / (4 * K) = b ∧ (p2 - o.2) / 4 % K = (p2 - yb) / 4 := by
  have e : p2 - o.2 = (p2 - yb) + 4 * Bk := by rw [hyb]; ring
  constructor
  · apply ediv_eq_of_bounds _ _ _ (by positivity)
    · rw [hbK]; linarith
    · have : (b + 1) * (4 * K) = 4 * Bk + 4 * K := by rw [add_mul, hbK]; ring
      rw [this]; linarith
  · have hBkK : Bk = b * K := by linarith
    rw [e, show (p2 - yb) + 4 * Bk = (p2 - yb) + 4 * (b * K) by rw [hBkK],
      Int.add_mul_ediv_left _ _ (by norm_num), Int.add_mul_emod_self_right]
    apply Int.emod_eq_of_lt (Int.ediv_nonneg (by linarith) (by norm_num))
    rw [Int.ediv_lt_iff_lt_mul (by norm_num)]; linarith

lemma left_node (ℓ : ℕ) (o : ℤ × ℤ) {i : ℕ} (K X yb Ak Bk a b : ℤ) (hK2 : 2 ≤ K)
    (hX : X = o.1 + 4 * Ak) (hyb : yb = o.2 + 4 * Bk) (hAkK : K ≤ Ak) (hBk0 : 0 ≤ Bk)
    (hAkL : 4 * (Ak + K) ≤ 2 * 2 ^ ℓ) (hBkL : 4 * (Bk + K) ≤ 2 * 2 ^ ℓ)
    (haK : a * (4 * K) = 4 * Ak - 4 * K) (hbK : b * (4 * K) = 4 * Bk)
    (hidx : (2 : ℤ) ^ (ℓ + 1 - (i + 1)) = 4 * K) :
    ∀ p : Node, (p.1 = X - 2 ∨ p.1 = X - 1) → yb ≤ p.2 → p.2 < yb + 4 * K →
      InR0 ℓ o p ∧ rhombusIdx ℓ o (i + 1) p = (a, b) ∧
        (tileIdx o p).1 = Ak - 1 ∧ (tileIdx o p).2 % K = (p.2 - yb) / 4 := by
  intro p hpx h1 h2
  obtain ⟨hr1, hr2⟩ := row_calc o K yb Bk b (by linarith) hyb hbK p.2 h1 h2
  have hx1 : 4 * Ak - 2 ≤ p.1 - o.1 := by rcases hpx with h | h <;> rw [h, hX] <;> linarith
  have hx2 : p.1 - o.1 ≤ 4 * Ak - 1 := by rcases hpx with h | h <;> rw [h, hX] <;> linarith
  refine ⟨⟨by linarith, by linarith, by rw [hyb] at h1; linarith, by rw [hyb] at h2; linarith⟩,
    ?_, ?_, hr2⟩
  · simp only [rhombusIdx, hidx, Prod.mk.injEq]
    refine ⟨ediv_eq_of_bounds _ _ _ (by positivity) ?_ ?_, hr1⟩
    · rw [haK]; linarith
    · have : (a + 1) * (4 * K) = 4 * Ak := by rw [add_mul, haK]; ring
      rw [this]; linarith
  · simp only [tileIdx]
    apply ediv_eq_of_bounds _ _ _ (by norm_num) <;> linarith

lemma right_node (ℓ : ℕ) (o : ℤ × ℤ) {i : ℕ} (K X yb Ak Bk a b : ℤ) (hK2 : 2 ≤ K)
    (hX : X = o.1 + 4 * Ak) (hyb : yb = o.2 + 4 * Bk) (hAkK : K ≤ Ak) (hBk0 : 0 ≤ Bk)
    (hAkL : 4 * (Ak + K) ≤ 2 * 2 ^ ℓ) (hBkL : 4 * (Bk + K) ≤ 2 * 2 ^ ℓ)
    (haK : a * (4 * K) = 4 * Ak - 4 * K) (hbK : b * (4 * K) = 4 * Bk)
    (hidx : (2 : ℤ) ^ (ℓ + 1 - (i + 1)) = 4 * K) :
    ∀ p : Node, (p.1 = X ∨ p.1 = X + 1) → yb ≤ p.2 → p.2 < yb + 4 * K →
      InR0 ℓ o p ∧ rhombusIdx ℓ o (i + 1) p = (a + 1, b) ∧
        (tileIdx o p).1 = Ak ∧ (tileIdx o p).2 % K = (p.2 - yb) / 4 := by
  intro p hpx h1 h2
  obtain ⟨hr1, hr2⟩ := row_calc o K yb Bk b (by linarith) hyb hbK p.2 h1 h2
  have hx1 : 4 * Ak ≤ p.1 - o.1 := by rcases hpx with h | h <;> rw [h, hX] <;> linarith
  have hx2 : p.1 - o.1 ≤ 4 * Ak + 1 := by rcases hpx with h | h <;> rw [h, hX] <;> linarith
  refine ⟨⟨by linarith, by linarith, by rw [hyb] at h1; linarith, by rw [hyb] at h2; linarith⟩,
    ?_, ?_, hr2⟩
  · simp only [rhombusIdx, hidx, Prod.mk.injEq]
    refine ⟨ediv_eq_of_bounds _ _ _ (by positivity) ?_ ?_, hr1⟩
    · have : (a + 1) * (4 * K) = 4 * Ak := by rw [add_mul, haK]; ring
      rw [this]; linarith
    · have : (a + 1 + 1) * (4 * K) = 4 * Ak + 4 * K := by rw [add_mul, add_mul, haK]; ring
      rw [this]; linarith
  · simp only [tileIdx]
    apply ediv_eq_of_bounds _ _ _ (by norm_num) <;> linarith

open Classical in
lemma vcore (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) (i : ℕ) (hi : i + 2 ≤ ℓ)
    (K S X : ℤ) (hK : K = 2 ^ (ℓ - 1 - (i + 1))) (hS : S = 2 ^ (ℓ + 1 - (i + 1)))
    (hMK : ¬ K ≤ M)
    (a b : ℤ) (ha : 0 ≤ a ∧ a + 1 < 2 ^ (i + 1)) (hb : 0 ≤ b ∧ b < 2 ^ (i + 1))
    (hX : X = o.1 + (a + 1) * S)
    (c : Bool) (v : ℤ)
    (hv : o.2 + b * S ≤ v ∧ v + 1 < o.2 + (b + 1) * S)
    (n1 n2 n3 : Node) (l1 l2 l3 : Bool)
    (hverts : ∀ Δ : ℤ, verts (c, (X - 1, v + Δ)) =
      {trN (0, Δ) n1, trN (0, Δ) n2, trN (0, Δ) n3})
    (hdist : n1 ≠ n2 ∧ n1 ≠ n3 ∧ n2 ≠ n3)
    (hcol1 : n1.1 = if l1 then X - 1 else X) (hcol2 : n2.1 = if l2 then X - 1 else X)
    (hcol3 : n3.1 = if l3 then X - 1 else X)
    (hrow1 : n1.2 = v ∨ n1.2 = v + 1) (hrow2 : n2.2 = v ∨ n2.2 = v + 1)
    (hrow3 : n3.2 = v ∨ n3.2 = v + 1)
    (nL nR : Node) (hnL : nL ∈ verts (c, (X - 1, v)) ∧ nL.1 = X - 1 ∧ (nL.2 = v ∨ nL.2 = v + 1))
    (hnR : nR ∈ verts (c, (X - 1, v)) ∧ nR.1 = X ∧ (nR.2 = v ∨ nR.2 = v + 1))
    (hmin : ∀ j < i, ¬ IsBoundaryErr ℓ o j (c, (X - 1, v))) :
    ∃ Ef : Finset Tri, IsPortalRespecting ℓ o M Ef ∧
      syndrome Ef = verts (c, (X - 1, v)) ∧
      (Ef.card : ℝ) ≤ 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) ∧
      ∀ t ∈ Ef, ∀ p ∈ verts t, InR0 ℓ o p ∧
        ∃ q ∈ verts (c, (X - 1, v)), InR0 ℓ o q ∧
          rhombusIdx ℓ o (i + 1) p = rhombusIdx ℓ o (i + 1) q := by
  -- scales
  have hKpos : 0 < K := by rw [hK]; positivity
  have hS4 : S = 4 * K := by
    rw [hS, hK, show ℓ + 1 - (i + 1) = (ℓ - 1 - (i + 1)) + 2 by omega, pow_add]; ring
  have hSL : (2 : ℤ) ^ (i + 1) * S = 2 * 2 ^ ℓ := by
    rw [hS, ← pow_add, show i + 1 + (ℓ + 1 - (i + 1)) = ℓ + 1 by omega, pow_succ]; ring
  obtain ⟨m, rfl⟩ := hM
  have hm : m < ℓ - 1 - (i + 1) := by
    by_contra hc
    push Not at hc
    apply hMK
    rw [hK]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hc
  set D : ℤ := 2 ^ (ℓ - 1 - (i + 1) - m) with hDdef
  have hKD : K = D * 2 ^ m := by
    rw [hK, hDdef, ← pow_add]; congr 1; omega
  have hKdivM : K / (((2 ^ m : ℕ) : ℤ)) = D := by
    push_cast
    rw [hKD, Int.mul_ediv_cancel _ (by positivity)]
  have hD2 : 2 ≤ D := by
    rw [hDdef]
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (ℓ - 1 - (i + 1) - m) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hDK : D ∣ K := ⟨2 ^ m, hKD⟩
  set yb := o.2 + b * S with hyb
  have hv' : yb ≤ v ∧ v + 1 < yb + 4 * K := by
    constructor
    · exact hv.1
    · have h := hv.2
      have e1 : o.2 + (b + 1) * S = yb + 4 * K := by rw [hyb, hS4]; ring
      linarith
  -- the current tile row and the target portal row
  set w := v - yb with hw
  have hw0 : 0 ≤ w := by omega
  have hw1 : w + 1 < 4 * K := by omega
  set B0 := w / 4 with hB0
  have hB0b : 0 ≤ B0 ∧ B0 < K := by
    refine ⟨Int.ediv_nonneg hw0 (by norm_num), ?_⟩
    rw [hB0, Int.ediv_lt_iff_lt_mul (by norm_num)]; linarith
  have hw4 : 4 * B0 ≤ w ∧ w < 4 * B0 + 4 := by
    have := Int.mul_ediv_add_emod w 4
    have h1 := Int.emod_nonneg w (by norm_num : (4 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos w (by norm_num : (0 : ℤ) < 4)
    constructor <;> linarith
  obtain ⟨T, hT0, hTK, hTport, hTdist⟩ := exists_target K D B0 hD2 hDK hKpos hB0b
  set Δ := 4 * T - w + (w - 4 * T) % 3 with hΔ
  have hr0 := Int.emod_nonneg (w - 4 * T) (by norm_num : (3 : ℤ) ≠ 0)
  have hr1 := Int.emod_lt_of_pos (w - 4 * T) (by norm_num : (0 : ℤ) < 3)
  have hΔ3 : Δ % 3 = 0 := by
    have := Int.mul_ediv_add_emod (w - 4 * T) 3
    rw [hΔ]
    omega
  set q := Δ / 3 with hq
  have hΔq : Δ = 3 * q := by
    have := Int.mul_ediv_add_emod Δ 3
    rw [hΔ3] at this
    linarith
  have hfrow : yb + 4 * T ≤ v + Δ ∧ v + Δ + 1 ≤ yb + 4 * T + 3 := by
    constructor <;> omega
  have hT2 : -D ≤ 2 * (T - B0) ∧ 2 * (T - B0) ≤ D := by
    constructor <;> cases abs_cases (T - B0) <;> linarith
  have hΔabs : |Δ| ≤ 2 * D + 3 := by
    rw [abs_le]
    constructor <;> omega
  -- nodes next to the vertical line
  have hS0 : 0 < S := by rw [hS4]; linarith
  have hK2 : 2 ≤ K := by
    have hM1 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    rw [hKD]
    calc (2 : ℤ) = 2 * 1 := by norm_num
      _ ≤ D * 2 ^ m := mul_le_mul hD2 hM1 (by norm_num) (by linarith)
  have hidxS : (2 : ℤ) ^ (ℓ + 1 - (i + 1)) = 4 * K := by rw [← hS, hS4]
  obtain ⟨Ak, hAk⟩ : ∃ Ak : ℤ, Ak = (a + 1) * K := ⟨_, rfl⟩
  obtain ⟨Bk, hBk⟩ : ∃ Bk : ℤ, Bk = b * K := ⟨_, rfl⟩
  have hXAk : X = o.1 + 4 * Ak := by rw [hX, hS4, hAk]; ring
  have hybBk : yb = o.2 + 4 * Bk := by rw [hyb, hS4, hBk]; ring
  have hAkK : K ≤ Ak := by
    rw [hAk]; exact le_mul_of_one_le_left hKpos.le (by linarith [ha.1])
  have hBk0 : 0 ≤ Bk := by rw [hBk]; exact mul_nonneg hb.1 hKpos.le
  have hAkL : 4 * (Ak + K) ≤ 2 * 2 ^ ℓ := by
    rw [← hSL]
    have e : 4 * (Ak + K) = (a + 2) * S := by rw [hAk, hS4]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by omega) hS0.le
  have hBkL : 4 * (Bk + K) ≤ 2 * 2 ^ ℓ := by
    rw [← hSL]
    have e : 4 * (Bk + K) = (b + 1) * S := by rw [hBk, hS4]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by omega) hS0.le
  have haK : a * (4 * K) = 4 * Ak - 4 * K := by rw [hAk]; ring
  have hbK : b * (4 * K) = 4 * Bk := by rw [hBk]; ring
  have hleft := left_node ℓ o K X yb Ak Bk a b hK2 hXAk hybBk hAkK hBk0 hAkL hBkL haK hbK hidxS
  have hright := right_node ℓ o K X yb Ak Bk a b hK2 hXAk hybBk hAkK hBk0 hAkL hBkL haK hbK hidxS
  have hnLi : InR0 ℓ o nL ∧ rhombusIdx ℓ o (i + 1) nL = (a, b) := by
    have := hleft nL (Or.inr hnL.2.1) (by rcases hnL.2.2 with h | h <;> omega)
      (by rcases hnL.2.2 with h | h <;> omega)
    exact ⟨this.1, this.2.1⟩
  have hnRi : InR0 ℓ o nR ∧ rhombusIdx ℓ o (i + 1) nR = (a + 1, b) := by
    have := hright nR (Or.inl hnR.2.1) (by rcases hnR.2.2 with h | h <;> omega)
      (by rcases hnR.2.2 with h | h <;> omega)
    exact ⟨this.1, this.2.1⟩
  -- the faces
  set f' : Tri := (c, (X - 1, v + Δ)) with hf'
  set P1 := pathZ l1 n1.1 n1.2 q with hP1
  set P2 := pathZ l2 n2.1 n2.2 q with hP2
  set P3 := pathZ l3 n3.1 n3.2 q with hP3
  -- path faces
  have hpathrow : ∀ (n : Node), (n.2 = v ∨ n.2 = v + 1) →
      yb ≤ min n.2 (n.2 + 3 * q) ∧ max n.2 (n.2 + 3 * q) < yb + 4 * K := by
    intro n hn
    rw [← hΔq]
    constructor
    · apply le_min <;> rcases hn with h | h <;> rw [h] <;> linarith [hfrow.1, hv'.1]
    · apply max_lt <;> rcases hn with h | h <;> rw [h] <;> linarith [hfrow.2, hv'.2]
  have hpath : ∀ (n : Node) (l : Bool), (n.1 = if l then X - 1 else X) →
      (n.2 = v ∨ n.2 = v + 1) → ∀ t ∈ pathZ l n.1 n.2 q,
      (∀ j : ℕ, j + 2 ≤ ℓ → ¬ IsForbidden ℓ o (2 ^ m) j t) ∧
      (∀ p ∈ verts t, InR0 ℓ o p ∧ ∃ q' ∈ verts (c, (X - 1, v)), InR0 ℓ o q' ∧
        rhombusIdx ℓ o (i + 1) p = rhombusIdx ℓ o (i + 1) q') :=
    fun n l hcol hrow => path_ok ℓ hℓ o m i hi K X Ak yb a b hK hAk ha hb hleft hright
      (c, (X - 1, v)) nL nR hnL.1 hnLi hnR.1 hnRi n l q hcol (hpathrow n hrow)
  -- the moved face
  have hfnode : ∀ p ∈ verts f', InR0 ℓ o p ∧ InPortalTile ℓ o (2 ^ m) (i + 1) p ∧
      ∃ q' ∈ verts (c, (X - 1, v)), InR0 ℓ o q' ∧
        rhombusIdx ℓ o (i + 1) p = rhombusIdx ℓ o (i + 1) q' := by
    intro p hp
    rw [hf', hverts Δ] at hp
    have hcases : ∃ n : Node, (n.1 = X - 1 ∨ n.1 = X) ∧ (n.2 = v ∨ n.2 = v + 1) ∧
        p = trN (0, Δ) n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨n1, by rw [hcol1]; split_ifs <;> simp, hrow1, rfl⟩
      · exact ⟨n2, by rw [hcol2]; split_ifs <;> simp, hrow2, rfl⟩
      · exact ⟨n3, by rw [hcol3]; split_ifs <;> simp, hrow3, rfl⟩
    obtain ⟨n, hncol, hnrow, rfl⟩ := hcases
    simp only [trN, add_zero]
    have hr1 : yb + 4 * T ≤ n.2 + Δ := by rcases hnrow with h | h <;> rw [h] <;> linarith [hfrow.1]
    have hr2 : n.2 + Δ ≤ yb + 4 * T + 3 := by
      rcases hnrow with h | h <;> rw [h] <;> linarith [hfrow.2]
    have hrowT : (n.2 + Δ - yb) / 4 = T :=
      ediv_eq_of_bounds _ _ _ (by norm_num) (by linarith) (by linarith)
    have hrowlt : n.2 + Δ < yb + 4 * K := by linarith
    have hportal : ∀ A : ℤ, (A % K = 0 ∨ A % K = K - 1) → ∀ B : ℤ, B % K = T →
        IsPortalTile ℓ (2 ^ m) (i + 1) A B := by
      intro A hA B hB
      unfold IsPortalTile
      rw [← hK]
      refine ⟨by rcases hA with h | h; exact Or.inl h; exact Or.inr (Or.inl h), ?_⟩
      rcases hTport with hTD | hTK
      · right; right; left
        refine ⟨hA, ?_⟩
        rw [hKdivM, hB]
        exact hTD
      · right; left
        exact ⟨hA, Or.inr (by rw [hB, hTK])⟩
    rcases hncol with hc | hc
    · obtain ⟨hR0, hidx, hcolt, hrowt⟩ := hleft (n.1, n.2 + Δ) (Or.inr hc) (by simp only; linarith)
        hrowlt
      refine ⟨hR0, ⟨hR0, hportal _ ?_ _ ?_⟩, nL, hnL.1, hnLi.1, by rw [hidx, hnLi.2]⟩
      · right
        rw [hcolt, hAk]
        rw [show (a + 1) * K - 1 = (K - 1) + K * a by ring, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by linarith) (by linarith)
      · rw [hrowt]; simpa using hrowT
    · obtain ⟨hR0, hidx, hcolt, hrowt⟩ := hright (n.1, n.2 + Δ) (Or.inl hc) (by simp only; linarith)
        hrowlt
      refine ⟨hR0, ⟨hR0, hportal _ ?_ _ ?_⟩, nR, hnR.1, hnRi.1, by rw [hidx, hnRi.2]⟩
      · left
        rw [hcolt, hAk]
        exact Int.mul_emod_left _ _
      · rw [hrowt]; simpa using hrowT
  have hface : ∀ t ∈ symmDiff (symmDiff (symmDiff {f'} P1) P2) P3,
      (∀ j : ℕ, j + 2 ≤ ℓ → ¬ IsForbidden ℓ o (2 ^ m) j t) ∧
      (∀ p ∈ verts t, InR0 ℓ o p ∧ ∃ q' ∈ verts (c, (X - 1, v)), InR0 ℓ o q' ∧
        rhombusIdx ℓ o (i + 1) p = rhombusIdx ℓ o (i + 1) q') := by
    intro t ht
    rcases mem_of_mem_symmDiff ht with ht | ht
    · rcases mem_of_mem_symmDiff ht with ht | ht
      · rcases mem_of_mem_symmDiff ht with ht | ht
        · rw [Finset.mem_singleton] at ht
          subst ht
          refine ⟨?_, fun p hp => ⟨(hfnode p hp).1, (hfnode p hp).2.2⟩⟩
          intro j hj ⟨hbd, hnot⟩
          by_cases hji : j < i
          · obtain ⟨p, hp, p', hp', hpR, hp'R, hne⟩ := hbd
            obtain ⟨_, _, q1, hq1, hq1R, hidx1⟩ := hfnode p hp
            obtain ⟨_, _, q2, hq2, hq2R, hidx2⟩ := hfnode p' hp'
            apply hmin j hji
            refine ⟨q1, hq1, q2, hq2, hq1R, hq2R, fun h => hne ?_⟩
            rw [nest ℓ o (n := i + 1) (n' := j + 1) (by omega) (by omega) hidx1,
              nest ℓ o (n := i + 1) (n' := j + 1) (by omega) (by omega) hidx2]
            exact h
          · apply hnot
            intro p hp hpR
            obtain ⟨_, hpt, _⟩ := hfnode p hp
            refine ⟨hpR, ?_⟩
            have hb' := tile_bounds ℓ o hℓ hpR
            exact ColourApproxDecode.lemma_5 ℓ (2 ^ m) ⟨m, rfl⟩ (i + 1) (j + 1) (by omega)
              (by omega) _ _ hb'.1 hb'.2 hpt.2
        · exact hpath n1 l1 hcol1 hrow1 t ht
      · exact hpath n2 l2 hcol2 hrow2 t ht
    · exact hpath n3 l3 hcol3 hrow3 t ht
  refine ⟨symmDiff (symmDiff (symmDiff {f'} P1) P2) P3, ?_, ?_, ?_, ?_⟩
  · intro t ht j hj
    exact (hface t ht).1 j hj
  · -- syndrome
    rw [syndrome_symmDiff, syndrome_symmDiff, syndrome_symmDiff, syndrome_single, hf', hverts,
      hP1, hP2, hP3, syndrome_pathZ, syndrome_pathZ, syndrome_pathZ]
    have hv0 := hverts 0
    simp only [add_zero] at hv0
    have htr0 : ∀ n : Node, trN (0, 0) n = n := fun n => by simp [trN]
    rw [hv0, htr0, htr0, htr0]
    have htrΔ : ∀ n : Node, trN (0, Δ) n = ((n.1, n.2 + 3 * q) : Node) := by
      intro n; simp [trN, hΔq]
    rw [htrΔ, htrΔ, htrΔ]
    have hd' : ((n1.1, n1.2 + 3 * q) : Node) ≠ (n2.1, n2.2 + 3 * q) ∧
        ((n1.1, n1.2 + 3 * q) : Node) ≠ (n3.1, n3.2 + 3 * q) ∧
        ((n2.1, n2.2 + 3 * q) : Node) ≠ (n3.1, n3.2 + 3 * q) := by
      obtain ⟨h12, h13, h23⟩ := hdist
      refine ⟨fun h => h12 ?_, fun h => h13 ?_, fun h => h23 ?_⟩ <;>
        simp only [Prod.mk.injEq] at h <;> exact Prod.ext h.1 (by linarith [h.2])
    rw [triple_symmDiff _ _ _ hd'.1 hd'.2.1 hd'.2.2,
      triple_symmDiff _ _ _ hdist.1 hdist.2.1 hdist.2.2]
    have he : ∀ n : Node, ({((n.1, n.2) : Node)} : Finset Node) = {n} := fun n => rfl
    rw [he, he, he]
    exact symmDiff_six _ _ _ _ _ _
  · -- weight
    have hc1 := card_pathZ l1 n1.1 n1.2 q
    have hc2 := card_pathZ l2 n2.1 n2.2 q
    have hc3 := card_pathZ l3 n3.1 n3.2 q
    have hcard : ((symmDiff (symmDiff (symmDiff {f'} P1) P2) P3).card : ℤ) ≤
        1 + (P1.card : ℤ) + P2.card + P3.card := by
      have h1 := card_symmDiff_le' (symmDiff (symmDiff {f'} P1) P2) P3
      have h2 := card_symmDiff_le' (symmDiff {f'} P1) P2
      have h3 := card_symmDiff_le' {f'} P1
      have h4 : ({f'} : Finset Tri).card = 1 := Finset.card_singleton _
      have : (symmDiff (symmDiff (symmDiff {f'} P1) P2) P3).card ≤
          1 + P1.card + P2.card + P3.card := by omega
      exact_mod_cast this
    have hqabs : 3 * |q| = |Δ| := by rw [hΔq, abs_mul]; norm_num
    have hcardZ : ((symmDiff (symmDiff (symmDiff {f'} P1) P2) P3).card : ℤ) ≤ 8 * D + 13 := by
      rw [hP1, hP2, hP3] at hcard
      linarith
    have hcardR : ((symmDiff (symmDiff (symmDiff {f'} P1) P2) P3).card : ℝ) ≤ 8 * (D : ℝ) + 13 := by
      exact_mod_cast hcardZ
    have h2l : (2 : ℝ) ^ ℓ = 2 ^ i * (4 * ((D : ℝ) * 2 ^ m)) := by
      have hz : (2 : ℤ) ^ ℓ = 2 ^ i * (4 * (D * 2 ^ m)) := by
        rw [← hKD, ← hS4, hS, ← pow_add, show i + (ℓ + 1 - (i + 1)) = ℓ by omega]
      exact_mod_cast hz
    have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    calc ((symmDiff (symmDiff (symmDiff {f'} P1) P2) P3).card : ℝ) ≤ 8 * (D : ℝ) + 13 := hcardR
      _ ≤ 44 * (D : ℝ) / 3 := by linarith
      _ = 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * ((2 ^ m : ℕ) : ℝ)) := by
        rw [h2l]
        push_cast
        field_simp
        ring
  · intro t ht p hp
    exact (hface t ht).2 p hp

end CAD10

namespace CAD10

lemma cross_index (o1 u S : ℤ) (hS : 0 < S) (h : (u - o1) / S ≠ (u + 1 - o1) / S) :
    u + 1 - o1 = ((u - o1) / S + 1) * S := by
  have h1 := Int.mul_ediv_add_emod (u - o1) S
  have h2 := Int.emod_nonneg (u - o1) hS.ne'
  have h3 := Int.emod_lt_of_pos (u - o1) hS
  by_contra hne
  apply h
  symm
  apply ediv_eq_of_bounds _ _ _ hS
  · nlinarith
  · have : u - o1 + 1 ≤ ((u - o1) / S + 1) * S := by nlinarith
    rcases lt_or_eq_of_le this with h4 | h4
    · linarith
    · exact absurd (by linarith) hne

lemma not_portal_info (ℓ M n : ℕ) (A B : ℤ)
    (hA : A % (2 ^ (ℓ - 1 - n) : ℤ) = 0 ∨ A % (2 ^ (ℓ - 1 - n) : ℤ) = 2 ^ (ℓ - 1 - n) - 1)
    (h : ¬ IsPortalTile ℓ M n A B) :
    ¬ (2 ^ (ℓ - 1 - n) : ℤ) ≤ M ∧ B % (2 ^ (ℓ - 1 - n) : ℤ) ≠ 0 ∧
      B % (2 ^ (ℓ - 1 - n) : ℤ) ≠ 2 ^ (ℓ - 1 - n) - 1 := by
  have hfirst : A % (2 ^ (ℓ - 1 - n) : ℤ) = 0 ∨ A % (2 ^ (ℓ - 1 - n) : ℤ) = 2 ^ (ℓ - 1 - n) - 1 ∨
      B % (2 ^ (ℓ - 1 - n) : ℤ) = 0 ∨ B % (2 ^ (ℓ - 1 - n) : ℤ) = 2 ^ (ℓ - 1 - n) - 1 := by
    rcases hA with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  refine ⟨fun hK => h ⟨hfirst, Or.inl hK⟩, fun hB => h ⟨hfirst, Or.inr (Or.inl ⟨hA, Or.inl hB⟩)⟩,
    fun hB => h ⟨hfirst, Or.inr (Or.inl ⟨hA, Or.inr hB⟩)⟩⟩

lemma verts_up' (u v : ℤ) : verts ((false, (u, v)) : Tri) = {(u, v), (u + 1, v), (u, v + 1)} := by
  simp [verts, QECDecodingHardness.AllThree.triangleVertices]

lemma verts_dn' (u v : ℤ) :
    verts ((true, (u, v)) : Tri) = {(u + 1, v), (u, v + 1), (u + 1, v + 1)} := by
  simp [verts, QECDecodingHardness.AllThree.triangleVertices]

/-- The vertical case: `f` meets two level-`i` rhombuses side by side. -/
lemma vmain (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) (f : Tri) (i : ℕ)
    (hi2 : i + 2 ≤ ℓ)
    (hx : ∃ p ∈ verts f, ∃ q ∈ verts f, InR0 ℓ o p ∧ InR0 ℓ o q ∧
      (rhombusIdx ℓ o (i + 1) p).1 ≠ (rhombusIdx ℓ o (i + 1) q).1)
    (hnp : ∃ q ∈ verts f, InR0 ℓ o q ∧ ¬ InPortalTile ℓ o M (i + 1) q)
    (hmin : ∀ j < i, ¬ IsBoundaryErr ℓ o j f) :
    ∃ Ef : Finset Tri, IsPortalRespecting ℓ o M Ef ∧ syndrome Ef = verts f ∧
      (Ef.card : ℝ) ≤ 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) ∧
      ∀ t ∈ Ef, ∀ p ∈ verts t, InR0 ℓ o p ∧
        ∃ q ∈ verts f, InR0 ℓ o q ∧ rhombusIdx ℓ o (i + 1) p = rhombusIdx ℓ o (i + 1) q := by
  obtain ⟨c, u, v⟩ := f
  set K : ℤ := 2 ^ (ℓ - 1 - (i + 1)) with hK
  set S : ℤ := 2 ^ (ℓ + 1 - (i + 1)) with hS
  have hKpos : 0 < K := by positivity
  have hS4 : S = 4 * K := by
    rw [hS, hK, show ℓ + 1 - (i + 1) = (ℓ - 1 - (i + 1)) + 2 by omega, pow_add]; ring
  have hSL : (2 : ℤ) ^ (i + 1) * S = 2 * 2 ^ ℓ := by
    rw [hS, ← pow_add, show i + 1 + (ℓ + 1 - (i + 1)) = ℓ + 1 by omega, pow_succ]; ring
  have hS0 : 0 < S := by positivity
  -- node coordinates of f
  have hnodes : ∀ p ∈ verts ((c, (u, v)) : Tri), (p.1 = u ∨ p.1 = u + 1) ∧ (p.2 = v ∨ p.2 = v + 1) := by
    intro p hp
    cases c
    · rw [verts_up'] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp
    · rw [verts_dn'] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp
  -- the crossing column
  obtain ⟨p, hp, q, hq, hpR, hqR, hne⟩ := hx
  have hcross : (u - o.1) / S ≠ (u + 1 - o.1) / S := by
    intro h
    apply hne
    simp only [rhombusIdx, ← hS]
    rcases (hnodes p hp).1 with h1 | h1 <;> rcases (hnodes q hq).1 with h2 | h2 <;>
      rw [h1, h2] <;> first | rfl | exact h | exact h.symm
  have hXe := cross_index o.1 u S hS0 hcross
  set a := (u - o.1) / S with ha
  set X := u + 1 with hXdef
  have hX : X = o.1 + (a + 1) * S := by linarith
  -- bounds on a from the two nodes in R0
  have hu0 : o.1 ≤ u := by
    rcases (hnodes p hp).1 with h1 | h1 <;> rcases (hnodes q hq).1 with h2 | h2
    · exfalso; apply hne; simp only [rhombusIdx, h1, h2]
    · have := hpR.1; rw [h1] at this; exact this
    · have := hqR.1; rw [h2] at this; exact this
    · exfalso; apply hne; simp only [rhombusIdx, h1, h2]
  have hu1 : u + 1 < o.1 + 2 * 2 ^ ℓ := by
    rcases (hnodes p hp).1 with h1 | h1 <;> rcases (hnodes q hq).1 with h2 | h2
    · exfalso; apply hne; simp only [rhombusIdx, h1, h2]
    · have := hqR.2.1; rw [h2] at this; exact this
    · have := hpR.2.1; rw [h1] at this; exact this
    · exfalso; apply hne; simp only [rhombusIdx, h1, h2]
  have ha0 : 0 ≤ a := Int.ediv_nonneg (by linarith) hS0.le
  have ha1 : a + 1 < 2 ^ (i + 1) := by
    by_contra hcon
    push Not at hcon
    have : 2 ^ (i + 1) * S ≤ (a + 1) * S := mul_le_mul_of_nonneg_right hcon hS0.le
    linarith
  -- the node that is not in a portal tile
  obtain ⟨q0, hq0, hq0R, hq0np⟩ := hnp
  have hq0x := (hnodes q0 hq0).1
  have hAq : ((tileIdx o q0).1 % K = 0 ∨ (tileIdx o q0).1 % K = K - 1) := by
    simp only [tileIdx]
    have hXe' : u + 1 - o.1 = 4 * ((a + 1) * K) := by rw [hXe, hS4]; ring
    rcases hq0x with h | h
    · right
      rw [h, show u - o.1 = 3 + 4 * ((a + 1) * K - 1) by linarith,
        Int.add_mul_ediv_left _ _ (by norm_num), show (3 : ℤ) / 4 = 0 by norm_num, zero_add,
        show (a + 1) * K - 1 = (K - 1) + K * a by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    · left
      rw [h, hXe', Int.mul_ediv_cancel_left _ (by norm_num)]
      exact Int.mul_emod_left _ _
  have hinfo := not_portal_info ℓ M (i + 1) _ _ hAq (fun h => hq0np ⟨hq0R, h⟩)
  rw [← hK] at hinfo
  obtain ⟨hMK, hB0, hB1⟩ := hinfo
  -- the rhombus row of q0 and the rows of f
  set b := (q0.2 - o.2) / S with hb
  have hb0 : 0 ≤ b := Int.ediv_nonneg (by linarith [hq0R.2.2.1]) hS0.le
  have hb1 : b < 2 ^ (i + 1) := by
    rw [hb, Int.ediv_lt_iff_lt_mul hS0]
    linarith [hq0R.2.2.2]
  have hq0b := Int.mul_ediv_add_emod (q0.2 - o.2) S
  have hr0 := Int.emod_nonneg (q0.2 - o.2) hS0.ne'
  have hr1 := Int.emod_lt_of_pos (q0.2 - o.2) hS0
  set r := (q0.2 - o.2) % S with hr
  have hrow : (tileIdx o q0).2 % K = r / 4 := by
    simp only [tileIdx]
    have hSb : S * b = 4 * (b * K) := by rw [hS4]; ring
    rw [show q0.2 - o.2 = r + 4 * (b * K) by linarith,
      Int.add_mul_ediv_left _ _ (by norm_num), Int.add_mul_emod_self_right]
    apply Int.emod_eq_of_lt (Int.ediv_nonneg hr0 (by norm_num))
    rw [Int.ediv_lt_iff_lt_mul (by norm_num)]; linarith
  rw [hrow] at hB0 hB1
  have hr4 : 4 ≤ r := by
    by_contra hcon
    push Not at hcon
    apply hB0
    exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
  have hr5 : r ≤ 4 * K - 5 := by
    by_contra hcon
    push Not at hcon
    apply hB1
    apply ediv_eq_of_bounds _ _ _ (by norm_num) <;> linarith
  have hq0y := (hnodes q0 hq0).2
  have hv : o.2 + b * S ≤ v ∧ v + 1 < o.2 + (b + 1) * S := by
    have e : o.2 + (b + 1) * S = o.2 + b * S + S := by ring
    constructor <;> rcases hq0y with h | h <;> linarith
  -- apply the core
  have hfe : ((c, (u, v)) : Tri) = (c, (X - 1, v)) := by rw [hXdef]; simp
  rw [hfe] at hmin ⊢
  cases c
  · -- up face
    have hverts : ∀ Δ : ℤ, verts ((false, (X - 1, v + Δ)) : Tri) =
        {trN (0, Δ) (X - 1, v), trN (0, Δ) (X, v), trN (0, Δ) (X - 1, v + 1)} := by
      intro Δ
      rw [verts_up']
      simp only [trN, add_zero, sub_add_cancel]
      congr 2
      ring
    have hmem : ∀ x y : ℤ, ((x, y) : Node) ∈ verts ((false, (X - 1, v)) : Tri) ↔
        (x, y) = (X - 1, v) ∨ (x, y) = (X, v) ∨ (x, y) = (X - 1, v + 1) := by
      intro x y
      rw [verts_up', sub_add_cancel]
      simp
    exact vcore ℓ hℓ o M hM i hi2 K S X hK hS hMK a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hX false v hv
      (X - 1, v) (X, v) (X - 1, v + 1) true false true hverts
      ⟨by simp, by simp, by simp⟩ (by simp) (by simp) (by simp)
      (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      (X - 1, v) (X, v) ⟨(hmem _ _).mpr (Or.inl rfl), rfl, Or.inl rfl⟩
      ⟨(hmem _ _).mpr (Or.inr (Or.inl rfl)), rfl, Or.inl rfl⟩ hmin
  · -- down face
    have hverts : ∀ Δ : ℤ, verts ((true, (X - 1, v + Δ)) : Tri) =
        {trN (0, Δ) (X, v), trN (0, Δ) (X - 1, v + 1), trN (0, Δ) (X, v + 1)} := by
      intro Δ
      rw [verts_dn']
      simp only [trN, add_zero, sub_add_cancel]
      congr 2
      · ring
      · congr 1; ring
    have hmem : ∀ x y : ℤ, ((x, y) : Node) ∈ verts ((true, (X - 1, v)) : Tri) ↔
        (x, y) = (X, v) ∨ (x, y) = (X - 1, v + 1) ∨ (x, y) = (X, v + 1) := by
      intro x y
      rw [verts_dn', sub_add_cancel]
      simp
    exact vcore ℓ hℓ o M hM i hi2 K S X hK hS hMK a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hX true v hv
      (X, v) (X - 1, v + 1) (X, v + 1) false true false hverts
      ⟨by simp, by simp, by simp⟩ (by simp) (by simp) (by simp)
      (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
      (X - 1, v + 1) (X, v) ⟨(hmem _ _).mpr (Or.inr (Or.inl rfl)), rfl, Or.inr rfl⟩
      ⟨(hmem _ _).mpr (Or.inl rfl), rfl, Or.inl rfl⟩ hmin

end CAD10

namespace CAD10

def swN (p : Node) : Node := (p.2, p.1)
def swT (t : Tri) : Tri := (t.1, (t.2.2, t.2.1))

@[simp] lemma swN_swN (p : Node) : swN (swN p) = p := rfl
@[simp] lemma swT_swT (t : Tri) : swT (swT t) = t := rfl

lemma swN_injective : Function.Injective swN := fun p q h => by
  rw [← swN_swN p, ← swN_swN q, h]

lemma swT_injective : Function.Injective swT := fun p q h => by
  rw [← swT_swT p, ← swT_swT q, h]

lemma mem_verts_swT (t : Tri) (p : Node) : p ∈ verts (swT t) ↔ swN p ∈ verts t := by
  obtain ⟨c, u, v⟩ := t
  obtain ⟨p1, p2⟩ := p
  cases c <;>
  · simp only [swT, swN, verts, QECDecodingHardness.AllThree.triangleVertices, Bool.false_eq_true,
      if_false, if_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor <;> intro h <;> omega

lemma InR0_sw (ℓ : ℕ) (o : ℤ × ℤ) (p : Node) : InR0 ℓ (swN o) (swN p) ↔ InR0 ℓ o p := by
  unfold InR0 swN
  simp only
  tauto

lemma rhombusIdx_sw (ℓ : ℕ) (o : ℤ × ℤ) (n : ℕ) (p : Node) :
    rhombusIdx ℓ (swN o) n (swN p) = swN (rhombusIdx ℓ o n p) := rfl

lemma tileIdx_sw (o : ℤ × ℤ) (p : Node) : tileIdx (swN o) (swN p) = swN (tileIdx o p) := rfl

lemma IsPortalTile_comm (ℓ M n : ℕ) (A B : ℤ) : IsPortalTile ℓ M n A B ↔ IsPortalTile ℓ M n B A := by
  unfold IsPortalTile
  tauto

lemma InPortalTile_sw (ℓ : ℕ) (o : ℤ × ℤ) (M n : ℕ) (p : Node) :
    InPortalTile ℓ (swN o) M n (swN p) ↔ InPortalTile ℓ o M n p := by
  unfold InPortalTile
  rw [InR0_sw, tileIdx_sw]
  simp only [swN]
  rw [IsPortalTile_comm]

lemma IsBoundaryAtDepth_sw (ℓ : ℕ) (o : ℤ × ℤ) (n : ℕ) (t : Tri) :
    IsBoundaryAtDepth ℓ (swN o) n (swT t) ↔ IsBoundaryAtDepth ℓ o n t := by
  unfold IsBoundaryAtDepth
  constructor
  · rintro ⟨p, hp, q, hq, hpR, hqR, hne⟩
    refine ⟨swN p, (mem_verts_swT t p).mp hp, swN q, (mem_verts_swT t q).mp hq, ?_, ?_, ?_⟩
    · rw [← InR0_sw, swN_swN]; exact hpR
    · rw [← InR0_sw, swN_swN]; exact hqR
    · intro h
      apply hne
      rw [← swN_swN p, ← swN_swN q, rhombusIdx_sw, rhombusIdx_sw, h]
  · rintro ⟨p, hp, q, hq, hpR, hqR, hne⟩
    refine ⟨swN p, (mem_verts_swT t _).mpr (by simpa using hp),
      swN q, (mem_verts_swT t _).mpr (by simpa using hq), (InR0_sw ℓ o p).mpr hpR,
      (InR0_sw ℓ o q).mpr hqR, ?_⟩
    rw [rhombusIdx_sw, rhombusIdx_sw]
    exact fun h => hne (swN_injective h)

lemma IsForbidden_sw (ℓ : ℕ) (o : ℤ × ℤ) (M i : ℕ) (t : Tri) :
    IsForbidden ℓ (swN o) M i (swT t) ↔ IsForbidden ℓ o M i t := by
  unfold IsForbidden IsBoundaryErr
  rw [IsBoundaryAtDepth_sw]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · intro h p hp hpR
    have := h (swN p) ((mem_verts_swT t _).mpr (by simpa using hp)) ((InR0_sw ℓ o p).mpr hpR)
    exact (InPortalTile_sw ℓ o M (i + 1) p).mp this
  · intro h p hp hpR
    have hp' := (mem_verts_swT t p).mp hp
    have hpR' : InR0 ℓ o (swN p) := by rw [← InR0_sw, swN_swN]; exact hpR
    have := h (swN p) hp' hpR'
    rw [← InPortalTile_sw, swN_swN] at this
    exact this

lemma syndrome_image_swT (E : Finset Tri) : syndrome (E.image swT) = (syndrome E).image swN := by
  ext p
  rw [mem_syndrome_iff, Finset.mem_image]
  have hfil : (E.image swT).filter (fun t => p ∈ verts t) =
      (E.filter (fun t => swN p ∈ verts t)).image swT := by
    ext t
    rw [Finset.mem_filter, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨t0, ht0, rfl⟩, hp⟩
      exact ⟨t0, Finset.mem_filter.mpr ⟨ht0, (mem_verts_swT t0 p).mp hp⟩, rfl⟩
    · rintro ⟨t0, ht0', rfl⟩
      rw [Finset.mem_filter] at ht0'
      exact ⟨⟨t0, ht0'.1, rfl⟩, (mem_verts_swT t0 p).mpr ht0'.2⟩
  rw [hfil, Finset.card_image_of_injective _ swT_injective, ← mem_syndrome_iff]
  constructor
  · intro h
    exact ⟨swN p, h, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    simpa using hq

lemma verts_swT_image (f : Tri) : (verts (swT f)).image swN = verts f := by
  ext p
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (mem_verts_swT f q).mp hq
  · intro hp
    exact ⟨swN p, (mem_verts_swT f _).mpr (by simpa using hp), rfl⟩

end CAD10

open CAD10 in
theorem solution (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) (f : Tri)
    (hforb : ∃ j : ℕ, j + 2 ≤ ℓ ∧ IsForbidden ℓ o M j f) (i : ℕ)
    (hi : IsBoundaryErr ℓ o i f) (hmin : ∀ j < i, ¬ IsBoundaryErr ℓ o j f) :
    ∃ Ef : Finset Tri, IsPortalRespecting ℓ o M Ef ∧ syndrome Ef = syndrome {f} ∧
      (Ef.card : ℝ) ≤ 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) ∧
      ((∀ p ∈ verts f, InR0 ℓ o p) →
        ∀ t ∈ Ef, ∀ p ∈ verts t, InR0 ℓ o p ∧
          ∃ q ∈ verts f, InR0 ℓ o q ∧ rhombusIdx ℓ o (i + 1) p = rhombusIdx ℓ o (i + 1) q) := by
  obtain ⟨j0, hj0, hforbj⟩ := hforb
  have hij : i ≤ j0 := by
    by_contra h
    push Not at h
    exact hmin j0 h hforbj.1
  have hi2 : i + 2 ≤ ℓ := by omega
  have hnp : ∃ q ∈ verts f, InR0 ℓ o q ∧ ¬ InPortalTile ℓ o M (i + 1) q := by
    by_contra hcon
    push Not at hcon
    apply hforbj.2
    intro p hp hpR
    have h := hcon p hp hpR
    have hb' := tile_bounds ℓ o hℓ hpR
    exact ⟨hpR, ColourApproxDecode.lemma_5 ℓ M hM (i + 1) (j0 + 1) (by omega) (by omega) _ _
      hb'.1 hb'.2 h.2⟩
  have key : ∃ Ef : Finset Tri, IsPortalRespecting ℓ o M Ef ∧ syndrome Ef = verts f ∧
      (Ef.card : ℝ) ≤ 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) ∧
      ∀ t ∈ Ef, ∀ p ∈ verts t, InR0 ℓ o p ∧
        ∃ q ∈ verts f, InR0 ℓ o q ∧ rhombusIdx ℓ o (i + 1) p = rhombusIdx ℓ o (i + 1) q := by
    obtain ⟨p, hp, q, hq, hpR, hqR, hne⟩ := hi
    by_cases hx : (rhombusIdx ℓ o (i + 1) p).1 ≠ (rhombusIdx ℓ o (i + 1) q).1
    · exact vmain ℓ hℓ o M hM f i hi2 ⟨p, hp, q, hq, hpR, hqR, hx⟩ hnp hmin
    · have hy : (rhombusIdx ℓ o (i + 1) p).2 ≠ (rhombusIdx ℓ o (i + 1) q).2 := by
        intro h
        push Not at hx
        exact hne (Prod.ext hx h)
      obtain ⟨q0, hq0, hq0R, hq0np⟩ := hnp
      have hx' : ∃ p' ∈ verts (swT f), ∃ q' ∈ verts (swT f), InR0 ℓ (swN o) p' ∧
          InR0 ℓ (swN o) q' ∧ (rhombusIdx ℓ (swN o) (i + 1) p').1 ≠
            (rhombusIdx ℓ (swN o) (i + 1) q').1 := by
        refine ⟨swN p, (mem_verts_swT f _).mpr (by simpa using hp), swN q,
          (mem_verts_swT f _).mpr (by simpa using hq), (InR0_sw ℓ o p).mpr hpR,
          (InR0_sw ℓ o q).mpr hqR, ?_⟩
        rw [rhombusIdx_sw, rhombusIdx_sw]
        exact hy
      have hnp' : ∃ q' ∈ verts (swT f), InR0 ℓ (swN o) q' ∧
          ¬ InPortalTile ℓ (swN o) M (i + 1) q' :=
        ⟨swN q0, (mem_verts_swT f _).mpr (by simpa using hq0), (InR0_sw ℓ o q0).mpr hq0R,
          fun h => hq0np ((InPortalTile_sw ℓ o M (i + 1) q0).mp h)⟩
      have hmin' : ∀ j < i, ¬ IsBoundaryErr ℓ (swN o) j (swT f) := by
        intro j hj h
        exact hmin j hj ((IsBoundaryAtDepth_sw ℓ o (j + 1) f).mp h)
      obtain ⟨Ef', h1, h2, h3, h4⟩ := vmain ℓ hℓ (swN o) M hM (swT f) i hi2 hx' hnp' hmin'
      refine ⟨Ef'.image swT, ?_, ?_, ?_, ?_⟩
      · intro t ht j hj
        rw [Finset.mem_image] at ht
        obtain ⟨t', ht', rfl⟩ := ht
        have := h1 t' ht' j hj
        rw [← swN_swN o] at this ⊢
        rwa [IsForbidden_sw ℓ (swN o) M j t'] at *
      · rw [syndrome_image_swT, h2, verts_swT_image]
      · rw [Finset.card_image_of_injective _ swT_injective]
        exact h3
      · intro t ht p hp
        rw [Finset.mem_image] at ht
        obtain ⟨t', ht', rfl⟩ := ht
        have hp' := (mem_verts_swT t' p).mp hp
        obtain ⟨hpR', q', hq', hq'R, hidx⟩ := h4 t' ht' (swN p) hp'
        refine ⟨(InR0_sw ℓ o p).mp hpR', swN q', (mem_verts_swT f q').mp hq', ?_, ?_⟩
        · rw [← InR0_sw, swN_swN]; exact hq'R
        · apply swN_injective
          rw [← rhombusIdx_sw, ← rhombusIdx_sw, swN_swN]
          exact hidx
  obtain ⟨Ef, h1, h2, h3, h4⟩ := key
  exact ⟨Ef, h1, by rw [h2, syndrome_single], h3, fun _ => h4⟩
