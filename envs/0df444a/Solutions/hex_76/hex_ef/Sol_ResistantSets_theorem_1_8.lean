-- Prove2me | solution 1 for ResistantSets.theorem_1_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T17:43:36.556429+00:00
-- url     : https://prove2.me/submissions/3fa020b7-8617-4a4d-87c3-b393edda67db

import Mathlib
import Definitions.hex_95.hex_c9.Def_ResistantSets_IsResistant
import Definitions.hex_5e.hex_af.Def_ResistantSets_minor
import Definitions.hex_87.hex_03.Def_ResistantSets_HasRestriction
import Definitions.hex_fa.hex_bf.Def_ResistantSets_IsFragile

/-!
Informal proof.
(i) ⇒ (ii), (iii): restrictions and minors of a resistant set are resistant (Remark 3.2,
proved inline; a restriction is a minor with nothing projected), resistance is invariant under isomorphism,
and fragile sets and `{0ᵏ, 1ᵏ − e₁}` (k ≥ 4) are not resistant.
Converse: let S be non-resistant. Among all twists `S △ X` and pairs of distinct intersecting
minimal points `p, q` of `S △ X`, pick one with `|p ∪ q|` least; let `U = p ∪ q`. Every other
such pair inside `U` covers `U` (else a smaller one), and meets in exactly one coordinate `z`
(twisting at a second common coordinate `c` gives the pair `p − c, q − c`). Let `A = p − q`,
`B = q − p` (both nonempty).
* If `|A| = |B| = 1`, the 3-face on `U` at `X` is a fragile restriction.
* Otherwise, say `|B| ≥ 2`. Every point `w ⊆ U` of `S △ X` lies above `p` or `q` (a third
  minimal point `r` meets `p`, so covers `B`, and then meets `q` in two coordinates). If
  `p ⊊ w`, then `w ⊇ B` (else twisting by `w − p` gives the pair `p`, `(B − w) + z` with
  smaller union), so `w = U`; the same for `q`. And `U ∉ S △ X` (twist by `eₓ + e_y`).
  So the face on `U` holds just `p, q`: a `{0ᵈ, 1ᵈ − e₁}` restriction with `d = |U| ≥ 4`,
  and projecting `U − {x, y, z}` gives the fragile minor `{101, 011}` (twisted).
-/

namespace ResistantSets.Common
open ResistantSets

theorem rs_mem_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x y : Fin n → Bool) :
    y ∈ twist S x ↔ vxor y x ∈ S := by
  unfold twist
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    have : vxor (vxor z x) x = z := by funext j; simp [vxor]
    rwa [this]
  · intro h
    exact Finset.mem_image.2 ⟨vxor y x, h, by funext j; simp [vxor]⟩

@[simp] theorem rs_vxor_apply {n : ℕ} (x y : Fin n → Bool) (j : Fin n) :
    vxor x y j = xor (x j) (y j) := rfl

@[simp] theorem rs_vxor_vxor_cancel {n : ℕ} (x y : Fin n → Bool) : vxor (vxor x y) y = x := by
  funext j; simp

theorem rs_eq_of_vxor {n : ℕ} {c u g : Fin n → Bool} (h : vxor c u = g) : c = vxor g u := by
  rw [← h]; simp

@[simp] theorem rs_unitVec_apply {n : ℕ} (i j : Fin n) : unitVec i j = decide (j = i) := rfl

theorem rs_le_iff {n : ℕ} (c a : Fin n → Bool) : c ≤ a ↔ ∀ i, c i = true → a i = true := by
  simp only [Pi.le_def, Bool.le_iff_imp]

theorem rs_isMinimalPoint_iff {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool) :
    IsMinimalPoint T a ↔ Minimal (· ∈ T) a := by
  unfold IsMinimalPoint
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => (h c hc ((rs_le_iff c a).1 hca)).ge⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => le_antisymm ((rs_le_iff c a).2 hca) (h hc ((rs_le_iff c a).2 hca))⟩

theorem rs_exists_minimalPoint_le {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ha : a ∈ T) : ∃ b, IsMinimalPoint T b ∧ ∀ i, b i = true → a i = true := by
  obtain ⟨b, hba, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ T) a ha
  exact ⟨b, (rs_isMinimalPoint_iff T b).2 hb, (rs_le_iff b a).1 hba⟩

theorem rs_isMinimalPoint_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x a : Fin n → Bool) :
    IsMinimalPoint (twist S x) a ↔
      vxor a x ∈ S ∧ ∀ c, vxor c x ∈ S → (∀ i, c i = true → a i = true) → c = a := by
  unfold IsMinimalPoint
  simp only [rs_mem_twist]

/-- A minimal point of a minor's twist `minor S ι a J △ x'` is the kept part of a minimal point
of `S △ X`, where `X = extend ι x' a`. -/
theorem rs_minor_minimalPoint_lift {n m : ℕ} (S : Finset (Fin n → Bool)) (ι : Fin m ↪ Fin n)
    (a : Fin n → Bool) (J : Finset (Fin n)) (x' c : Fin m → Bool)
    (hc : IsMinimalPoint (twist (minor S ι a J) x') c) :
    ∃ b, IsMinimalPoint (twist S (Function.extend ι x' a)) b ∧ ∀ k, b (ι k) = c k := by
  set X := Function.extend ι x' a with hXdef
  have hXk : ∀ k, X (ι k) = x' k := fun k => ι.injective.extend_apply x' a k
  have hXj : ∀ j, (∀ k, ι k ≠ j) → X j = a j := fun j hj =>
    Function.extend_apply' x' a j (fun ⟨k, hk⟩ => hj k hk)
  rw [rs_isMinimalPoint_twist] at hc
  obtain ⟨hcT, hcmin⟩ := hc
  unfold minor at hcT
  obtain ⟨x, hxS, hxk, hxj⟩ := (Finset.mem_filter.1 hcT).2
  have hw : vxor (vxor x X) X ∈ S := by
    rw [show vxor (vxor x X) X = x by funext j; simp]; exact hxS
  obtain ⟨b, hbmin, hble⟩ := rs_exists_minimalPoint_le (twist S X) (vxor x X)
    ((rs_mem_twist S X _).2 hw)
  refine ⟨b, hbmin, ?_⟩
  have hbS : vxor b X ∈ S := (rs_mem_twist S X b).1 hbmin.1
  have hbfix : ∀ j, (∀ k, ι k ≠ j) → j ∉ J → b j = false := by
    intro j hj hjJ
    by_contra hb
    have := hble j (by simpa using hb)
    simp [hxj j hj hjJ, hXj j hj] at this
  have hmem : vxor (fun k => b (ι k)) x' ∈ minor S ι a J := by
    unfold minor
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, vxor b X, hbS, ?_, ?_⟩
    · intro k; simp [hXk]
    · intro j hj hjJ; simp [hbfix j hj hjJ, hXj j hj]
  have hle : ∀ k, b (ι k) = true → c k = true := by
    intro k hk
    have := hble (ι k) hk
    have h2 := hxk k
    simp only [rs_vxor_apply, hXk] at this h2
    rw [h2] at this
    simpa using this
  have := hcmin (fun k => b (ι k)) hmem hle
  intro k; exact congrFun this k


/-- Remark 3.2 (minors of resistant sets are resistant), as in the remark_3_2 solution. -/
theorem rs_remark_3_2 {n m : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (ι : Fin m ↪ Fin n) (a : Fin n → Bool) (J : Finset (Fin n)) :
    IsResistant (minor S ι a J) := by
  intro x' c₁ c₂ h₁ h₂ hne i ⟨hi₁, hi₂⟩
  obtain ⟨b₁, hb₁, hb₁k⟩ := rs_minor_minimalPoint_lift S ι a J x' c₁ h₁
  obtain ⟨b₂, hb₂, hb₂k⟩ := rs_minor_minimalPoint_lift S ι a J x' c₂ h₂
  have hbne : b₁ ≠ b₂ := by
    rintro rfl
    exact hne (funext fun k => (hb₁k k).symm.trans (hb₂k k))
  exact hS _ b₁ b₂ hb₁ hb₂ hbne (ι i) ⟨(hb₁k i).trans hi₁, (hb₂k i).trans hi₂⟩

/-! First proved in theorem_1_8. -/

/-- Isomorphic images of a resistant set are resistant. -/
theorem rs_iso_resistant {n m : ℕ} {A : Finset (Fin n → Bool)} {B : Finset (Fin m → Bool)}
    (h : IsIso A B) (hA : IsResistant A) : IsResistant B := by
  obtain ⟨e, t, rfl⟩ := h
  have key : ∀ (y : Fin m → Bool) (c : Fin m → Bool),
      c ∈ twist (A.image fun x => vxor (fun j => x (e.symm j)) t) y ↔
        (fun i => c (e i)) ∈ twist A (fun i => xor (y (e i)) (t (e i))) := by
    intro y c
    rw [rs_mem_twist, rs_mem_twist, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, hse⟩
      convert hs using 1
      funext i
      have := congrFun hse (e i)
      simp only [rs_vxor_apply, Equiv.symm_apply_apply] at this
      simp only [rs_vxor_apply]
      revert this
      cases s i <;> cases t (e i) <;> cases y (e i) <;> cases c (e i) <;> simp
    · intro hs
      refine ⟨_, hs, ?_⟩
      funext j
      simp only [rs_vxor_apply, Equiv.apply_symm_apply]
      cases c j <;> cases t j <;> cases y j <;> rfl
  have minT : ∀ (y : Fin m → Bool) (a : Fin m → Bool),
      IsMinimalPoint (twist (A.image fun x => vxor (fun j => x (e.symm j)) t) y) a →
        IsMinimalPoint (twist A (fun i => xor (y (e i)) (t (e i)))) (fun i => a (e i)) := by
    intro y a ⟨ha, hmin⟩
    refine ⟨(key y a).1 ha, fun c' hc' hle => ?_⟩
    have hc : (fun j => c' (e.symm j)) ∈ twist (A.image fun x => vxor (fun j => x (e.symm j)) t) y :=
      (key y _).2 (by simpa using hc')
    have := hmin _ hc (fun j hj => by simpa using hle (e.symm j) hj)
    funext i
    have := congrFun this (e i)
    simpa using this
  intro y a b ha hb hab i ⟨hai, hbi⟩
  refine hA _ _ _ (minT y a ha) (minT y b hb) ?_ (e.symm i) ⟨by simpa using hai, by simpa using hbi⟩
  intro h
  apply hab
  funext j
  have := congrFun h (e.symm j)
  simpa using this

theorem rs_iso_symm {n m : ℕ} {A : Finset (Fin n → Bool)} {B : Finset (Fin m → Bool)}
    (h : IsIso A B) : IsIso B A := by
  obtain ⟨e, t, rfl⟩ := h
  refine ⟨e.symm, fun i => t (e i), ?_⟩
  rw [Finset.image_image]
  symm
  convert Finset.image_id (s := A) using 2
  funext x
  funext i
  simp

theorem rs_iso_twist {m : ℕ} (M : Finset (Fin m → Bool)) (t : Fin m → Bool) :
    IsIso (twist M t) M := by
  refine ⟨Equiv.refl _, t, ?_⟩
  unfold twist
  rw [Finset.image_image]
  symm
  convert Finset.image_id (s := M) using 2
  funext x
  funext i
  simp

theorem rs_restrict_eq_minor {n m : ℕ} (S : Finset (Fin n → Bool)) (ι : Fin m ↪ Fin n)
    (a : Fin n → Bool) : restrict S ι a = minor S ι a ∅ := by
  ext y
  simp [restrict, minor]

theorem rs_fragile_not_resistant (F : Finset (Fin 3 → Bool)) (hF : IsFragile F) :
    ¬ IsResistant F := by
  obtain ⟨F₀, h6, hiso⟩ := hF
  intro hres
  have h0 := rs_iso_resistant (rs_iso_symm hiso) hres
  have hmem : ∀ c ∈ ({![false, false, false], ![true, false, false], ![false, true, false],
      ![false, false, true], ![true, false, true], ![false, true, true]} : Finset (Fin 3 → Bool)),
      (c ∈ F₀ ↔ c = ![true, false, true] ∨ c = ![false, true, true]) := by
    intro c hc
    have := Finset.ext_iff.1 h6 c
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at this hc
    tauto
  have tw : ∀ c : Fin 3 → Bool, c ∈ twist F₀ (fun _ => false) ↔ c ∈ F₀ := by
    intro c; rw [rs_mem_twist]
    have : vxor c (fun _ => false) = c := by funext i; simp
    rw [this]
  have six1 : ∀ c : Fin 3 → Bool, (∀ i, c i = true → ![true, false, true] i = true) →
      c ∈ ({![false, false, false], ![true, false, false], ![false, true, false],
      ![false, false, true], ![true, false, true], ![false, true, true]} : Finset (Fin 3 → Bool)) ∧
      (c = ![true, false, true] ∨ c = ![false, true, true] → c = ![true, false, true]) := by
    decide
  have six2 : ∀ c : Fin 3 → Bool, (∀ i, c i = true → ![false, true, true] i = true) →
      c ∈ ({![false, false, false], ![true, false, false], ![false, true, false],
      ![false, false, true], ![true, false, true], ![false, true, true]} : Finset (Fin 3 → Bool)) ∧
      (c = ![true, false, true] ∨ c = ![false, true, true] → c = ![false, true, true]) := by
    decide
  have m1 : IsMinimalPoint (twist F₀ (fun _ => false)) ![true, false, true] := by
    refine ⟨(tw _).2 ((hmem _ (by simp)).2 (Or.inl rfl)), fun c hc hle => ?_⟩
    obtain ⟨h1, h2⟩ := six1 c hle
    exact h2 ((hmem c h1).1 ((tw c).1 hc))
  have m2 : IsMinimalPoint (twist F₀ (fun _ => false)) ![false, true, true] := by
    refine ⟨(tw _).2 ((hmem _ (by simp)).2 (Or.inr rfl)), fun c hc hle => ?_⟩
    obtain ⟨h1, h2⟩ := six2 c hle
    exact h2 ((hmem c h1).1 ((tw c).1 hc))
  exact h0 _ _ _ m1 m2 (by decide) 2 ⟨rfl, rfl⟩

theorem rs_zeroOne_not_resistant (k : ℕ) (hk : 4 ≤ k) :
    ¬ IsResistant ({fun _ => false, fun i => decide (i.val ≠ 0)} : Finset (Fin k → Bool)) := by
  intro h
  set x : Fin k → Bool := fun i => decide (i.val = 0 ∨ i.val = 1) with hx
  set b : Fin k → Bool := fun i => decide (i.val ≠ 1) with hb
  set T := ({fun _ => false, fun i => decide (i.val ≠ 0)} : Finset (Fin k → Bool)) with hT
  have mem : ∀ c : Fin k → Bool, c ∈ twist T x ↔ c = x ∨ c = b := by
    intro c
    rw [rs_mem_twist, hT, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left; funext i; have := congrFun h i; simp only [rs_vxor_apply] at this
        revert this
        cases c i <;> by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [hx, h0, h1]
      · right; funext i; have := congrFun h i; simp only [rs_vxor_apply] at this
        revert this
        cases c i <;> by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;>
          simp [hx, hb, h0, h1]
    · rintro (rfl | rfl)
      · left; funext i; simp
      · right; funext i
        by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [hx, hb, h0, h1]
  have mx : IsMinimalPoint (twist T x) x := by
    refine ⟨(mem x).2 (Or.inl rfl), fun c hc hle => ?_⟩
    rcases (mem c).1 hc with rfl | rfl
    · rfl
    · have := hle ⟨2, by omega⟩ (by simp [hb])
      simp [hx] at this
  have mb : IsMinimalPoint (twist T x) b := by
    refine ⟨(mem b).2 (Or.inr rfl), fun c hc hle => ?_⟩
    rcases (mem c).1 hc with rfl | rfl
    · have := hle ⟨1, by omega⟩ (by simp [hx])
      simp [hb] at this
    · rfl
  refine h x x b mx mb ?_ ⟨0, by omega⟩ ⟨by simp [hx], by simp [hb]⟩
  intro hxb
  have := congrFun hxb ⟨1, by omega⟩
  simp [hx, hb] at this


/-- Distinct intersecting minimal points of `S △ X` (a witness of non-resistance). -/
def rsNR {n : ℕ} (S : Finset (Fin n → Bool)) (X a b : Fin n → Bool) : Prop :=
  IsMinimalPoint (twist S X) a ∧ IsMinimalPoint (twist S X) b ∧ a ≠ b ∧
    ∃ i, a i = true ∧ b i = true

/-- The size of the union of the supports of `a` and `b`. -/
def rsSz {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => a i = true ∨ b i = true).card

theorem rs_sz_comm {n : ℕ} (a b : Fin n → Bool) : rsSz a b = rsSz b a := by
  unfold rsSz; congr 1; ext i; simp [or_comm]

theorem rs_tw_shift {n : ℕ} (S : Finset (Fin n → Bool)) (X u c : Fin n → Bool) :
    c ∈ twist S (vxor X u) ↔ vxor c u ∈ twist S X := by
  rw [rs_mem_twist, rs_mem_twist]
  have : vxor c (vxor X u) = vxor (vxor c u) X := by
    funext i; simp only [rs_vxor_apply]; cases c i <;> cases X i <;> cases u i <;> rfl
  rw [this]

theorem rs_minP_mk {n : ℕ} {S : Finset (Fin n → Bool)} {X u a : Fin n → Bool}
    (h1 : vxor a u ∈ twist S X)
    (h2 : ∀ c, vxor c u ∈ twist S X → (∀ i, c i = true → a i = true) → c = a) :
    IsMinimalPoint (twist S (vxor X u)) a :=
  ⟨(rs_tw_shift S X u a).2 h1, fun c hc hle => h2 c ((rs_tw_shift S X u c).1 hc) hle⟩

/-- Contradiction tool: a non-resistance witness inside `U = p ∪ q` that misses a coordinate
of `U` beats the least union. -/
theorem rs_ct {n : ℕ} {S : Finset (Fin n → Bool)} {p q : Fin n → Bool}
    (hmin : ∀ Y a b, rsNR S Y a b → rsSz p q ≤ rsSz a b) {Y a b : Fin n → Bool}
    (h : rsNR S Y a b) (ha : ∀ i, a i = true → (p i || q i) = true)
    (hb : ∀ i, b i = true → (p i || q i) = true)
    (hi : ∃ i, (p i || q i) = true ∧ a i = false ∧ b i = false) : False := by
  have h1 := hmin Y a b h
  have h2 : rsSz a b < rsSz p q := by
    unfold rsSz
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨i, hU, hai, hbi⟩ := hi
      refine ⟨i, ?_, ?_⟩
      · simpa using hU
      · simp [hai, hbi]
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rintro (h | h)
      · simpa using ha i h
      · simpa using hb i h
  omega

theorem rs_cover {n : ℕ} {S : Finset (Fin n → Bool)} {p q : Fin n → Bool}
    (hmin : ∀ Y a b, rsNR S Y a b → rsSz p q ≤ rsSz a b) {Y a b : Fin n → Bool}
    (h : rsNR S Y a b) (ha : ∀ i, a i = true → (p i || q i) = true)
    (hb : ∀ i, b i = true → (p i || q i) = true) :
    ∀ i, (p i || q i) = true → a i = true ∨ b i = true := by
  intro i hU
  by_contra hc
  push Not at hc
  exact rs_ct hmin h ha hb ⟨i, hU, by simpa using hc.1, by simpa using hc.2⟩

theorem rs_shift_min {n : ℕ} {S : Finset (Fin n → Bool)} {Y a : Fin n → Bool} {c : Fin n}
    (ha : IsMinimalPoint (twist S Y) a) (hc : a c = true) :
    IsMinimalPoint (twist S (vxor Y (unitVec c))) (fun i => a i && decide (i ≠ c)) := by
  have e1 : vxor (fun i => a i && decide (i ≠ c)) (unitVec c) = a := by
    funext i; by_cases hi : i = c
    · subst hi; simp [hc]
    · simp [hi]
  refine rs_minP_mk (by rw [e1]; exact ha.1) (fun d hd hle => ?_)
  have hdc : d c = false := by
    by_contra h; have := hle c (by simpa using h); simp at this
  have := ha.2 _ hd (fun i hi => by
    by_cases h : i = c
    · subst h; exact hc
    · have : d i = true := by simpa [h] using hi
      have := hle i this; simp at this; exact this.1)
  funext i
  have := congrFun this i
  by_cases h : i = c
  · subst h; simp [hdc]
  · simp [h] at this ⊢; exact this

theorem rs_unique {n : ℕ} {S : Finset (Fin n → Bool)} {p q : Fin n → Bool}
    (hmin : ∀ Y a b, rsNR S Y a b → rsSz p q ≤ rsSz a b) {Y a b : Fin n → Bool}
    (h : rsNR S Y a b) (ha : ∀ i, a i = true → (p i || q i) = true)
    (hb : ∀ i, b i = true → (p i || q i) = true) {c c' : Fin n}
    (hc : a c = true ∧ b c = true) (hc' : a c' = true ∧ b c' = true) : c = c' := by
  by_contra hne
  obtain ⟨hma, hmb, hab, -⟩ := h
  refine rs_ct hmin (Y := vxor Y (unitVec c)) (a := fun i => a i && decide (i ≠ c))
    (b := fun i => b i && decide (i ≠ c))
    ⟨rs_shift_min hma hc.1, rs_shift_min hmb hc.2, ?_, c', ?_⟩ ?_ ?_ ?_
  · intro he; apply hab; funext i
    by_cases hi : i = c
    · subst hi; rw [hc.1, hc.2]
    · have := congrFun he i; simpa [hi] using this
  · have : c' ≠ c := fun h => hne h.symm
    simp [this, hc'.1, hc'.2]
  · intro i hi; simp at hi; exact ha i hi.1
  · intro i hi; simp at hi; exact hb i hi.1
  · exact ⟨c, ha c hc.1, by simp, by simp⟩

/-- With `|q − p| ≥ 2`, every point of `S △ X` inside `p ∪ q` lies above `p` or `q`. -/
theorem rs_above {n : ℕ} {S : Finset (Fin n → Bool)} {X p q : Fin n → Bool}
    (hmin : ∀ Y a b, rsNR S Y a b → rsSz p q ≤ rsSz a b)
    (hp : IsMinimalPoint (twist S X) p) (hq : IsMinimalPoint (twist S X) q)
    {y y' : Fin n} (hyy : y ≠ y') (hy : q y = true ∧ p y = false)
    (hy' : q y' = true ∧ p y' = false) {w : Fin n → Bool} (hw : w ∈ twist S X)
    (hwU : ∀ i, w i = true → (p i || q i) = true) :
    (∀ i, p i = true → w i = true) ∨ (∀ i, q i = true → w i = true) := by
  obtain ⟨r, hr, hrw⟩ := rs_exists_minimalPoint_le _ w hw
  have hrU : ∀ i, r i = true → (p i || q i) = true := fun i h => hwU i (hrw i h)
  by_cases hrp : r = p
  · subst hrp; exact Or.inl hrw
  by_cases hrq : r = q
  · subst hrq; exact Or.inr hrw
  exfalso
  obtain ⟨i, hri, hpi⟩ : ∃ i, r i = true ∧ p i = true := by
    by_contra hc
    push Not at hc
    apply hrq
    refine hq.2 r hr.1 (fun i hi => ?_)
    have := hrU i hi
    have := hc i hi
    simp_all
  have hcov := rs_cover hmin ⟨hr, hp, hrp, i, hri, hpi⟩ hrU (fun i h => by simp [h])
  have ry : r y = true := by
    rcases hcov y (by simp [hy.1]) with h | h
    · exact h
    · rw [hy.2] at h; exact absurd h (by simp)
  have ry' : r y' = true := by
    rcases hcov y' (by simp [hy'.1]) with h | h
    · exact h
    · rw [hy'.2] at h; exact absurd h (by simp)
  exact hyy (rs_unique hmin ⟨hr, hq, hrq, y, ry, hy.1⟩ hrU (fun i h => by simp [h])
    ⟨ry, hy.1⟩ ⟨ry', hy'.1⟩)

/-- If `P ⊊ w ⊆ P ∪ Q` with `w ∈ S △ X` and every such point is above `P` or `Q`, then `w`
covers `Q − P`. -/
theorem rs_cover_B {n : ℕ} {S : Finset (Fin n → Bool)} {X P Q : Fin n → Bool}
    (hmin : ∀ Y a b, rsNR S Y a b → rsSz P Q ≤ rsSz a b)
    (hP : IsMinimalPoint (twist S X) P) (hQ : IsMinimalPoint (twist S X) Q) (hPQ : P ≠ Q)
    {z : Fin n} (hz : P z = true ∧ Q z = true)
    (hS3 : ∀ w, w ∈ twist S X → (∀ i, w i = true → (P i || Q i) = true) →
      (∀ i, P i = true → w i = true) ∨ (∀ i, Q i = true → w i = true))
    {w : Fin n → Bool} (hw : w ∈ twist S X) (hwU : ∀ i, w i = true → (P i || Q i) = true)
    (hPw : ∀ i, P i = true → w i = true) (hwP : w ≠ P) :
    ∀ b, Q b = true → P b = false → w b = true := by
  intro b hQb hPb
  by_contra hwb
  simp only [Bool.not_eq_true] at hwb
  set u : Fin n → Bool := fun i => w i && !P i with hu
  have huQ : ∀ i, u i = true → Q i = true := by
    intro i hi
    simp only [hu, Bool.and_eq_true, Bool.not_eq_true'] at hi
    have := hwU i hi.1; simp [hi.2] at this; exact this
  set b' : Fin n → Bool := fun i => Q i && !u i with hb'
  have e1 : vxor P u = w := by
    funext i; simp only [rs_vxor_apply, hu]
    cases h : P i
    · simp
    · simp [hPw i h]
  have e2 : vxor b' u = Q := by
    funext i; simp only [rs_vxor_apply, hb']
    cases h : u i
    · simp
    · simp [huQ i h]
  have mP : IsMinimalPoint (twist S (vxor X u)) P := by
    refine rs_minP_mk (by rw [e1]; exact hw) (fun c hc hle => ?_)
    have hvU : ∀ i, vxor c u i = true → (P i || Q i) = true := by
      intro i hi
      simp only [rs_vxor_apply] at hi
      cases hci : c i
      · rw [hci] at hi; simp at hi; simp [huQ i hi]
      · simp [hle i hci]
    rcases hS3 _ hc hvU with h | h
    · funext i
      cases hPi : P i
      · by_contra hci; exact absurd (hle i (by simpa using hci)) (by simp [hPi])
      · have := h i hPi
        simp only [rs_vxor_apply, hu, hPi] at this
        simpa using this
    · exfalso
      have := h b hQb
      simp only [rs_vxor_apply, hu, hwb] at this
      have := hle b (by simpa using this)
      rw [hPb] at this; exact absurd this (by simp)
  have mb : IsMinimalPoint (twist S (vxor X u)) b' := by
    refine rs_minP_mk (by rw [e2]; exact hQ.1) (fun c hc hle => ?_)
    have hcu : ∀ i, c i = true → u i = false := by
      intro i hi; have := hle i hi; simp [hb'] at this; exact this.2
    have := hQ.2 _ hc (fun i hi => by
      simp only [rs_vxor_apply] at hi
      cases hci : c i
      · rw [hci] at hi; simpa using huQ i (by simpa using hi)
      · have := hle i hci; simp [hb'] at this; exact this.1)
    funext i
    have := congrFun this i
    simp only [rs_vxor_apply, hb'] at this ⊢
    cases hci : c i
    · rw [hci] at this; simp at this; rw [← this]; simp
    · rw [hci, hcu i hci] at this; simp at this; rw [← this, hcu i hci]; simp
  obtain ⟨j, hj⟩ : ∃ j, w j = true ∧ P j = false := by
    by_contra hc; push Not at hc; apply hwP; funext i
    cases h : P i
    · by_contra h'; exact absurd (hc i (by simpa using h')) (by simp [h])
    · exact hPw i h
  refine rs_ct hmin (Y := vxor X u) ⟨mP, mb, ?_, z, hz.1, ?_⟩ (fun i h => by simp [h]) ?_ ?_
  · intro he; apply hPQ
    exact hQ.2 P hP.1 (fun i hi => by
      have := congrFun he i; rw [hi] at this; simp [hb'] at this; exact this.1)
  · simp [hb', hu, hz.1, hz.2]
  · intro i hi; simp [hb'] at hi; simp [hi.1]
  · refine ⟨j, by simp [hwU j hj.1], hj.2, ?_⟩
    simp [hb', hu, hj.1, hj.2]

/-- With `|q − p| ≥ 2`, the only points of `S △ X` inside `p ∪ q` are `p` and `q`. -/
theorem rs_face2 {n : ℕ} {S : Finset (Fin n → Bool)} {X p q : Fin n → Bool}
    (hmin : ∀ Y a b, rsNR S Y a b → rsSz p q ≤ rsSz a b)
    (hp : IsMinimalPoint (twist S X) p) (hq : IsMinimalPoint (twist S X) q) (hpq : p ≠ q)
    {z : Fin n} (hz : p z = true ∧ q z = true) {x y y' : Fin n}
    (hx : p x = true ∧ q x = false) (hyy : y ≠ y') (hy : q y = true ∧ p y = false)
    (hy' : q y' = true ∧ p y' = false) :
    ∀ w, w ∈ twist S X → (∀ i, w i = true → (p i || q i) = true) → w = p ∨ w = q := by
  have hS3 := fun w hw hwU => rs_above hmin hp hq hyy hy hy' (w := w) hw hwU
  have hS3' : ∀ w, w ∈ twist S X → (∀ i, w i = true → (q i || p i) = true) →
      (∀ i, q i = true → w i = true) ∨ (∀ i, p i = true → w i = true) := by
    intro w hw hwU
    exact (hS3 w hw (fun i h => by have := hwU i h; simpa [Bool.or_comm] using this)).symm
  have hmin' : ∀ Y a b, rsNR S Y a b → rsSz q p ≤ rsSz a b := by
    intro Y a b h; rw [rs_sz_comm]; exact hmin Y a b h
  set U : Fin n → Bool := fun i => p i || q i with hUdef
  have face3 : ∀ w, w ∈ twist S X → (∀ i, w i = true → (p i || q i) = true) →
      w = p ∨ w = q ∨ w = U := by
    intro w hw hwU
    rcases hS3 w hw hwU with h | h
    · by_cases hwp : w = p
      · exact Or.inl hwp
      have hB := rs_cover_B hmin hp hq hpq hz hS3 hw hwU h hwp
      right; right; funext i
      cases hwi : w i
      · cases hpi : p i
        · cases hqi : q i
          · simp [hUdef, hpi, hqi]
          · have := hB i hqi hpi; rw [hwi] at this; exact absurd this (by simp)
        · have := h i hpi; rw [hwi] at this; exact absurd this (by simp)
      · exact (hwU i hwi).symm
    · by_cases hwq : w = q
      · exact Or.inr (Or.inl hwq)
      have hA := rs_cover_B hmin' hq hp (Ne.symm hpq) ⟨hz.2, hz.1⟩ hS3' hw
        (fun i h => by have := hwU i h; simpa [Bool.or_comm] using this) h hwq
      right; right; funext i
      cases hwi : w i
      · cases hqi : q i
        · cases hpi : p i
          · simp [hUdef, hpi, hqi]
          · have := hA i hpi hqi; rw [hwi] at this; exact absurd this (by simp)
        · have := h i hqi; rw [hwi] at this; exact absurd this (by simp)
      · exact (hwU i hwi).symm
  have hxy : x ≠ y := by rintro rfl; rw [hx.1] at hy; simp at hy
  have hy'x : y' ≠ x := by rintro rfl; rw [hx.1] at hy'; simp at hy'
  have hzx : z ≠ x := by rintro rfl; rw [hx.2] at hz; simp at hz
  have hzy : z ≠ y := by rintro rfl; rw [hy.2] at hz; simp at hz
  have hUno : U ∉ twist S X := by
    intro hUm
    set u : Fin n → Bool := fun i => decide (i = x) || decide (i = y) with hu
    set a := vxor p u with ha
    set b := vxor U u with hb
    have huU : ∀ i, u i = true → U i = true := by
      intro i hi
      simp only [hu, Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with rfl | rfl
      · simp [hUdef, hx.1]
      · simp [hUdef, hy.1]
    have hvU : ∀ g c, (∀ i, g i = true → U i = true) →
        (∀ i, c i = true → vxor g u i = true) → ∀ i, vxor c u i = true → U i = true := by
      intro g c hg hc i hi
      simp only [rs_vxor_apply] at hi
      cases hui : u i
      · rw [hui] at hi; simp at hi
        have := hc i hi; rw [rs_vxor_apply, hui] at this; simp at this; exact hg i this
      · exact huU i hui
    have hpU : ∀ i, p i = true → U i = true := fun i h => by simp [hUdef, h]
    have au : vxor a u = p := by simp [ha]
    have bu : vxor b u = U := by simp [hb]
    have ax : a x = false := by simp [ha, hu, hx.1]
    have ay : a y = true := by simp [ha, hu, hy.2, hxy.symm]
    have ay' : a y' = false := by simp [ha, hu, hy'.2, hy'x, hyy.symm]
    have bx : b x = false := by simp [hb, hu, hUdef, hx.1]
    have bY : b y = false := by simp [hb, hu, hUdef, hy.1, hxy.symm]
    have az : a z = true := by simp [ha, hu, hz.1, hzx, hzy]
    have bz : b z = true := by simp [hb, hu, hUdef, hz.1, hzx, hzy]
    have qx : vxor q u x = true := by simp [hu, hx.2]
    have Uy' : vxor U u y' = true := by simp [hu, hUdef, hy'.1, hy'x, hyy.symm]
    have ma : IsMinimalPoint (twist S (vxor X u)) a := by
      refine rs_minP_mk (by rw [au]; exact hp.1) (fun c hc hle => ?_)
      rcases face3 _ hc (hvU p c hpU (fun i h => by simpa [ha] using hle i h)) with h | h | h
      · exact rs_eq_of_vxor h
      · exfalso
        have hc' : c = vxor q u := rs_eq_of_vxor h
        have := hle x (by rw [hc']; exact qx); rw [ax] at this; simp at this
      · exfalso
        have hc' : c = vxor U u := rs_eq_of_vxor h
        have := hle y' (by rw [hc']; exact Uy'); rw [ay'] at this; simp at this
    have mb : IsMinimalPoint (twist S (vxor X u)) b := by
      refine rs_minP_mk (by rw [bu]; exact hUm) (fun c hc hle => ?_)
      rcases face3 _ hc (hvU U c (fun i h => h) (fun i h => by simpa [hb] using hle i h))
        with h | h | h
      · exfalso
        have hc' : c = a := rs_eq_of_vxor h
        have := hle y (by rw [hc']; exact ay); rw [bY] at this; simp at this
      · exfalso
        have hc' : c = vxor q u := rs_eq_of_vxor h
        have := hle x (by rw [hc']; exact qx); rw [bx] at this; simp at this
      · exact rs_eq_of_vxor h
    have haU : ∀ i, a i = true → U i = true := by
      intro i h; simp only [ha, rs_vxor_apply] at h
      cases hpi : p i
      · rw [hpi] at h; simp at h; exact huU i h
      · exact hpU i hpi
    have hbU : ∀ i, b i = true → U i = true := by
      intro i h; simp only [hb, rs_vxor_apply] at h
      cases hUi : U i
      · rw [hUi] at h; simp at h; exact absurd (huU i h) (by rw [hUi]; simp)
      · rfl
    refine rs_ct hmin (Y := vxor X u) ⟨ma, mb, ?_, z, az, bz⟩ haU hbU ?_
    · intro he; have := congrFun he y; rw [ay, bY] at this; simp at this
    · exact ⟨x, by simp [hx.1], ax, bx⟩
  intro w hw hwU
  rcases face3 w hw hwU with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · subst h; exact absurd hw hUno

theorem rs_mem_minor_tw {n m : ℕ} (S : Finset (Fin n → Bool)) (ι : Fin m ↪ Fin n)
    (X : Fin n → Bool) (J : Finset (Fin n)) (y' : Fin m → Bool) :
    y' ∈ twist (minor S ι X J) (fun k => X (ι k)) ↔
      ∃ w, w ∈ twist S X ∧ (∀ k, w (ι k) = y' k) ∧
        ∀ j, (∀ k, ι k ≠ j) → j ∉ J → w j = false := by
  rw [rs_mem_twist]
  unfold minor
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨vxor s X, by rw [rs_mem_twist]; simpa using hs, fun k => ?_, fun j hj hJ => ?_⟩
    · have := h1 k; simp only [rs_vxor_apply] at this ⊢; rw [this]; simp
    · simp [h2 j hj hJ]
  · rintro ⟨w, hw, h1, h2⟩
    refine ⟨vxor w X, (rs_mem_twist S X w).1 hw, fun k => ?_, fun j hj hJ => ?_⟩
    · simp [h1 k]
    · simp [h2 j hj hJ]

theorem rs_fragile_of_face {n : ℕ} (M : Finset (Fin 3 → Bool)) (t : Fin 3 → Bool)
    (ι : Fin 3 ↪ Fin n) (G : (Fin n → Bool) → Prop)
    (hmem : ∀ y', y' ∈ twist M t ↔ ∃ w, G w ∧ ∀ k, w (ι k) = y' k)
    (p q : Fin n → Bool) (Gp : G p) (Gq : G q)
    (hp3 : ∀ k, p (ι k) = ![true, false, true] k) (hq3 : ∀ k, q (ι k) = ![false, true, true] k)
    (hgood : ∀ w, G w →
      ((w (ι 0) && w (ι 1)) || (w (ι 0) && w (ι 2)) || (w (ι 1) && w (ι 2))) = true) :
    IsFragile M := by
  refine ⟨twist M t, ?_, rs_iso_twist M t⟩
  have h101 : ![true, false, true] ∈ twist M t := (hmem _).2 ⟨p, Gp, hp3⟩
  have h011 : ![false, true, true] ∈ twist M t := (hmem _).2 ⟨q, Gq, hq3⟩
  have bad : ∀ c, c ∈ twist M t → ((c 0 && c 1) || (c 0 && c 2) || (c 1 && c 2)) = true := by
    intro c hc
    obtain ⟨w, hw, hk⟩ := (hmem c).1 hc
    rw [← hk 0, ← hk 1, ← hk 2]; exact hgood w hw
  ext c
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, h6⟩
    have hb := bad c hc
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (left; rfl) | (right; rfl) | (exfalso; revert hb; decide)
  · rintro (rfl | rfl)
    · exact ⟨h101, by simp⟩
    · exact ⟨h011, by simp⟩

theorem rs_tk_restrict {n : ℕ} (S : Finset (Fin n → Bool)) (X p q : Fin n → Bool) (z : Fin n)
    (hp : p ∈ twist S X) (hq : q ∈ twist S X) (hz : p z = true ∧ q z = true)
    (hz1 : ∀ c, p c = true → q c = true → c = z)
    (hface : ∀ w, w ∈ twist S X → (∀ i, w i = true → (p i || q i) = true) → w = p ∨ w = q)
    (hcard : 4 ≤ (Finset.univ.filter fun i => (p i || q i) = true).card) :
    ∃ k, 4 ≤ k ∧
      HasRestriction S ({fun _ => false, fun i => decide (i.val ≠ 0)} : Finset (Fin k → Bool)) := by
  set U' := Finset.univ.filter fun i => (p i || q i) = true with hU'
  have hzU' : z ∈ U' := by simp [hU', hz.1]
  have hd : 0 < U'.card := by omega
  set k0 : Fin U'.card := U'.equivFin ⟨z, hzU'⟩
  set o : Fin U'.card := ⟨0, hd⟩
  set f : Fin U'.card → Fin n := fun k => (U'.equivFin.symm (Equiv.swap o k0 k)).1 with hf
  have finj : Function.Injective f := fun a b h =>
    (Equiv.swap o k0).injective (U'.equivFin.symm.injective (Subtype.ext h))
  set ι : Fin U'.card ↪ Fin n := ⟨f, finj⟩
  have hι : ∀ k, ι k = f k := fun _ => rfl
  have hι0 : ι o = z := by simp [hι, hf, k0]
  have hιU : ∀ k, (p (ι k) || q (ι k)) = true := by
    intro k
    have := (U'.equivFin.symm (Equiv.swap o k0 k)).2
    rw [hι, hf]; simpa [hU'] using this
  have hUι : ∀ j, (p j || q j) = true → ∃ k, ι k = j := by
    intro j hj
    refine ⟨Equiv.swap o k0 (U'.equivFin ⟨j, by simpa [hU'] using hj⟩), ?_⟩
    simp [hι, hf]
  refine ⟨U'.card, hcard, by omega, ι, X, Equiv.refl _, fun k => xor (p (ι k)) (X (ι k)), ?_⟩
  set P : Fin U'.card → Bool := fun k => xor (p (ι k)) (X (ι k))
  set Q : Fin U'.card → Bool := fun k => xor (q (ι k)) (X (ι k))
  have hR : restrict S ι X = {P, Q} := by
    ext y
    unfold restrict
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨s, hs, h1, h2⟩
      have hw : vxor s X ∈ twist S X := by rw [rs_mem_twist]; simpa using hs
      have hwU : ∀ i, vxor s X i = true → (p i || q i) = true := by
        intro i hi
        by_cases h : ∃ k, ι k = i
        · obtain ⟨k, rfl⟩ := h; exact hιU k
        · push Not at h; simp [h2 i h] at hi
      rcases hface _ hw hwU with h | h
      · left; funext k; rw [← h1 k]; simp [P, ← h]
      · right; funext k; rw [← h1 k]; simp [Q, ← h]
    · have off : ∀ (g : Fin n → Bool), (∀ i, g i = true → (p i || q i) = true) →
          ∀ j, (∀ k, ι k ≠ j) → g j = false := by
        intro g hg j hj
        by_contra hgj
        obtain ⟨k, hk⟩ := hUι j (hg j (by simpa using hgj))
        exact hj k hk
      rintro (rfl | rfl)
      · refine ⟨vxor p X, (rs_mem_twist S X p).1 hp, fun k => rfl, fun j hj => ?_⟩
        simp [off p (fun i h => by simp [h]) j hj]
      · refine ⟨vxor q X, (rs_mem_twist S X q).1 hq, fun k => rfl, fun j hj => ?_⟩
        simp [off q (fun i h => by simp [h]) j hj]
  rw [hR, Finset.image_insert, Finset.image_singleton]
  have e1 : vxor (fun j => P ((Equiv.refl (Fin U'.card)).symm j))
      (fun k => xor (p (ι k)) (X (ι k))) = fun _ => false := by
    funext k; simp [P]
  have e2 : vxor (fun j => Q ((Equiv.refl (Fin U'.card)).symm j))
      (fun k => xor (p (ι k)) (X (ι k))) = fun i => decide (i.val ≠ 0) := by
    funext k
    simp only [Q, rs_vxor_apply, Equiv.refl_symm, Equiv.refl_apply]
    by_cases hk : k = o
    · subst hk; rw [hι0]; simp [hz.1, hz.2, o]
    · have hne : ι k ≠ z := by rw [← hι0]; exact fun h => hk (ι.injective h)
      have hkv : k.val ≠ 0 := fun h => hk (Fin.ext h)
      have hU := hιU k
      cases hpk : p (ι k) <;> cases hqk : q (ι k)
      · rw [hpk, hqk] at hU; simp at hU
      · simp [hkv]
      · simp [hkv]
      · exact absurd (hz1 _ hpk hqk) hne
  rw [e1, e2]

theorem rs_iso_refl {m : ℕ} (M : Finset (Fin m → Bool)) : IsIso M M := by
  refine ⟨Equiv.refl _, fun _ => false, ?_⟩
  symm
  convert Finset.image_id (s := M) using 2
  funext x
  funext i
  simp

theorem rs_four {α : Type*} [DecidableEq α] (s : Finset α) {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) : 4 ≤ s.card := by
  have hsub : ({a, b, c, d} : Finset α) ⊆ s := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a, b, c, d} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  exact h4 ▸ Finset.card_le_card hsub

/-- A non-resistant set has a fragile minor, and a fragile or `{0ᵏ, 1ᵏ − e₁}` (k ≥ 4)
restriction. -/
theorem rs_key {n : ℕ} (S : Finset (Fin n → Bool)) (hS : ¬ IsResistant S) :
    (∃ (ι : Fin 3 ↪ Fin n) (a : Fin n → Bool) (J : Finset (Fin n)),
        IsFragile (minor S ι a J)) ∧
      ((∃ F : Finset (Fin 3 → Bool), IsFragile F ∧ HasRestriction S F) ∨
        ∃ k : ℕ, 4 ≤ k ∧ HasRestriction S
          ({fun _ => false, fun i => decide (i.val ≠ 0)} : Finset (Fin k → Bool))) := by
  classical
  have hex : ∃ d, ∃ X a b, rsNR S X a b ∧ rsSz a b = d := by
    unfold IsResistant at hS
    push Not at hS
    obtain ⟨X, a, b, ha, hb, hab, i, hi⟩ := hS
    exact ⟨_, X, a, b, ⟨ha, hb, hab, i, hi⟩, rfl⟩
  obtain ⟨X, p, q, ⟨hp, hq, hpq, z, hz⟩, hsz⟩ := Nat.find_spec hex
  have hmin : ∀ Y a b, rsNR S Y a b → rsSz p q ≤ rsSz a b := fun Y a b h =>
    hsz ▸ Nat.find_min' hex ⟨Y, a, b, h, rfl⟩
  have hpU : ∀ i, p i = true → (p i || q i) = true := fun i h => by simp [h]
  have hqU : ∀ i, q i = true → (p i || q i) = true := fun i h => by simp [h]
  have hz1 : ∀ c, p c = true → q c = true → c = z := fun c h1 h2 =>
    rs_unique hmin ⟨hp, hq, hpq, z, hz⟩ hpU hqU ⟨h1, h2⟩ hz
  obtain ⟨x, hx⟩ : ∃ x, p x = true ∧ q x = false := by
    by_contra hc; push Not at hc
    exact hpq (hq.2 p hp.1 (fun i hi => by have := hc i hi; simpa using this))
  obtain ⟨y, hy⟩ : ∃ y, q y = true ∧ p y = false := by
    by_contra hc; push Not at hc
    exact hpq (hp.2 q hq.1 (fun i hi => by have := hc i hi; simpa using this)).symm
  have hxy : x ≠ y := by rintro rfl; rw [hx.1] at hy; simp at hy
  have hxz : x ≠ z := by rintro rfl; rw [hx.2] at hz; simp at hz
  have hyz : y ≠ z := by rintro rfl; rw [hy.2] at hz; simp at hz
  have inj3 : Function.Injective ![x, y, z] := by
    intro i j h
    have hs := fun (h : y = x) => hxy h.symm
    have hs2 := fun (h : z = x) => hxz h.symm
    have hs3 := fun (h : z = y) => hyz h.symm
    fin_cases i <;> fin_cases j <;> simp at h <;> first | rfl | exact absurd h ‹_›
  set ι3 : Fin 3 ↪ Fin n := ⟨![x, y, z], inj3⟩ with hι3
  have e0 : ι3 0 = x := rfl
  have e1 : ι3 1 = y := rfl
  have e2 : ι3 2 = z := rfl
  have hp3 : ∀ k, p (ι3 k) = ![true, false, true] k := by
    intro k; fin_cases k
    · simp [e0, hx.1]
    · simp [e1, hy.2]
    · simp [e2, hz.1]
  have hq3 : ∀ k, q (ι3 k) = ![false, true, true] k := by
    intro k; fin_cases k
    · simp [e0, hx.2]
    · simp [e1, hy.1]
    · simp [e2, hz.2]
  have hι3U : ∀ k, (p (ι3 k) || q (ι3 k)) = true := by
    intro k; rw [hp3, hq3]; fin_cases k <;> rfl
  set G : (Fin n → Bool) → Prop := fun w => w ∈ twist S X ∧ ∀ i, w i = true → (p i || q i) = true
    with hG
  set U' := Finset.univ.filter fun i => (p i || q i) = true with hU'
  by_cases hbig : (∃ y', y' ≠ y ∧ q y' = true ∧ p y' = false) ∨
      (∃ x', x' ≠ x ∧ p x' = true ∧ q x' = false)
  · have hface : ∀ w, w ∈ twist S X → (∀ i, w i = true → (p i || q i) = true) →
        w = p ∨ w = q := by
      rcases hbig with ⟨y', hy'y, hy'⟩ | ⟨x', hx'x, hx'⟩
      · exact rs_face2 hmin hp hq hpq hz hx (Ne.symm hy'y) hy hy'
      · intro w hw hwU
        have hmin' : ∀ Y a b, rsNR S Y a b → rsSz q p ≤ rsSz a b := by
          intro Y a b h; rw [rs_sz_comm]; exact hmin Y a b h
        exact (rs_face2 hmin' hq hp (Ne.symm hpq) ⟨hz.2, hz.1⟩ hy (Ne.symm hx'x) hx hx' w hw
          (fun i h => by have := hwU i h; simpa [Bool.or_comm] using this)).symm
    have hcard : 4 ≤ U'.card := by
      have mem : ∀ i, (p i = true ∨ q i = true) → i ∈ U' := fun i h => by simpa [hU'] using h
      rcases hbig with ⟨y', hy'y, hy'⟩ | ⟨x', hx'x, hx'⟩
      · have hxy' : x ≠ y' := by rintro rfl; rw [hx.1] at hy'; simp at hy'
        have hy'z : y' ≠ z := by rintro rfl; rw [hy'.2] at hz; simp at hz
        exact rs_four U' hxy hxy' hxz (Ne.symm hy'y) hyz hy'z (mem x (Or.inl hx.1))
          (mem y (Or.inr hy.1)) (mem y' (Or.inr hy'.1)) (mem z (Or.inl hz.1))
      · have hx'y : x' ≠ y := by rintro rfl; rw [hx'.1] at hy; simp at hy
        have hx'z : x' ≠ z := by rintro rfl; rw [hx'.2] at hz; simp at hz
        exact rs_four U' (Ne.symm hx'x) hxy hxz hx'y hx'z hyz (mem x (Or.inl hx.1))
          (mem x' (Or.inl hx'.1)) (mem y (Or.inr hy.1)) (mem z (Or.inl hz.1))
    refine ⟨⟨ι3, X, U', rs_fragile_of_face _ (fun k => X (ι3 k)) ι3 G (fun y' => ?_) p q ⟨hp.1, hpU⟩
      ⟨hq.1, hqU⟩ hp3 hq3 ?_⟩,
      Or.inr (rs_tk_restrict S X p q z hp.1 hq.1 hz hz1 hface hcard)⟩
    · rw [rs_mem_minor_tw]
      constructor
      · rintro ⟨w, hw, hk, hJ⟩
        refine ⟨w, ⟨hw, fun i hi => ?_⟩, hk⟩
        by_contra h
        have hrng : ∀ k, ι3 k ≠ i := fun k hk => h (hk ▸ hι3U k)
        have := hJ i hrng (by simpa [hU'] using h)
        rw [hi] at this; exact absurd this (by simp)
      · rintro ⟨w, ⟨hw, hwU⟩, hk⟩
        refine ⟨w, hw, hk, fun j _ hjJ => ?_⟩
        by_contra h
        exact hjJ (by simpa [hU'] using hwU j (by simpa using h))
    · rintro w ⟨hw, hwU⟩
      rcases hface w hw hwU with rfl | rfl
      · rw [hp3, hp3, hp3]; rfl
      · rw [hq3, hq3, hq3]; rfl
  · push Not at hbig
    obtain ⟨hB1, hA1⟩ := hbig
    have hU3 : ∀ i, (p i || q i) = true → i = x ∨ i = y ∨ i = z := by
      intro i hi
      cases hpi : p i <;> cases hqi : q i
      · rw [hpi, hqi] at hi; simp at hi
      · by_contra h; push Not at h; exact absurd (hB1 i h.2.1 hqi) (by simp [hpi])
      · by_contra h; push Not at h; exact absurd (hA1 i h.1 hpi) (by simp [hqi])
      · exact Or.inr (Or.inr (hz1 i hpi hqi))
    have hrng : ∀ j, (p j || q j) = true → ∃ k, ι3 k = j := by
      intro j hj
      rcases hU3 j hj with rfl | rfl | rfl
      · exact ⟨0, e0⟩
      · exact ⟨1, e1⟩
      · exact ⟨2, e2⟩
    have hfr : IsFragile (minor S ι3 X ∅) := by
      refine rs_fragile_of_face _ (fun k => X (ι3 k)) ι3 G (fun y' => ?_) p q ⟨hp.1, hpU⟩ ⟨hq.1, hqU⟩ hp3 hq3 ?_
      · rw [rs_mem_minor_tw]
        constructor
        · rintro ⟨w, hw, hk, hJ⟩
          refine ⟨w, ⟨hw, fun i hi => ?_⟩, hk⟩
          by_contra h
          have hr : ∀ k, ι3 k ≠ i := fun k hk => h (hk ▸ hι3U k)
          have := hJ i hr (Finset.notMem_empty i)
          rw [hi] at this; exact absurd this (by simp)
        · rintro ⟨w, ⟨hw, hwU⟩, hk⟩
          refine ⟨w, hw, hk, fun j hj _ => ?_⟩
          by_contra h
          obtain ⟨k, hk'⟩ := hrng j (hwU j (by simpa using h))
          exact hj k hk'
      · rintro w ⟨hw, hwU⟩
        cases hwy : w y
        · have hwp : w = p := hp.2 w hw (fun i hi => by
            rcases hU3 i (hwU i hi) with rfl | rfl | rfl
            · exact hx.1
            · rw [hwy] at hi; exact absurd hi (by simp)
            · exact hz.1)
          subst hwp; rw [hp3, hp3, hp3]; rfl
        · cases hwx : w x
          · have hwq : w = q := hq.2 w hw (fun i hi => by
              rcases hU3 i (hwU i hi) with rfl | rfl | rfl
              · rw [hwx] at hi; exact absurd hi (by simp)
              · exact hy.1
              · exact hz.2)
            subst hwq; rw [hq3, hq3, hq3]; rfl
          · rw [e0, e1, hwx, hwy]; rfl
    refine ⟨⟨ι3, X, ∅, hfr⟩, Or.inl ⟨minor S ι3 X ∅, hfr, by norm_num, ι3, X, ?_⟩⟩
    rw [rs_restrict_eq_minor]
    exact rs_iso_refl _

end ResistantSets.Common

open ResistantSets ResistantSets.Common in
theorem solution {n : ℕ} (_hn : 1 ≤ n) (S : Finset (Fin n → Bool)) :
    (IsResistant S ↔
      ((¬ ∃ F : Finset (Fin 3 → Bool), IsFragile F ∧ HasRestriction S F) ∧
        ∀ k : ℕ, 4 ≤ k →
          ¬ HasRestriction S
              ({fun _ => false, fun i => decide (i.val ≠ 0)} : Finset (Fin k → Bool)))) ∧
    (IsResistant S ↔
      ¬ ∃ (ι : Fin 3 ↪ Fin n) (a : Fin n → Bool) (J : Finset (Fin n)),
          IsFragile (minor S ι a J)) := by
  refine ⟨⟨fun hS => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩, ⟨fun hS => ?_, fun h => ?_⟩⟩
  · rintro ⟨F, hF, -, ι, a, hiso⟩
    refine rs_fragile_not_resistant F hF (rs_iso_resistant hiso ?_)
    rw [rs_restrict_eq_minor]; exact rs_remark_3_2 S hS ι a ∅
  · rintro k hk ⟨-, ι, a, hiso⟩
    refine rs_zeroOne_not_resistant k hk (rs_iso_resistant hiso ?_)
    rw [rs_restrict_eq_minor]; exact rs_remark_3_2 S hS ι a ∅
  · by_contra hS
    rcases (rs_key S hS).2 with h | ⟨k, hk, h⟩
    · exact h1 h
    · exact h2 k hk h
  · rintro ⟨ι, a, J, hF⟩
    exact rs_fragile_not_resistant _ hF (rs_remark_3_2 S hS ι a J)
  · by_contra hS
    exact h (rs_key S hS).1
