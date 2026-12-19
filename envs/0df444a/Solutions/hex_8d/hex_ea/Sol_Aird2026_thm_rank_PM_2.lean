-- Prove2me | solution 2 for Aird2026.thm_rank_PM
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:40:26.19452+00:00
-- url     : https://prove2.me/submissions/c1b34246-c370-4f9e-b4b2-6391644da15d

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

namespace D1

lemma mem_set {G : Type*} [Group G] [Finite G] :
    ∃ k, k ∈ {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤} := by
  classical
  haveI := Fintype.ofFinite G
  exact ⟨_, Finset.univ, rfl, by simp⟩

lemma grank_mono {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (hf : Function.Surjective f) : Aird2026.grank H ≤ Aird2026.grank G := by
  classical
  obtain ⟨S, hS, hc⟩ := Nat.sInf_mem (mem_set (G := G))
  unfold Aird2026.grank
  refine le_trans (Nat.sInf_le ⟨S.image f, rfl, ?_⟩) ?_
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hc, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr hf
  · rw [← hS]; exact Finset.card_image_le

theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.grank (Aird2026.PMnm n m)ˣ = Aird2026.grank (Aird2026.PGLnm n m) := by
  haveI : NeZero m := ⟨by omega⟩
  let π : Aird2026.Mnm n m →* Aird2026.PMnm n m := (Aird2026.scalarCon n m).mk'
  have hπ : ∀ A B : Aird2026.Mnm n m, π A = π B ↔ ∃ u : (ZMod m)ˣ, A = (u : ZMod m) • B := by
    intro A B
    exact Con.eq (Aird2026.scalarCon n m)
  have hsurj : Function.Surjective π := Con.mk'_surjective
  haveI : Finite (Aird2026.PMnm n m) := Finite.of_surjective π hsurj
  let φ : Aird2026.GLnm n m →* (Aird2026.PMnm n m)ˣ := Units.map π
  have hφs : Function.Surjective φ := by
    intro v
    obtain ⟨A, hA⟩ := hsurj (v : Aird2026.PMnm n m)
    obtain ⟨B, hB⟩ := hsurj (↑v⁻¹ : Aird2026.PMnm n m)
    have h1 : π (A * B) = π 1 := by
      rw [map_mul, hA, hB, map_one]
      simp
    obtain ⟨u, hu⟩ := (hπ _ _).1 h1
    have h2 : A * ((↑u⁻¹ : ZMod m) • B) = 1 := by
      rw [Matrix.mul_smul, hu, smul_smul]
      simp
    have h3 : ((↑u⁻¹ : ZMod m) • B) * A = 1 := mul_eq_one_comm.1 h2
    refine ⟨⟨A, _, h2, h3⟩, ?_⟩
    ext
    simp [φ, hA]
  have hφk : ∀ g : Aird2026.GLnm n m, φ g = 1 ↔ g ∈ Subgroup.center (Aird2026.GLnm n m) := by
    intro g
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    constructor
    · intro h
      have h' : π (g : Aird2026.Mnm n m) = π 1 := by
        have := congrArg Units.val h
        simpa [φ] using this
      obtain ⟨u, hu⟩ := (hπ _ _).1 h'
      refine ⟨u, ?_⟩
      ext i j
      have := congrFun (congrFun hu i) j
      simp [Matrix.one_apply] at this
      by_cases hij : i = j
      · subst hij
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, this]
      · simp [Matrix.GeneralLinearGroup.scalar, hij, Matrix.scalar_apply, this]
    · rintro ⟨u, rfl⟩
      ext
      show π _ = π 1
      rw [hπ]
      refine ⟨u, ?_⟩
      ext i j
      by_cases hij : i = j <;> simp [Matrix.GeneralLinearGroup.scalar, hij, Matrix.one_apply]
  haveI : Finite (Aird2026.PGLnm n m) :=
    Finite.of_surjective (Matrix.ProjGenLinGroup.mk : Aird2026.GLnm n m →* _)
      Matrix.ProjGenLinGroup.mk_surjective
  let f : Aird2026.PGLnm n m →* (Aird2026.PMnm n m)ˣ :=
    QuotientGroup.lift (Subgroup.center (Aird2026.GLnm n m)) φ (fun g hg => (hφk g).2 hg)
  have hfs : Function.Surjective f := by
    intro v
    obtain ⟨g, hg⟩ := hφs v
    exact ⟨Matrix.ProjGenLinGroup.mk g, hg⟩
  have hfi : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    induction x using Matrix.ProjGenLinGroup.induction_on with
    | mk g =>
      have : φ g = 1 := hx
      simpa using (Matrix.ProjGenLinGroup.mk_eq_one).2 ((hφk g).1 this)
  let e := MulEquiv.ofBijective f ⟨hfi, hfs⟩
  apply le_antisymm
  · exact grank_mono (G := Aird2026.PGLnm n m) f hfs
  · exact grank_mono (G := (Aird2026.PMnm n m)ˣ) e.symm.toMonoidHom e.symm.surjective

end D1


theorem lemUR (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.grank (Aird2026.PMnm n m)ˣ = Aird2026.grank (Aird2026.PGLnm n m) :=
  D1.main n m hn hm


namespace D2
open Matrix Aird2026

def KF {n m : ℕ} (k : ℕ) (A : Mnm n m) : Prop :=
  ∀ i j : Fin n, (i.val < k ∨ j.val < k) → A i j = if i = j then 1 else 0

def StepK {n m : ℕ} (k : ℕ) (A B : Mnm n m) : Prop :=
  ∃ E : Mnm n m, IsUnit E ∧ KF k E ∧ (B = E * A ∨ B = A * E)

abbrev Reach {n m : ℕ} (k : ℕ) := Relation.ReflTransGen (StepK (n := n) (m := m) k)

lemma kf_mul_right {n m k : ℕ} {A E : Mnm n m} (hA : KF k A) (hE : KF k E) : KF k (A * E) := by
  intro i j h
  rcases h with h | h
  · simp only [mul_apply, hA i _ (Or.inl h)]
    simp [hE i j (Or.inl h)]
  · simp only [mul_apply, hE _ j (Or.inr h)]
    simp [hA i j (Or.inr h)]

lemma kf_mul_left {n m k : ℕ} {A E : Mnm n m} (hA : KF k A) (hE : KF k E) : KF k (E * A) := by
  intro i j h
  rcases h with h | h
  · simp only [mul_apply, hE i _ (Or.inl h)]
    simp [hA i j (Or.inl h)]
  · simp only [mul_apply, hA _ j (Or.inr h)]
    simp [hE i j (Or.inr h)]

lemma reach_kf {n m k : ℕ} {A B : Mnm n m} (h : Reach k A B) (hA : KF k A) : KF k B := by
  induction h with
  | refl => exact hA
  | tail _ hs ih =>
    obtain ⟨E, _, hE, h | h⟩ := hs
    · rw [h]; exact kf_mul_left ih hE
    · rw [h]; exact kf_mul_right ih hE

lemma reach_mem {n m k : ℕ} (S : Submonoid (Mnm n m)) (hS : ∀ U : Mnm n m, IsUnit U → U ∈ S)
    {A B : Mnm n m} (h : Reach k A B) (hB : B ∈ S) : A ∈ S := by
  induction h with
  | refl => exact hB
  | @tail b c _ hs ih =>
    apply ih
    obtain ⟨E, hEu, _, h | h⟩ := hs
    · obtain ⟨u, rfl⟩ := hEu
      have : b = ((u⁻¹ : (Mnm n m)ˣ) : Mnm n m) * c := by
        rw [h, ← mul_assoc]; simp
      rw [this]; exact S.mul_mem (hS _ (Units.isUnit _)) hB
    · obtain ⟨u, rfl⟩ := hEu
      have : b = c * ((u⁻¹ : (Mnm n m)ˣ) : Mnm n m) := by
        rw [h, mul_assoc]; simp
      rw [this]; exact S.mul_mem hB (hS _ (Units.isUnit _))

lemma reach_trans {n m k : ℕ} {A B C : Mnm n m} (h1 : Reach k A B) (h2 : Reach k B C) :
    Reach k A C := Relation.ReflTransGen.trans h1 h2

lemma reach_transpose {n m k : ℕ} {A B : Mnm n m} (h : Reach k A B) : Reach k Aᵀ Bᵀ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine Relation.ReflTransGen.tail ih ?_
    obtain ⟨E, hEu, hE, h | h⟩ := hs
    · refine ⟨Eᵀ, ?_, ?_, Or.inr ?_⟩
      · rw [isUnit_iff_isUnit_det] at *; rwa [det_transpose]
      · intro i j hij
        have := hE j i (hij.symm)
        simp only [transpose_apply, this]
        simp [eq_comm]
      · rw [h, transpose_mul]
    · refine ⟨Eᵀ, ?_, ?_, Or.inl ?_⟩
      · rw [isUnit_iff_isUnit_det] at *; rwa [det_transpose]
      · intro i j hij
        have := hE j i (hij.symm)
        simp only [transpose_apply, this]
        simp [eq_comm]
      · rw [h, transpose_mul]

lemma unit_one_add {n m : ℕ} (N : Mnm n m) (h : N * N = 0) : IsUnit (1 + N) :=
  IsNilpotent.isUnit_one_add ⟨2, by simpa [pow_two] using h⟩

lemma elem_isUnit {n m : ℕ} {i j : Fin n} (h : i ≠ j) (c : ZMod m) : IsUnit (elem n m i j c) := by
  unfold elem
  apply unit_one_add
  simp [single_mul_single_of_ne, Ne.symm h]

lemma cadd_apply {n m : ℕ} (B : Mnm n m) (i j : Fin n) (c : ZMod m) (r s : Fin n) :
    (B * elem n m i j c) r s = B r s + if s = j then B r i * c else 0 := by
  unfold elem
  simp [mul_add, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_add_distrib]
  simp [one_apply, ite_and]
  by_cases hs : s = j <;> simp [hs, eq_comm] <;> intro e <;> exact absurd e.symm hs

lemma reach_cadd {n m k : ℕ} (B : Mnm n m) {i j : Fin n} (h : i ≠ j) (hi : k ≤ i.val)
    (hj : k ≤ j.val) (c : ZMod m) : Reach k B (B * elem n m i j c) := by
  refine Relation.ReflTransGen.single ⟨elem n m i j c, elem_isUnit h c, ?_, Or.inr rfl⟩
  intro r s hrs
  unfold elem
  have h1 : ¬ (i = r ∧ j = s) := by
    rintro ⟨e1, e2⟩
    subst e1; subst e2
    rcases hrs with h | h <;> omega
  simp only [Matrix.add_apply, one_apply, single_apply]
  by_cases hrs' : r = s <;> simp [hrs', h1] <;> intro a b <;> exact absurd (a.trans b.symm) h


lemma euclid_col {n m : ℕ} [NeZero m] (k : ℕ) (kk j : Fin n) (hk : kk.val = k) (hj : k ≤ j.val)
    (hne : kk ≠ j) :
    ∀ N : ℕ, ∀ B : Mnm n m, (B kk j).val ≤ N → ∃ B' : Mnm n m, Reach k B B' ∧ B' kk j = 0 ∧
      B' kk kk ∣ B kk kk ∧ B' kk kk ∣ B kk j := by
  intro N
  induction N with
  | zero =>
    intro B hB
    have : B kk j = 0 := by simpa using hB
    exact ⟨B, Relation.ReflTransGen.refl, this, dvd_rfl, by rw [this]; exact dvd_zero _⟩
  | succ N ih =>
    intro B hB
    by_cases hb0 : B kk j = 0
    · exact ⟨B, Relation.ReflTransGen.refl, hb0, dvd_rfl, by rw [hb0]; exact dvd_zero _⟩
    have hjk : j ≠ kk := hne.symm
    set a := B kk kk with ha
    set b := B kk j with hb
    have hbpos : 0 < b.val := by
      rcases Nat.eq_zero_or_pos b.val with h | h
      · exact absurd ((ZMod.val_eq_zero b).1 h) hb0
      · exact h
    set q : ℕ := a.val / b.val with hq
    set B1 := B * elem n m j kk (-(q : ZMod m)) with hB1
    set B2 := B1 * elem n m j kk (-1) with hB2
    set B3 := B2 * elem n m kk j 1 with hB3
    set B4 := B3 * elem n m j kk (-1) with hB4
    have r1 : Reach k B B1 := reach_cadd B hjk (by omega) (by omega) _
    have r2 : Reach k B1 B2 := reach_cadd B1 hjk (by omega) (by omega) _
    have r3 : Reach k B2 B3 := reach_cadd B2 hne (by omega) (by omega) _
    have r4 : Reach k B3 B4 := reach_cadd B3 hjk (by omega) (by omega) _
    have e1k : B1 kk kk = a + b * (-(q : ZMod m)) := by
      rw [hB1, cadd_apply]; simp [ha, hb]
    have e1j : B1 kk j = b := by
      rw [hB1, cadd_apply]; simp [hb, hne.symm]
    have e2k : B2 kk kk = B1 kk kk + B1 kk j * (-1) := by
      rw [hB2, cadd_apply]; simp
    have e2j : B2 kk j = B1 kk j := by
      rw [hB2, cadd_apply]; simp [hne.symm]
    have e3k : B3 kk kk = B2 kk kk := by
      rw [hB3, cadd_apply]; simp [hne]
    have e3j : B3 kk j = B2 kk j + B2 kk kk * 1 := by
      rw [hB3, cadd_apply]; simp
    have e4k : B4 kk kk = B3 kk kk + B3 kk j * (-1) := by
      rw [hB4, cadd_apply]; simp
    have e4j : B4 kk j = B3 kk j := by
      rw [hB4, cadd_apply]; simp [hne.symm]
    have hr : a + b * (-(q : ZMod m)) = ((a.val % b.val : ℕ) : ZMod m) := by
      have h1 : a.val % b.val + b.val * q = a.val := Nat.mod_add_div _ _
      have h2 : ((a.val % b.val : ℕ) : ZMod m) + b * (q : ZMod m) = a := by
        have := congrArg (fun x : ℕ => (x : ZMod m)) h1
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
        exact this
      linear_combination -h2
    have hB4j : B4 kk j = ((a.val % b.val : ℕ) : ZMod m) := by
      simp only [e4j, e3j, e3k, e2j, e2k, e1j, e1k]; rw [← hr]; ring
    have hB4k : B4 kk kk = -b := by
      simp only [e4k, e3j, e3k, e2j, e2k, e1j, e1k]; ring
    have hlt : (B4 kk j).val ≤ N := by
      rw [hB4j, ZMod.val_natCast]
      have h1 : a.val % b.val < b.val := Nat.mod_lt _ hbpos
      have h2 : a.val % b.val % m ≤ a.val % b.val := Nat.mod_le _ _
      omega
    obtain ⟨B', hR, hz, hd1, hd2⟩ := ih B4 hlt
    refine ⟨B', reach_trans r1 (reach_trans r2 (reach_trans r3 (reach_trans r4 hR))), hz, ?_, ?_⟩
    · have hb' : B' kk kk ∣ b := dvd_neg.1 (hB4k ▸ hd1)
      have hr' : B' kk kk ∣ a + b * (-(q : ZMod m)) := by
        rw [hr, ← hB4j]; exact hd2
      have := dvd_add hr' (dvd_mul_of_dvd_left hb' (q : ZMod m))
      exact (by ring : a + b * (-(q : ZMod m)) + b * q = a) ▸ this
    · exact dvd_neg.1 (hB4k ▸ hd1)

lemma kf_transpose {n m k : ℕ} {A : Mnm n m} (h : KF k A) : KF k Aᵀ := by
  intro i j hij
  have := h j i hij.symm
  simp only [transpose_apply, this]
  simp [eq_comm]

lemma euclid_row {n m : ℕ} [NeZero m] (k : ℕ) (kk i : Fin n) (hk : kk.val = k) (hi : k ≤ i.val)
    (hne : kk ≠ i) (B : Mnm n m) :
    ∃ B' : Mnm n m, Reach k B B' ∧ B' i kk = 0 ∧ B' kk kk ∣ B kk kk ∧ B' kk kk ∣ B i kk := by
  obtain ⟨C, hR, hz, hd1, hd2⟩ := euclid_col k kk i hk hi hne _ Bᵀ le_rfl
  refine ⟨Cᵀ, ?_, by simpa using hz, by simpa using hd1, by simpa using hd2⟩
  have := reach_transpose hR
  simpa using this

lemma clear_row {n m : ℕ} [NeZero m] (k : ℕ) (kk : Fin n) (hk : kk.val = k) (B : Mnm n m)
    (hB : KF k B) (hdiv : ∀ j : Fin n, k ≤ j.val → j ≠ kk → B kk kk ∣ B kk j) :
    ∃ B' : Mnm n m, Reach k B B' ∧ (∀ j, j ≠ kk → B' kk j = 0) ∧ (∀ i, B' i kk = B i kk) := by
  have hc : ∀ j : Fin n, ∃ c : ZMod m, k ≤ j.val → j ≠ kk → B kk j = B kk kk * c := by
    intro j
    by_cases h : k ≤ j.val ∧ j ≠ kk
    · obtain ⟨c, hc⟩ := hdiv j h.1 h.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hc
  let N : Mnm n m := Matrix.of fun i j => if i = kk ∧ k ≤ j.val ∧ j ≠ kk then -(c j) else 0
  have hNN : N * N = 0 := by
    ext i j
    simp only [N, mul_apply, of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : l = kk <;> simp [h]
  have hu : IsUnit (1 + N) := unit_one_add N hNN
  have hkf : KF k (1 + N) := by
    intro i j hij
    simp only [Matrix.add_apply, one_apply, N, of_apply]
    have : ¬ (i = kk ∧ k ≤ j.val ∧ j ≠ kk) := by
      rintro ⟨h1, h2, _⟩
      subst h1
      rcases hij with h | h <;> omega
    simp [this]
  have hentry : ∀ r s, (B * (1 + N)) r s = B r s + B r kk * N kk s := by
    intro r s
    rw [mul_add, mul_one, Matrix.add_apply, mul_apply]
    congr 1
    rw [Finset.sum_eq_single kk]
    · intro l _ hl
      simp [N, hl]
    · simp
  refine ⟨B * (1 + N), Relation.ReflTransGen.single ⟨1 + N, hu, hkf, Or.inr rfl⟩, ?_, ?_⟩
  · intro s hs
    rw [hentry]
    by_cases hks : k ≤ s.val
    · have := hc s hks hs
      simp only [N, of_apply]
      simp [hks, hs, this]
    · have h0 : B kk s = 0 := by
        rw [hB kk s (Or.inr (by omega))]; simp [Ne.symm hs]
      simp [N, hks, h0]
  · intro r
    rw [hentry]
    simp [N]

lemma clear_col {n m : ℕ} [NeZero m] (k : ℕ) (kk : Fin n) (hk : kk.val = k) (B : Mnm n m)
    (hB : KF k B) (hdiv : ∀ i : Fin n, k ≤ i.val → i ≠ kk → B kk kk ∣ B i kk) :
    ∃ B' : Mnm n m, Reach k B B' ∧ (∀ i, i ≠ kk → B' i kk = 0) ∧ (∀ j, B' kk j = B kk j) := by
  obtain ⟨C, hR, hz, hd⟩ := clear_row k kk hk Bᵀ (kf_transpose hB)
    (fun j hj hne => by simpa using hdiv j hj hne)
  refine ⟨Cᵀ, ?_, by simpa using hz, by simpa using hd⟩
  have := reach_transpose hR
  simpa using this

lemma pivot {n m : ℕ} [NeZero m] (k : ℕ) (kk : Fin n) (hk : kk.val = k) (A : Mnm n m)
    (hA : KF k A) :
    ∃ B : Mnm n m, Reach k A B ∧ (∀ j, j ≠ kk → B kk j = 0) ∧ (∀ i, i ≠ kk → B i kk = 0) := by
  classical
  let D : ZMod m → Finset (ZMod m) := fun x => Finset.univ.filter (fun z => x ∣ z)
  obtain ⟨B, hB, hmax⟩ := Set.exists_max_image {B : Mnm n m | Reach k A B}
    (fun B => (D (B kk kk)).card) (Set.toFinite _) ⟨A, Relation.ReflTransGen.refl⟩
  have hB : Reach k A B := hB
  have key : ∀ B' : Mnm n m, Reach k B B' → ∀ z : ZMod m, B' kk kk ∣ B kk kk → B' kk kk ∣ z →
      B kk kk ∣ z := by
    intro B' hR z h1 h2
    have hle := hmax B' (reach_trans hB hR)
    have hsub : D (B kk kk) ⊆ D (B' kk kk) := by
      intro y hy
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact dvd_trans h1 hy
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    have : z ∈ D (B' kk kk) := by simp [D, h2]
    rw [← heq] at this
    simpa [D] using this
  have hBkf : KF k B := reach_kf hB hA
  have hrow : ∀ j : Fin n, k ≤ j.val → j ≠ kk → B kk kk ∣ B kk j := by
    intro j hj hne
    obtain ⟨B', hR, _, hd1, hd2⟩ := euclid_col k kk j hk hj (Ne.symm hne) _ B le_rfl
    exact key B' hR _ hd1 hd2
  have hcol : ∀ i : Fin n, k ≤ i.val → i ≠ kk → B kk kk ∣ B i kk := by
    intro i hi hne
    obtain ⟨B', hR, _, hd1, hd2⟩ := euclid_row k kk i hk hi (Ne.symm hne) B
    exact key B' hR _ hd1 hd2
  obtain ⟨B1, hR1, hz1, hc1⟩ := clear_row k kk hk B hBkf hrow
  have hB1kf : KF k B1 := reach_kf hR1 hBkf
  obtain ⟨B2, hR2, hz2, hc2⟩ := clear_col k kk hk B1 hB1kf (by
    intro i hi hne
    rw [hc1 i, hc1 kk]
    exact hcol i hi hne)
  refine ⟨B2, reach_trans hB (reach_trans hR1 hR2), ?_, hz2⟩
  intro j hj
  rw [hc2, hz1 j hj]

def dgl {n m : ℕ} (i0 : Fin n) (d : ZMod m) : Mnm n m :=
  diagonal (Function.update (fun _ => (1 : ZMod m)) i0 d)

lemma dgl_mul {n m : ℕ} (i0 : Fin n) (d e : ZMod m) : dgl i0 (d * e) = dgl i0 d * dgl i0 e := by
  unfold dgl
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = i0 <;> simp [Function.update, h]

lemma dgl_one {n m : ℕ} (i0 : Fin n) : dgl i0 (1 : ZMod m) = 1 := by
  unfold dgl
  simp

lemma dgl_unit {n m : ℕ} (i0 : Fin n) (u : (ZMod m)ˣ) : IsUnit (dgl i0 (u : ZMod m)) := by
  rw [isUnit_iff_isUnit_det]
  unfold dgl
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i0)]
  simp

lemma dgl_perm {n m : ℕ} (i0 i : Fin n) (d : ZMod m) :
    dgl i d = (Equiv.swap i0 i).permMatrix (ZMod m) * dgl i0 d *
      (Equiv.swap i0 i).permMatrix (ZMod m) := by
  ext a b
  simp only [dgl, Equiv.Perm.permMatrix, mul_apply, diagonal_apply]
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Finset.sum_ite_eq, mul_ite, ite_mul]
  rw [Finset.sum_eq_single (Equiv.swap i0 i a)]
  · simp only [Equiv.swap_apply_self, ite_true]
    by_cases hab : a = b
    · subst hab
      simp only [Function.update_apply, Equiv.swap_apply_def, if_true]
      split_ifs <;> simp_all
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have := congrArg (Equiv.swap i0 i) h
      simpa using this
  · intro x _ hx
    have : ¬ (Equiv.swap i0 i a = x) := fun h => hx h.symm
    simp [this]
  · simp

lemma perm_unit {n m : ℕ} (i0 i : Fin n) : IsUnit ((Equiv.swap i0 i).permMatrix (ZMod m)) := by
  rw [isUnit_iff_isUnit_det, det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i0 i)) with h | h <;> simp [h]


lemma diag_mem {n m : ℕ} [NeZero m] (S : Submonoid (Mnm n m)) (hU : ∀ U : Mnm n m, IsUnit U → U ∈ S)
    (i0 : Fin n) (hp : ∀ p : ℕ, p.Prime → p ∣ m → dgl i0 (p : ZMod m) ∈ S) (d : ZMod m) :
    dgl i0 d ∈ S := by
  have hnat : ∀ a : ℕ, 1 ≤ a → dgl i0 (a : ZMod m) ∈ S := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      by_cases h1 : a = 1
      · subst h1
        simpa [dgl_one] using S.one_mem
      obtain ⟨p, hp', hpa⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨b, rfl⟩ := hpa
      have hb : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · subst h; simp at ha
        · exact h
      have hblt : b < p * b := by
        have := hp'.two_le
        nlinarith
      have hbmem := ih b hblt hb
      rw [Nat.cast_mul, dgl_mul]
      refine S.mul_mem ?_ hbmem
      by_cases hpm : p ∣ m
      · exact hp p hp' hpm
      · have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp').2 hpm
        have := hU _ (dgl_unit i0 (ZMod.unitOfCoprime p hcop))
        simpa using this
  by_cases hd : d = 0
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
    have := hnat m hm
    rw [ZMod.natCast_self] at this
    rw [hd]; exact this
  · have hv : 1 ≤ d.val := Nat.one_le_iff_ne_zero.2 (fun h => hd ((ZMod.val_eq_zero d).1 h))
    have := hnat d.val hv
    rwa [ZMod.natCast_zmod_val] at this

lemma dgl_all {n m : ℕ} [NeZero m] (S : Submonoid (Mnm n m)) (hU : ∀ U : Mnm n m, IsUnit U → U ∈ S)
    (i0 : Fin n)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → dgl i0 (p : ZMod m) ∈ S) (i : Fin n) (d : ZMod m) :
    dgl i d ∈ S := by
  rw [dgl_perm i0 i d]
  exact S.mul_mem (S.mul_mem (hU _ (perm_unit i0 i)) (diag_mem S hU i0 hp d)) (hU _ (perm_unit i0 i))

lemma dgl_split {n m : ℕ} (kk : Fin n) (B : Mnm n m) (h1 : ∀ j, j ≠ kk → B kk j = 0)
    (h2 : ∀ i, i ≠ kk → B i kk = 0) :
    B = dgl kk (B kk kk) * (Matrix.of fun i j => if i = kk ∧ j = kk then 1 else B i j) := by
  ext i j
  unfold dgl
  rw [diagonal_mul]
  by_cases hi : i = kk
  · subst hi
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, h1 j hj]
  · simp [Function.update_apply, hi]

lemma all_mem {n m : ℕ} [NeZero m] (S : Submonoid (Mnm n m))
    (hU : ∀ U : Mnm n m, IsUnit U → U ∈ S) (hD : ∀ (i : Fin n) (d : ZMod m), dgl i d ∈ S) :
    ∀ A : Mnm n m, A ∈ S := by
  have key : ∀ d k : ℕ, k + d = n → ∀ A : Mnm n m, KF k A → A ∈ S := by
    intro d
    induction d with
    | zero =>
      intro k hk A hA
      have : A = 1 := by
        ext i j
        rw [hA i j (Or.inl (by omega)), Matrix.one_apply]
      rw [this]; exact S.one_mem
    | succ d ih =>
      intro k hk A hA
      have hkn : k < n := by omega
      obtain ⟨B, hR, h1, h2⟩ := pivot k ⟨k, hkn⟩ rfl A hA
      apply reach_mem S hU hR
      rw [dgl_split ⟨k, hkn⟩ B h1 h2]
      refine S.mul_mem (hD _ _) (ih (k + 1) (by omega) _ ?_)
      have hBkf := reach_kf hR hA
      intro i j hij
      simp only [of_apply]
      by_cases hc : i = ⟨k, hkn⟩ ∧ j = ⟨k, hkn⟩
      · obtain ⟨rfl, rfl⟩ := hc; simp
      · rw [if_neg hc]
        rcases lt_or_ge i.val k with hi | hi
        · exact hBkf i j (Or.inl hi)
        rcases lt_or_ge j.val k with hj | hj
        · exact hBkf i j (Or.inr hj)
        have hik : i.val = k ∨ j.val = k := by omega
        rcases hik with hik | hjk
        · have hi' : i = ⟨k, hkn⟩ := Fin.ext hik
          have hj' : j ≠ ⟨k, hkn⟩ := fun h => hc ⟨hi', h⟩
          rw [hi', h1 j hj']
          have : ⟨k, hkn⟩ ≠ j := fun h => hj' h.symm
          simp [this]
        · have hj' : j = ⟨k, hkn⟩ := Fin.ext hjk
          have hi' : i ≠ ⟨k, hkn⟩ := fun h => hc ⟨h, hj'⟩
          rw [hj', h2 i hi']
          simp [hi']
  intro A
  exact key n 0 (by omega) A (fun i j h => by exfalso; rcases h with h | h <;> omega)

lemma upper {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ T : Finset (Mnm n m), T.card ≤ omega m ∧
      Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤ := by
  haveI : NeZero m := ⟨by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨m.primeFactors.image (fun p : ℕ => (dgl i0 (p : ZMod m) : Mnm n m)), ?_, ?_⟩
  · exact Finset.card_image_le
  · rw [eq_top_iff]
    intro A _
    refine all_mem (Submonoid.closure _) ?_ ?_ A
    · intro U hU
      exact Submonoid.subset_closure (Or.inl hU)
    · apply dgl_all _ _ i0
      · intro p hp hpm
        apply Submonoid.subset_closure
        right
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Nat.mem_primeFactors]
        exact ⟨p, ⟨hp, hpm, by omega⟩, rfl⟩
      · intro U hU
        exact Submonoid.subset_closure (Or.inl hU)


def dq {n m : ℕ} (q : ℕ) (hq : q ∣ m) (A : Mnm n m) : ZMod q := ZMod.castHom hq (ZMod q) (det A)

lemma dq_mul {n m : ℕ} (q : ℕ) (hq : q ∣ m) (A B : Mnm n m) :
    dq q hq (A * B) = dq q hq A * dq q hq B := by
  unfold dq; rw [det_mul, map_mul]

lemma dq_one {n m : ℕ} (q : ℕ) (hq : q ∣ m) : dq q hq (1 : Mnm n m) = 1 := by
  unfold dq; rw [det_one, map_one]

lemma dq_unit {n m : ℕ} (q : ℕ) (hq : q ∣ m) [Fact q.Prime] (A : Mnm n m) (hA : IsUnit A) :
    dq q hq A ≠ 0 := by
  have := ((isUnit_iff_isUnit_det A).1 hA).map (ZMod.castHom hq (ZMod q))
  exact this.ne_zero

lemma dq_dgl {n m : ℕ} (q : ℕ) (hq : q ∣ m) (i0 : Fin n) (p : ℕ) :
    dq q hq (dgl i0 (p : ZMod m)) = (p : ZMod q) := by
  unfold dq dgl
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i0)]
  simp

lemma lower {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (T : Finset (Mnm n m))
    (h : Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤) :
    omega m ≤ T.card := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  have hPd : ∀ q ∈ m.primeFactors, q.Prime ∧ q ∣ m := fun q hq => by
    rw [Nat.mem_primeFactors] at hq; exact ⟨hq.1, hq.2.1⟩
  have claim : ∀ p ∈ m.primeFactors, ∃ t ∈ T, (∀ hp : p ∣ m, dq p hp t = 0) ∧
      ∀ q (hqm : q ∈ m.primeFactors), q ≠ p → dq q (hPd q hqm).2 t ≠ 0 := by
    intro p hpP
    by_contra hcon
    push_neg at hcon
    haveI : Fact p.Prime := ⟨(hPd p hpP).1⟩
    have hx : (dgl i0 (p : ZMod m) : Mnm n m) ∈ Submonoid.closure
        ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) := by
      rw [h]; trivial
    have key : ∀ A : Mnm n m, A ∈ Submonoid.closure
        ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) →
        (∀ q (hqm : q ∈ m.primeFactors), q ≠ p → dq q (hPd q hqm).2 A ≠ 0) →
        dq p (hPd p hpP).2 A ≠ 0 := by
      intro A hA
      induction hA using Submonoid.closure_induction with
      | mem x hx =>
        intro hG
        rcases hx with hx | hx
        · exact dq_unit _ _ x hx
        · intro h0
          obtain ⟨q, hqm, hqp, hq0⟩ := hcon x hx (fun hp => h0)
          exact hG q hqm hqp hq0
      | one =>
        intro _
        rw [dq_one]; exact one_ne_zero
      | mul x y _ _ ihx ihy =>
        intro hG
        have hx' : ∀ q (hqm : q ∈ m.primeFactors), q ≠ p → dq q (hPd q hqm).2 x ≠ 0 := by
          intro q hqm hqp h0
          apply hG q hqm hqp
          rw [dq_mul, h0, zero_mul]
        have hy' : ∀ q (hqm : q ∈ m.primeFactors), q ≠ p → dq q (hPd q hqm).2 y ≠ 0 := by
          intro q hqm hqp h0
          apply hG q hqm hqp
          rw [dq_mul, h0, mul_zero]
        rw [dq_mul]
        exact mul_ne_zero (ihx hx') (ihy hy')
    apply key _ hx
    · intro q hqm hqp
      rw [dq_dgl]
      haveI : Fact q.Prime := ⟨(hPd q hqm).1⟩
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq (hPd q hqm).1 (hPd p hpP).1).1 hd)
    · rw [dq_dgl]
      exact ZMod.natCast_self p
  choose! f hfT hf0 hf1 using claim
  unfold omega
  apply Finset.card_le_card_of_injOn f hfT
  intro p hp p' hp' hpp
  by_contra hne
  have h0 := hf0 p hp (hPd p hp).2
  have h1 := hf1 p' hp' p hp hne
  exact h1 (by rw [← hpp]; exact h0)

theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    relRank (Mnm n m) (IsUnit.submonoid (Mnm n m)) = omega m := by
  apply le_antisymm
  · obtain ⟨T, hc, hT⟩ := upper (n := n) (m := m) hn hm
    exact le_trans (Nat.sInf_le ⟨T, rfl, hT⟩) hc
  · obtain ⟨T, hc, hT⟩ := upper (n := n) (m := m) hn hm
    have hne : {k : ℕ | ∃ T : Finset (Mnm n m), T.card = k ∧
        Submonoid.closure (((IsUnit.submonoid (Mnm n m) : Submonoid (Mnm n m)) : Set (Mnm n m)) ∪
          (T : Set (Mnm n m))) = ⊤}.Nonempty := ⟨T.card, T, rfl, hT⟩
    obtain ⟨T', hc', hT'⟩ := Nat.sInf_mem hne
    unfold relRank
    rw [← hc']
    exact lower hn hm T' hT'


lemma pm_unit_rep {n m : ℕ} (R : Mnm n m) (h : IsUnit ((scalarCon n m).mk' R)) : IsUnit R := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨B, rfl⟩ := (scalarCon n m).mk'_surjective b
  have h1 : (scalarCon n m).mk' (R * B) = (scalarCon n m).mk' 1 := by
    rw [map_mul, hb, map_one]
  obtain ⟨u, hu⟩ := (Con.eq _).1 h1
  have h2 : R * ((↑u⁻¹ : ZMod m) • B) = 1 := by
    rw [Matrix.mul_smul, hu, smul_smul, Units.inv_mul, one_smul]
  have h3 := congrArg Matrix.det h2
  rw [det_mul] at h3
  exact (isUnit_iff_isUnit_det R).2 (IsUnit.of_mul_eq_one _ (by simpa using h3))

theorem main2 (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (S : Finset (PMnm n m))
    (hS : Submonoid.closure (S : Set (PMnm n m)) = ⊤) :
    omega m ≤ ((S : Set (PMnm n m)) \ {x | IsUnit x}).ncard := by
  classical
  choose rep hrep using (scalarCon n m).mk'_surjective
  set S' : Finset (PMnm n m) := S.filter (fun x => ¬ IsUnit x) with hS'
  set T : Finset (Mnm n m) := S'.image rep with hT
  have hcard : T.card ≤ ((S : Set (PMnm n m)) \ {x | IsUnit x}).ncard := by
    have : ((S : Set (PMnm n m)) \ {x | IsUnit x}) = (S' : Set (PMnm n m)) := by
      ext x; simp [hS']
    rw [this, Set.ncard_coe_finset]
    exact Finset.card_image_le
  refine le_trans (lower hn hm T ?_) hcard
  rw [eq_top_iff]
  intro A _
  set C := Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m)))
  have hU : ∀ U : Mnm n m, IsUnit U → U ∈ C := fun U hU =>
    Submonoid.subset_closure (Or.inl hU)
  have hmem : (scalarCon n m).mk' A ∈ Submonoid.closure (S : Set (PMnm n m)) := by
    rw [hS]; trivial
  have key : ∀ x ∈ Submonoid.closure (S : Set (PMnm n m)), ∃ B ∈ C, (scalarCon n m).mk' B = x := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      by_cases hu : IsUnit x
      · refine ⟨rep x, hU _ ?_, hrep x⟩
        apply pm_unit_rep
        rw [hrep]; exact hu
      · refine ⟨rep x, Submonoid.subset_closure (Or.inr ?_), hrep x⟩
        simp only [hT, Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨x, by simp [hS', Finset.mem_coe.1 hx, hu], rfl⟩
    | one => exact ⟨1, C.one_mem, map_one _⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨B1, hB1, e1⟩ := ihx
      obtain ⟨B2, hB2, e2⟩ := ihy
      exact ⟨B1 * B2, C.mul_mem hB1 hB2, by rw [map_mul, e1, e2]⟩
  obtain ⟨B, hB, e⟩ := key _ hmem
  obtain ⟨u, hu⟩ := (Con.eq _).1 e.symm
  have : A = ((u : ZMod m) • (1 : Mnm n m)) * B := by
    rw [Matrix.smul_mul, one_mul]; exact hu
  rw [this]
  refine C.mul_mem (hU _ ?_) hB
  have : (u : ZMod m) • (1 : Mnm n m) = Matrix.diagonal (fun _ => (u : ZMod m)) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this, isUnit_diagonal]
  exact Pi.isUnit_iff.2 (fun _ => u.isUnit)

end D2


theorem lemLow (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (S : Finset (Aird2026.PMnm n m))
    (hS : Submonoid.closure (S : Set (Aird2026.PMnm n m)) = ⊤) :
    Aird2026.omega m ≤ ((S : Set (Aird2026.PMnm n m)) \ {x | IsUnit x}).ncard :=
  D2.main2 n m hn hm S hS


namespace D3
open Matrix Aird2026

def KF {n m : ℕ} (k : ℕ) (A : Mnm n m) : Prop :=
  ∀ i j : Fin n, (i.val < k ∨ j.val < k) → A i j = if i = j then 1 else 0

def StepK {n m : ℕ} (k : ℕ) (A B : Mnm n m) : Prop :=
  ∃ E : Mnm n m, IsUnit E ∧ KF k E ∧ (B = E * A ∨ B = A * E)

abbrev Reach {n m : ℕ} (k : ℕ) := Relation.ReflTransGen (StepK (n := n) (m := m) k)

lemma kf_mul_right {n m k : ℕ} {A E : Mnm n m} (hA : KF k A) (hE : KF k E) : KF k (A * E) := by
  intro i j h
  rcases h with h | h
  · simp only [mul_apply, hA i _ (Or.inl h)]
    simp [hE i j (Or.inl h)]
  · simp only [mul_apply, hE _ j (Or.inr h)]
    simp [hA i j (Or.inr h)]

lemma kf_mul_left {n m k : ℕ} {A E : Mnm n m} (hA : KF k A) (hE : KF k E) : KF k (E * A) := by
  intro i j h
  rcases h with h | h
  · simp only [mul_apply, hE i _ (Or.inl h)]
    simp [hA i j (Or.inl h)]
  · simp only [mul_apply, hA _ j (Or.inr h)]
    simp [hE i j (Or.inr h)]

lemma reach_kf {n m k : ℕ} {A B : Mnm n m} (h : Reach k A B) (hA : KF k A) : KF k B := by
  induction h with
  | refl => exact hA
  | tail _ hs ih =>
    obtain ⟨E, _, hE, h | h⟩ := hs
    · rw [h]; exact kf_mul_left ih hE
    · rw [h]; exact kf_mul_right ih hE

lemma reach_mem {n m k : ℕ} (S : Submonoid (Mnm n m)) (hS : ∀ U : Mnm n m, IsUnit U → U ∈ S)
    {A B : Mnm n m} (h : Reach k A B) (hB : B ∈ S) : A ∈ S := by
  induction h with
  | refl => exact hB
  | @tail b c _ hs ih =>
    apply ih
    obtain ⟨E, hEu, _, h | h⟩ := hs
    · obtain ⟨u, rfl⟩ := hEu
      have : b = ((u⁻¹ : (Mnm n m)ˣ) : Mnm n m) * c := by
        rw [h, ← mul_assoc]; simp
      rw [this]; exact S.mul_mem (hS _ (Units.isUnit _)) hB
    · obtain ⟨u, rfl⟩ := hEu
      have : b = c * ((u⁻¹ : (Mnm n m)ˣ) : Mnm n m) := by
        rw [h, mul_assoc]; simp
      rw [this]; exact S.mul_mem hB (hS _ (Units.isUnit _))

lemma reach_trans {n m k : ℕ} {A B C : Mnm n m} (h1 : Reach k A B) (h2 : Reach k B C) :
    Reach k A C := Relation.ReflTransGen.trans h1 h2

lemma reach_transpose {n m k : ℕ} {A B : Mnm n m} (h : Reach k A B) : Reach k Aᵀ Bᵀ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine Relation.ReflTransGen.tail ih ?_
    obtain ⟨E, hEu, hE, h | h⟩ := hs
    · refine ⟨Eᵀ, ?_, ?_, Or.inr ?_⟩
      · rw [isUnit_iff_isUnit_det] at *; rwa [det_transpose]
      · intro i j hij
        have := hE j i (hij.symm)
        simp only [transpose_apply, this]
        simp [eq_comm]
      · rw [h, transpose_mul]
    · refine ⟨Eᵀ, ?_, ?_, Or.inl ?_⟩
      · rw [isUnit_iff_isUnit_det] at *; rwa [det_transpose]
      · intro i j hij
        have := hE j i (hij.symm)
        simp only [transpose_apply, this]
        simp [eq_comm]
      · rw [h, transpose_mul]

lemma unit_one_add {n m : ℕ} (N : Mnm n m) (h : N * N = 0) : IsUnit (1 + N) :=
  IsNilpotent.isUnit_one_add ⟨2, by simpa [pow_two] using h⟩

lemma elem_isUnit {n m : ℕ} {i j : Fin n} (h : i ≠ j) (c : ZMod m) : IsUnit (elem n m i j c) := by
  unfold elem
  apply unit_one_add
  simp [single_mul_single_of_ne, Ne.symm h]

lemma cadd_apply {n m : ℕ} (B : Mnm n m) (i j : Fin n) (c : ZMod m) (r s : Fin n) :
    (B * elem n m i j c) r s = B r s + if s = j then B r i * c else 0 := by
  unfold elem
  simp [mul_add, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_add_distrib]
  simp [one_apply, ite_and]
  by_cases hs : s = j <;> simp [hs, eq_comm] <;> intro e <;> exact absurd e.symm hs

lemma reach_cadd {n m k : ℕ} (B : Mnm n m) {i j : Fin n} (h : i ≠ j) (hi : k ≤ i.val)
    (hj : k ≤ j.val) (c : ZMod m) : Reach k B (B * elem n m i j c) := by
  refine Relation.ReflTransGen.single ⟨elem n m i j c, elem_isUnit h c, ?_, Or.inr rfl⟩
  intro r s hrs
  unfold elem
  have h1 : ¬ (i = r ∧ j = s) := by
    rintro ⟨e1, e2⟩
    subst e1; subst e2
    rcases hrs with h | h <;> omega
  simp only [Matrix.add_apply, one_apply, single_apply]
  by_cases hrs' : r = s <;> simp [hrs', h1] <;> intro a b <;> exact absurd (a.trans b.symm) h


lemma euclid_col {n m : ℕ} [NeZero m] (k : ℕ) (kk j : Fin n) (hk : kk.val = k) (hj : k ≤ j.val)
    (hne : kk ≠ j) :
    ∀ N : ℕ, ∀ B : Mnm n m, (B kk j).val ≤ N → ∃ B' : Mnm n m, Reach k B B' ∧ B' kk j = 0 ∧
      B' kk kk ∣ B kk kk ∧ B' kk kk ∣ B kk j := by
  intro N
  induction N with
  | zero =>
    intro B hB
    have : B kk j = 0 := by simpa using hB
    exact ⟨B, Relation.ReflTransGen.refl, this, dvd_rfl, by rw [this]; exact dvd_zero _⟩
  | succ N ih =>
    intro B hB
    by_cases hb0 : B kk j = 0
    · exact ⟨B, Relation.ReflTransGen.refl, hb0, dvd_rfl, by rw [hb0]; exact dvd_zero _⟩
    have hjk : j ≠ kk := hne.symm
    set a := B kk kk with ha
    set b := B kk j with hb
    have hbpos : 0 < b.val := by
      rcases Nat.eq_zero_or_pos b.val with h | h
      · exact absurd ((ZMod.val_eq_zero b).1 h) hb0
      · exact h
    set q : ℕ := a.val / b.val with hq
    set B1 := B * elem n m j kk (-(q : ZMod m)) with hB1
    set B2 := B1 * elem n m j kk (-1) with hB2
    set B3 := B2 * elem n m kk j 1 with hB3
    set B4 := B3 * elem n m j kk (-1) with hB4
    have r1 : Reach k B B1 := reach_cadd B hjk (by omega) (by omega) _
    have r2 : Reach k B1 B2 := reach_cadd B1 hjk (by omega) (by omega) _
    have r3 : Reach k B2 B3 := reach_cadd B2 hne (by omega) (by omega) _
    have r4 : Reach k B3 B4 := reach_cadd B3 hjk (by omega) (by omega) _
    have e1k : B1 kk kk = a + b * (-(q : ZMod m)) := by
      rw [hB1, cadd_apply]; simp [ha, hb]
    have e1j : B1 kk j = b := by
      rw [hB1, cadd_apply]; simp [hb, hne.symm]
    have e2k : B2 kk kk = B1 kk kk + B1 kk j * (-1) := by
      rw [hB2, cadd_apply]; simp
    have e2j : B2 kk j = B1 kk j := by
      rw [hB2, cadd_apply]; simp [hne.symm]
    have e3k : B3 kk kk = B2 kk kk := by
      rw [hB3, cadd_apply]; simp [hne]
    have e3j : B3 kk j = B2 kk j + B2 kk kk * 1 := by
      rw [hB3, cadd_apply]; simp
    have e4k : B4 kk kk = B3 kk kk + B3 kk j * (-1) := by
      rw [hB4, cadd_apply]; simp
    have e4j : B4 kk j = B3 kk j := by
      rw [hB4, cadd_apply]; simp [hne.symm]
    have hr : a + b * (-(q : ZMod m)) = ((a.val % b.val : ℕ) : ZMod m) := by
      have h1 : a.val % b.val + b.val * q = a.val := Nat.mod_add_div _ _
      have h2 : ((a.val % b.val : ℕ) : ZMod m) + b * (q : ZMod m) = a := by
        have := congrArg (fun x : ℕ => (x : ZMod m)) h1
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
        exact this
      linear_combination -h2
    have hB4j : B4 kk j = ((a.val % b.val : ℕ) : ZMod m) := by
      simp only [e4j, e3j, e3k, e2j, e2k, e1j, e1k]; rw [← hr]; ring
    have hB4k : B4 kk kk = -b := by
      simp only [e4k, e3j, e3k, e2j, e2k, e1j, e1k]; ring
    have hlt : (B4 kk j).val ≤ N := by
      rw [hB4j, ZMod.val_natCast]
      have h1 : a.val % b.val < b.val := Nat.mod_lt _ hbpos
      have h2 : a.val % b.val % m ≤ a.val % b.val := Nat.mod_le _ _
      omega
    obtain ⟨B', hR, hz, hd1, hd2⟩ := ih B4 hlt
    refine ⟨B', reach_trans r1 (reach_trans r2 (reach_trans r3 (reach_trans r4 hR))), hz, ?_, ?_⟩
    · have hb' : B' kk kk ∣ b := dvd_neg.1 (hB4k ▸ hd1)
      have hr' : B' kk kk ∣ a + b * (-(q : ZMod m)) := by
        rw [hr, ← hB4j]; exact hd2
      have := dvd_add hr' (dvd_mul_of_dvd_left hb' (q : ZMod m))
      exact (by ring : a + b * (-(q : ZMod m)) + b * q = a) ▸ this
    · exact dvd_neg.1 (hB4k ▸ hd1)

lemma kf_transpose {n m k : ℕ} {A : Mnm n m} (h : KF k A) : KF k Aᵀ := by
  intro i j hij
  have := h j i hij.symm
  simp only [transpose_apply, this]
  simp [eq_comm]

lemma euclid_row {n m : ℕ} [NeZero m] (k : ℕ) (kk i : Fin n) (hk : kk.val = k) (hi : k ≤ i.val)
    (hne : kk ≠ i) (B : Mnm n m) :
    ∃ B' : Mnm n m, Reach k B B' ∧ B' i kk = 0 ∧ B' kk kk ∣ B kk kk ∧ B' kk kk ∣ B i kk := by
  obtain ⟨C, hR, hz, hd1, hd2⟩ := euclid_col k kk i hk hi hne _ Bᵀ le_rfl
  refine ⟨Cᵀ, ?_, by simpa using hz, by simpa using hd1, by simpa using hd2⟩
  have := reach_transpose hR
  simpa using this

lemma clear_row {n m : ℕ} [NeZero m] (k : ℕ) (kk : Fin n) (hk : kk.val = k) (B : Mnm n m)
    (hB : KF k B) (hdiv : ∀ j : Fin n, k ≤ j.val → j ≠ kk → B kk kk ∣ B kk j) :
    ∃ B' : Mnm n m, Reach k B B' ∧ (∀ j, j ≠ kk → B' kk j = 0) ∧ (∀ i, B' i kk = B i kk) := by
  have hc : ∀ j : Fin n, ∃ c : ZMod m, k ≤ j.val → j ≠ kk → B kk j = B kk kk * c := by
    intro j
    by_cases h : k ≤ j.val ∧ j ≠ kk
    · obtain ⟨c, hc⟩ := hdiv j h.1 h.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hc
  let N : Mnm n m := Matrix.of fun i j => if i = kk ∧ k ≤ j.val ∧ j ≠ kk then -(c j) else 0
  have hNN : N * N = 0 := by
    ext i j
    simp only [N, mul_apply, of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : l = kk <;> simp [h]
  have hu : IsUnit (1 + N) := unit_one_add N hNN
  have hkf : KF k (1 + N) := by
    intro i j hij
    simp only [Matrix.add_apply, one_apply, N, of_apply]
    have : ¬ (i = kk ∧ k ≤ j.val ∧ j ≠ kk) := by
      rintro ⟨h1, h2, _⟩
      subst h1
      rcases hij with h | h <;> omega
    simp [this]
  have hentry : ∀ r s, (B * (1 + N)) r s = B r s + B r kk * N kk s := by
    intro r s
    rw [mul_add, mul_one, Matrix.add_apply, mul_apply]
    congr 1
    rw [Finset.sum_eq_single kk]
    · intro l _ hl
      simp [N, hl]
    · simp
  refine ⟨B * (1 + N), Relation.ReflTransGen.single ⟨1 + N, hu, hkf, Or.inr rfl⟩, ?_, ?_⟩
  · intro s hs
    rw [hentry]
    by_cases hks : k ≤ s.val
    · have := hc s hks hs
      simp only [N, of_apply]
      simp [hks, hs, this]
    · have h0 : B kk s = 0 := by
        rw [hB kk s (Or.inr (by omega))]; simp [Ne.symm hs]
      simp [N, hks, h0]
  · intro r
    rw [hentry]
    simp [N]

lemma clear_col {n m : ℕ} [NeZero m] (k : ℕ) (kk : Fin n) (hk : kk.val = k) (B : Mnm n m)
    (hB : KF k B) (hdiv : ∀ i : Fin n, k ≤ i.val → i ≠ kk → B kk kk ∣ B i kk) :
    ∃ B' : Mnm n m, Reach k B B' ∧ (∀ i, i ≠ kk → B' i kk = 0) ∧ (∀ j, B' kk j = B kk j) := by
  obtain ⟨C, hR, hz, hd⟩ := clear_row k kk hk Bᵀ (kf_transpose hB)
    (fun j hj hne => by simpa using hdiv j hj hne)
  refine ⟨Cᵀ, ?_, by simpa using hz, by simpa using hd⟩
  have := reach_transpose hR
  simpa using this

lemma pivot {n m : ℕ} [NeZero m] (k : ℕ) (kk : Fin n) (hk : kk.val = k) (A : Mnm n m)
    (hA : KF k A) :
    ∃ B : Mnm n m, Reach k A B ∧ (∀ j, j ≠ kk → B kk j = 0) ∧ (∀ i, i ≠ kk → B i kk = 0) := by
  classical
  let D : ZMod m → Finset (ZMod m) := fun x => Finset.univ.filter (fun z => x ∣ z)
  obtain ⟨B, hB, hmax⟩ := Set.exists_max_image {B : Mnm n m | Reach k A B}
    (fun B => (D (B kk kk)).card) (Set.toFinite _) ⟨A, Relation.ReflTransGen.refl⟩
  have hB : Reach k A B := hB
  have key : ∀ B' : Mnm n m, Reach k B B' → ∀ z : ZMod m, B' kk kk ∣ B kk kk → B' kk kk ∣ z →
      B kk kk ∣ z := by
    intro B' hR z h1 h2
    have hle := hmax B' (reach_trans hB hR)
    have hsub : D (B kk kk) ⊆ D (B' kk kk) := by
      intro y hy
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact dvd_trans h1 hy
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    have : z ∈ D (B' kk kk) := by simp [D, h2]
    rw [← heq] at this
    simpa [D] using this
  have hBkf : KF k B := reach_kf hB hA
  have hrow : ∀ j : Fin n, k ≤ j.val → j ≠ kk → B kk kk ∣ B kk j := by
    intro j hj hne
    obtain ⟨B', hR, _, hd1, hd2⟩ := euclid_col k kk j hk hj (Ne.symm hne) _ B le_rfl
    exact key B' hR _ hd1 hd2
  have hcol : ∀ i : Fin n, k ≤ i.val → i ≠ kk → B kk kk ∣ B i kk := by
    intro i hi hne
    obtain ⟨B', hR, _, hd1, hd2⟩ := euclid_row k kk i hk hi (Ne.symm hne) B
    exact key B' hR _ hd1 hd2
  obtain ⟨B1, hR1, hz1, hc1⟩ := clear_row k kk hk B hBkf hrow
  have hB1kf : KF k B1 := reach_kf hR1 hBkf
  obtain ⟨B2, hR2, hz2, hc2⟩ := clear_col k kk hk B1 hB1kf (by
    intro i hi hne
    rw [hc1 i, hc1 kk]
    exact hcol i hi hne)
  refine ⟨B2, reach_trans hB (reach_trans hR1 hR2), ?_, hz2⟩
  intro j hj
  rw [hc2, hz1 j hj]

def dgl {n m : ℕ} (i0 : Fin n) (d : ZMod m) : Mnm n m :=
  diagonal (Function.update (fun _ => (1 : ZMod m)) i0 d)

lemma dgl_mul {n m : ℕ} (i0 : Fin n) (d e : ZMod m) : dgl i0 (d * e) = dgl i0 d * dgl i0 e := by
  unfold dgl
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = i0 <;> simp [Function.update, h]

lemma dgl_one {n m : ℕ} (i0 : Fin n) : dgl i0 (1 : ZMod m) = 1 := by
  unfold dgl
  simp

lemma dgl_unit {n m : ℕ} (i0 : Fin n) (u : (ZMod m)ˣ) : IsUnit (dgl i0 (u : ZMod m)) := by
  rw [isUnit_iff_isUnit_det]
  unfold dgl
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i0)]
  simp

lemma dgl_perm {n m : ℕ} (i0 i : Fin n) (d : ZMod m) :
    dgl i d = (Equiv.swap i0 i).permMatrix (ZMod m) * dgl i0 d *
      (Equiv.swap i0 i).permMatrix (ZMod m) := by
  ext a b
  simp only [dgl, Equiv.Perm.permMatrix, mul_apply, diagonal_apply]
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Finset.sum_ite_eq, mul_ite, ite_mul]
  rw [Finset.sum_eq_single (Equiv.swap i0 i a)]
  · simp only [Equiv.swap_apply_self, ite_true]
    by_cases hab : a = b
    · subst hab
      simp only [Function.update_apply, Equiv.swap_apply_def, if_true]
      split_ifs <;> simp_all
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have := congrArg (Equiv.swap i0 i) h
      simpa using this
  · intro x _ hx
    have : ¬ (Equiv.swap i0 i a = x) := fun h => hx h.symm
    simp [this]
  · simp

lemma perm_unit {n m : ℕ} (i0 i : Fin n) : IsUnit ((Equiv.swap i0 i).permMatrix (ZMod m)) := by
  rw [isUnit_iff_isUnit_det, det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i0 i)) with h | h <;> simp [h]


lemma diag_mem {n m : ℕ} [NeZero m] (S : Submonoid (Mnm n m)) (hU : ∀ U : Mnm n m, IsUnit U → U ∈ S)
    (i0 : Fin n) (hp : ∀ p : ℕ, p.Prime → p ∣ m → dgl i0 (p : ZMod m) ∈ S) (d : ZMod m) :
    dgl i0 d ∈ S := by
  have hnat : ∀ a : ℕ, 1 ≤ a → dgl i0 (a : ZMod m) ∈ S := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      by_cases h1 : a = 1
      · subst h1
        simpa [dgl_one] using S.one_mem
      obtain ⟨p, hp', hpa⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨b, rfl⟩ := hpa
      have hb : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · subst h; simp at ha
        · exact h
      have hblt : b < p * b := by
        have := hp'.two_le
        nlinarith
      have hbmem := ih b hblt hb
      rw [Nat.cast_mul, dgl_mul]
      refine S.mul_mem ?_ hbmem
      by_cases hpm : p ∣ m
      · exact hp p hp' hpm
      · have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp').2 hpm
        have := hU _ (dgl_unit i0 (ZMod.unitOfCoprime p hcop))
        simpa using this
  by_cases hd : d = 0
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
    have := hnat m hm
    rw [ZMod.natCast_self] at this
    rw [hd]; exact this
  · have hv : 1 ≤ d.val := Nat.one_le_iff_ne_zero.2 (fun h => hd ((ZMod.val_eq_zero d).1 h))
    have := hnat d.val hv
    rwa [ZMod.natCast_zmod_val] at this

lemma dgl_all {n m : ℕ} [NeZero m] (S : Submonoid (Mnm n m)) (hU : ∀ U : Mnm n m, IsUnit U → U ∈ S)
    (i0 : Fin n)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → dgl i0 (p : ZMod m) ∈ S) (i : Fin n) (d : ZMod m) :
    dgl i d ∈ S := by
  rw [dgl_perm i0 i d]
  exact S.mul_mem (S.mul_mem (hU _ (perm_unit i0 i)) (diag_mem S hU i0 hp d)) (hU _ (perm_unit i0 i))

lemma dgl_split {n m : ℕ} (kk : Fin n) (B : Mnm n m) (h1 : ∀ j, j ≠ kk → B kk j = 0)
    (h2 : ∀ i, i ≠ kk → B i kk = 0) :
    B = dgl kk (B kk kk) * (Matrix.of fun i j => if i = kk ∧ j = kk then 1 else B i j) := by
  ext i j
  unfold dgl
  rw [diagonal_mul]
  by_cases hi : i = kk
  · subst hi
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, h1 j hj]
  · simp [Function.update_apply, hi]

lemma all_mem {n m : ℕ} [NeZero m] (S : Submonoid (Mnm n m))
    (hU : ∀ U : Mnm n m, IsUnit U → U ∈ S) (hD : ∀ (i : Fin n) (d : ZMod m), dgl i d ∈ S) :
    ∀ A : Mnm n m, A ∈ S := by
  have key : ∀ d k : ℕ, k + d = n → ∀ A : Mnm n m, KF k A → A ∈ S := by
    intro d
    induction d with
    | zero =>
      intro k hk A hA
      have : A = 1 := by
        ext i j
        rw [hA i j (Or.inl (by omega)), Matrix.one_apply]
      rw [this]; exact S.one_mem
    | succ d ih =>
      intro k hk A hA
      have hkn : k < n := by omega
      obtain ⟨B, hR, h1, h2⟩ := pivot k ⟨k, hkn⟩ rfl A hA
      apply reach_mem S hU hR
      rw [dgl_split ⟨k, hkn⟩ B h1 h2]
      refine S.mul_mem (hD _ _) (ih (k + 1) (by omega) _ ?_)
      have hBkf := reach_kf hR hA
      intro i j hij
      simp only [of_apply]
      by_cases hc : i = ⟨k, hkn⟩ ∧ j = ⟨k, hkn⟩
      · obtain ⟨rfl, rfl⟩ := hc; simp
      · rw [if_neg hc]
        rcases lt_or_ge i.val k with hi | hi
        · exact hBkf i j (Or.inl hi)
        rcases lt_or_ge j.val k with hj | hj
        · exact hBkf i j (Or.inr hj)
        have hik : i.val = k ∨ j.val = k := by omega
        rcases hik with hik | hjk
        · have hi' : i = ⟨k, hkn⟩ := Fin.ext hik
          have hj' : j ≠ ⟨k, hkn⟩ := fun h => hc ⟨hi', h⟩
          rw [hi', h1 j hj']
          have : ⟨k, hkn⟩ ≠ j := fun h => hj' h.symm
          simp [this]
        · have hj' : j = ⟨k, hkn⟩ := Fin.ext hjk
          have hi' : i ≠ ⟨k, hkn⟩ := fun h => hc ⟨h, hj'⟩
          rw [hj', h2 i hi']
          simp [hi']
  intro A
  exact key n 0 (by omega) A (fun i j h => by exfalso; rcases h with h | h <;> omega)

lemma upper {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ T : Finset (Mnm n m), T.card ≤ omega m ∧
      Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤ := by
  haveI : NeZero m := ⟨by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨m.primeFactors.image (fun p : ℕ => (dgl i0 (p : ZMod m) : Mnm n m)), ?_, ?_⟩
  · exact Finset.card_image_le
  · rw [eq_top_iff]
    intro A _
    refine all_mem (Submonoid.closure _) ?_ ?_ A
    · intro U hU
      exact Submonoid.subset_closure (Or.inl hU)
    · apply dgl_all _ _ i0
      · intro p hp hpm
        apply Submonoid.subset_closure
        right
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Nat.mem_primeFactors]
        exact ⟨p, ⟨hp, hpm, by omega⟩, rfl⟩
      · intro U hU
        exact Submonoid.subset_closure (Or.inl hU)


def dq {n m : ℕ} (q : ℕ) (hq : q ∣ m) (A : Mnm n m) : ZMod q := ZMod.castHom hq (ZMod q) (det A)

lemma dq_mul {n m : ℕ} (q : ℕ) (hq : q ∣ m) (A B : Mnm n m) :
    dq q hq (A * B) = dq q hq A * dq q hq B := by
  unfold dq; rw [det_mul, map_mul]

lemma dq_one {n m : ℕ} (q : ℕ) (hq : q ∣ m) : dq q hq (1 : Mnm n m) = 1 := by
  unfold dq; rw [det_one, map_one]

lemma dq_unit {n m : ℕ} (q : ℕ) (hq : q ∣ m) [Fact q.Prime] (A : Mnm n m) (hA : IsUnit A) :
    dq q hq A ≠ 0 := by
  have := ((isUnit_iff_isUnit_det A).1 hA).map (ZMod.castHom hq (ZMod q))
  exact this.ne_zero

lemma dq_dgl {n m : ℕ} (q : ℕ) (hq : q ∣ m) (i0 : Fin n) (p : ℕ) :
    dq q hq (dgl i0 (p : ZMod m)) = (p : ZMod q) := by
  unfold dq dgl
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i0)]
  simp

lemma lower {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (T : Finset (Mnm n m))
    (h : Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤) :
    omega m ≤ T.card := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  have hPd : ∀ q ∈ m.primeFactors, q.Prime ∧ q ∣ m := fun q hq => by
    rw [Nat.mem_primeFactors] at hq; exact ⟨hq.1, hq.2.1⟩
  have claim : ∀ p ∈ m.primeFactors, ∃ t ∈ T, (∀ hp : p ∣ m, dq p hp t = 0) ∧
      ∀ q (hqm : q ∈ m.primeFactors), q ≠ p → dq q (hPd q hqm).2 t ≠ 0 := by
    intro p hpP
    by_contra hcon
    push_neg at hcon
    haveI : Fact p.Prime := ⟨(hPd p hpP).1⟩
    have hx : (dgl i0 (p : ZMod m) : Mnm n m) ∈ Submonoid.closure
        ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) := by
      rw [h]; trivial
    have key : ∀ A : Mnm n m, A ∈ Submonoid.closure
        ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) →
        (∀ q (hqm : q ∈ m.primeFactors), q ≠ p → dq q (hPd q hqm).2 A ≠ 0) →
        dq p (hPd p hpP).2 A ≠ 0 := by
      intro A hA
      induction hA using Submonoid.closure_induction with
      | mem x hx =>
        intro hG
        rcases hx with hx | hx
        · exact dq_unit _ _ x hx
        · intro h0
          obtain ⟨q, hqm, hqp, hq0⟩ := hcon x hx (fun hp => h0)
          exact hG q hqm hqp hq0
      | one =>
        intro _
        rw [dq_one]; exact one_ne_zero
      | mul x y _ _ ihx ihy =>
        intro hG
        have hx' : ∀ q (hqm : q ∈ m.primeFactors), q ≠ p → dq q (hPd q hqm).2 x ≠ 0 := by
          intro q hqm hqp h0
          apply hG q hqm hqp
          rw [dq_mul, h0, zero_mul]
        have hy' : ∀ q (hqm : q ∈ m.primeFactors), q ≠ p → dq q (hPd q hqm).2 y ≠ 0 := by
          intro q hqm hqp h0
          apply hG q hqm hqp
          rw [dq_mul, h0, mul_zero]
        rw [dq_mul]
        exact mul_ne_zero (ihx hx') (ihy hy')
    apply key _ hx
    · intro q hqm hqp
      rw [dq_dgl]
      haveI : Fact q.Prime := ⟨(hPd q hqm).1⟩
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq (hPd q hqm).1 (hPd p hpP).1).1 hd)
    · rw [dq_dgl]
      exact ZMod.natCast_self p
  choose! f hfT hf0 hf1 using claim
  unfold omega
  apply Finset.card_le_card_of_injOn f hfT
  intro p hp p' hp' hpp
  by_contra hne
  have h0 := hf0 p hp (hPd p hp).2
  have h1 := hf1 p' hp' p hp hne
  exact h1 (by rw [← hpp]; exact h0)

theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    relRank (Mnm n m) (IsUnit.submonoid (Mnm n m)) = omega m := by
  apply le_antisymm
  · obtain ⟨T, hc, hT⟩ := upper (n := n) (m := m) hn hm
    exact le_trans (Nat.sInf_le ⟨T, rfl, hT⟩) hc
  · obtain ⟨T, hc, hT⟩ := upper (n := n) (m := m) hn hm
    have hne : {k : ℕ | ∃ T : Finset (Mnm n m), T.card = k ∧
        Submonoid.closure (((IsUnit.submonoid (Mnm n m) : Submonoid (Mnm n m)) : Set (Mnm n m)) ∪
          (T : Set (Mnm n m))) = ⊤}.Nonempty := ⟨T.card, T, rfl, hT⟩
    obtain ⟨T', hc', hT'⟩ := Nat.sInf_mem hne
    unfold relRank
    rw [← hc']
    exact lower hn hm T' hT'

end D3
namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    relRank (PMnm n m) (IsUnit.submonoid (PMnm n m)) =
      relRank (Mnm n m) (IsUnit.submonoid (Mnm n m)) := by
  haveI : NeZero m := ⟨by omega⟩
  let π : Mnm n m →* PMnm n m := (scalarCon n m).mk'
  have hπ : ∀ A B : Mnm n m, π A = π B ↔ ∃ u : (ZMod m)ˣ, A = (u : ZMod m) • B := by
    intro A B
    exact Con.eq (scalarCon n m)
  have hsurj : Function.Surjective π := Con.mk'_surjective
  have hlift : ∀ A : Mnm n m, IsUnit (π A) → IsUnit A := by
    intro A hA
    obtain ⟨B, hB⟩ := hsurj (↑hA.unit⁻¹)
    have h1 : π (A * B) = π 1 := by
      rw [map_mul, hB, map_one]
      have := hA.unit.mul_inv
      simpa using this
    obtain ⟨u, hu⟩ := (hπ _ _).1 h1
    have h2 : A * ((↑u⁻¹ : ZMod m) • B) = 1 := by
      rw [Matrix.mul_smul, hu, smul_smul]
      simp
    have h3 : ((↑u⁻¹ : ZMod m) • B) * A = 1 := mul_eq_one_comm.1 h2
    exact ⟨⟨A, _, h2, h3⟩, rfl⟩
  have hunit : ∀ u : (ZMod m)ˣ, IsUnit ((u : ZMod m) • (1 : Mnm n m)) := by
    intro u
    refine ⟨⟨(u : ZMod m) • 1, (↑u⁻¹ : ZMod m) • 1, ?_, ?_⟩, rfl⟩ <;>
      simp [smul_smul]
  have hfin : Finite (Mnm n m) := inferInstance
  haveI : Finite (PMnm n m) := Finite.of_surjective π hsurj
  -- M-side to PM-side
  have hA : ∀ k ∈ {k : ℕ | ∃ T : Finset (Mnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤},
      ∃ k' ≤ k, k' ∈ {k : ℕ | ∃ T : Finset (PMnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (PMnm n m) : Set (PMnm n m)) ∪ (T : Set (PMnm n m))) = ⊤} := by
    classical
    rintro k ⟨T, hT, hc⟩
    refine ⟨(T.image π).card, hT ▸ Finset.card_image_le, T.image π, rfl, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨A, rfl⟩ := hsurj x
    have : A ∈ Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) := by
      rw [hc]; trivial
    have h2 := Submonoid.mem_map_of_mem π this
    rw [MonoidHom.map_mclosure] at h2
    refine Submonoid.closure_mono ?_ h2
    rintro y ⟨z, hz | hz, rfl⟩
    · exact Or.inl (IsUnit.map π hz)
    · exact Or.inr (by simpa using Finset.mem_image_of_mem π (Finset.mem_coe.1 hz))
  have hB : ∀ k ∈ {k : ℕ | ∃ T : Finset (PMnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (PMnm n m) : Set (PMnm n m)) ∪ (T : Set (PMnm n m))) = ⊤},
      ∃ k' ≤ k, k' ∈ {k : ℕ | ∃ T : Finset (Mnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤} := by
    classical
    rintro k ⟨T', hT, hc⟩
    let s : PMnm n m → Mnm n m := fun x => (hsurj x).choose
    have hs : ∀ x, π (s x) = x := fun x => (hsurj x).choose_spec
    refine ⟨(T'.image s).card, hT ▸ Finset.card_image_le, T'.image s, rfl, ?_⟩
    set C := Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ ((T'.image s : Finset (Mnm n m)) : Set (Mnm n m))) with hC
    have hDle : Submonoid.closure ((IsUnit.submonoid (PMnm n m) : Set (PMnm n m)) ∪ (T' : Set (PMnm n m))) ≤ C.map π := by
      rw [Submonoid.closure_le]
      rintro y (hy | hy)
      · obtain ⟨B, rfl⟩ := hsurj y
        have hBu : IsUnit B := hlift B hy
        exact ⟨B, Submonoid.subset_closure (Or.inl hBu), rfl⟩
      · exact ⟨s y, Submonoid.subset_closure (Or.inr (by simpa using ⟨y, hy, rfl⟩)), hs y⟩
    rw [hc] at hDle
    rw [eq_top_iff]
    intro A _
    obtain ⟨B, hBC, hB⟩ := hDle (Submonoid.mem_top (π A))
    obtain ⟨u, hu⟩ := (hπ _ _).1 hB.symm
    have : A = ((u : ZMod m) • (1 : Mnm n m)) * B := by
      rw [smul_mul_assoc, one_mul]; exact hu
    rw [this]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl (hunit u))) hBC
  have hne1 : {k : ℕ | ∃ T : Finset (Mnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤}.Nonempty := by
    classical
    haveI := Fintype.ofFinite (Mnm n m)
    exact ⟨_, Finset.univ, rfl, by
      rw [eq_top_iff]; intro x _
      exact Submonoid.subset_closure (Or.inr (by simp))⟩
  have hne2 : {k : ℕ | ∃ T : Finset (PMnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (PMnm n m) : Set (PMnm n m)) ∪ (T : Set (PMnm n m))) = ⊤}.Nonempty := by
    classical
    haveI := Fintype.ofFinite (PMnm n m)
    exact ⟨_, Finset.univ, rfl, by
      rw [eq_top_iff]; intro x _
      exact Submonoid.subset_closure (Or.inr (by simp))⟩
  unfold relRank
  apply le_antisymm
  · obtain ⟨k', hk', hk'm⟩ := hA _ (Nat.sInf_mem hne1)
    exact (Nat.sInf_le hk'm).trans hk'
  · obtain ⟨k', hk', hk'm⟩ := hB _ (Nat.sInf_mem hne2)
    exact (Nat.sInf_le hk'm).trans hk'

end Aird2026


theorem lemUp (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ T : Finset (Aird2026.PMnm n m), T.card = Aird2026.omega m ∧
      Submonoid.closure ({x : Aird2026.PMnm n m | IsUnit x} ∪ (T : Set (Aird2026.PMnm n m))) = ⊤ := by
  have h1 := Aird2026.main n m hn hm
  have h2 := D3.main n m hn hm
  have hne : {k : ℕ | ∃ T : Finset (Aird2026.PMnm n m), T.card = k ∧
      Submonoid.closure (((IsUnit.submonoid (Aird2026.PMnm n m) : Submonoid (Aird2026.PMnm n m)) : Set (Aird2026.PMnm n m)) ∪
        (T : Set (Aird2026.PMnm n m))) = ⊤}.Nonempty := by
    classical
    haveI : NeZero m := ⟨by omega⟩
    haveI : Finite (Aird2026.PMnm n m) :=
      Finite.of_surjective (Con.mk' (Aird2026.scalarCon n m)) Con.mk'_surjective
    haveI := Fintype.ofFinite (Aird2026.PMnm n m)
    exact ⟨_, Finset.univ, rfl, by
      rw [eq_top_iff]; intro x _
      exact Submonoid.subset_closure (Or.inr (by simp))⟩
  obtain ⟨T, hc, hT⟩ := Nat.sInf_mem hne
  refine ⟨T, ?_, hT⟩
  rw [hc]
  exact h1.trans h2


theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.mrank (Aird2026.PMnm n m) = Aird2026.grank (Aird2026.PGLnm n m) + Aird2026.omega m := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  haveI : Finite (Aird2026.PMnm n m) := Finite.of_surjective (Aird2026.scalarCon n m).mk' (Aird2026.scalarCon n m).mk'_surjective
  haveI : Fintype (Aird2026.PMnm n m) := Fintype.ofFinite _
  haveI : Fintype (Aird2026.PMnm n m)ˣ := Fintype.ofFinite _
  rw [← lemUR n m hn hm]
  have hne : {k : ℕ | ∃ S : Finset (Aird2026.PMnm n m), S.card = k ∧
      Submonoid.closure (S : Set (Aird2026.PMnm n m)) = ⊤}.Nonempty := by
    refine ⟨(Finset.univ : Finset (Aird2026.PMnm n m)).card, Finset.univ, rfl, ?_⟩
    rw [eq_top_iff]; intro x _; exact Submonoid.subset_closure (by simp)
  have hneG : {k : ℕ | ∃ S : Finset (Aird2026.PMnm n m)ˣ, S.card = k ∧
      Subgroup.closure (S : Set (Aird2026.PMnm n m)ˣ) = ⊤}.Nonempty := by
    refine ⟨(Finset.univ : Finset (Aird2026.PMnm n m)ˣ).card, Finset.univ, rfl, ?_⟩
    rw [eq_top_iff]; intro x _; exact Subgroup.subset_closure (by simp)
  apply le_antisymm
  · -- upper bound
    obtain ⟨T, hT, hcl⟩ := lemUp n m hn hm
    obtain ⟨G, hGc, hGg⟩ := Nat.sInf_mem hneG
    have hG : Aird2026.grank ((Aird2026.PMnm n m)ˣ) = G.card := by
      unfold Aird2026.grank; exact hGc.symm
    set S0 : Finset (Aird2026.PMnm n m) := G.image Units.val ∪ T with hS0
    have hunits : ∀ u : (Aird2026.PMnm n m)ˣ, (u : Aird2026.PMnm n m) ∈ Submonoid.closure (S0 : Set _) := by
      let H : Subgroup (Aird2026.PMnm n m)ˣ :=
        { carrier := {u | (u : Aird2026.PMnm n m) ∈ Submonoid.closure (S0 : Set _)}
          mul_mem' := fun {a b} ha hb => by simpa using Submonoid.mul_mem _ ha hb
          one_mem' := by simpa using Submonoid.one_mem _
          inv_mem' := fun {a} ha => by
            have h1 : a⁻¹ = a ^ (orderOf a - 1) := by
              apply inv_eq_of_mul_eq_one_right
              rw [mul_pow_sub_one (orderOf_pos a).ne']
              exact pow_orderOf_eq_one a
            have h2 : ((a⁻¹ : (Aird2026.PMnm n m)ˣ) : Aird2026.PMnm n m) ∈ Submonoid.closure (S0 : Set _) := by
              rw [h1, Units.val_pow_eq_pow_val]
              exact Submonoid.pow_mem _ ha _
            exact h2 }
      have : Subgroup.closure (G : Set (Aird2026.PMnm n m)ˣ) ≤ H := by
        rw [Subgroup.closure_le]
        intro u hu
        apply Submonoid.subset_closure
        have : (u : Aird2026.PMnm n m) ∈ S0 :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hu))
        exact this
      intro u
      have hu : u ∈ Subgroup.closure (G : Set (Aird2026.PMnm n m)ˣ) := by rw [hGg]; trivial
      exact this hu
    have hS0top : Submonoid.closure (S0 : Set (Aird2026.PMnm n m)) = ⊤ := by
      rw [eq_top_iff, ← hcl]
      apply Submonoid.closure_le.mpr
      rintro x (hx | hx)
      · obtain ⟨u, rfl⟩ := (show IsUnit x from hx)
        exact hunits u
      · exact Submonoid.subset_closure (by simp [hS0, hx])
    have h1 : Aird2026.mrank (Aird2026.PMnm n m) ≤ S0.card := Nat.sInf_le ⟨S0, rfl, hS0top⟩
    have h2 : S0.card ≤ G.card + T.card := by
      calc S0.card ≤ (G.image Units.val).card + T.card := Finset.card_union_le _ _
        _ ≤ G.card + T.card := by
          have := Finset.card_image_le (s := G) (f := Units.val)
          omega
    omega
  · -- lower bound
    obtain ⟨S, hSc, hSg⟩ := Nat.sInf_mem hne
    have hrank : Aird2026.mrank (Aird2026.PMnm n m) = S.card := by
      unfold Aird2026.mrank; exact hSc.symm
    have hom := lemLow n m hn hm S hSg
    set G' : Finset (Aird2026.PMnm n m)ˣ := Finset.univ.filter (fun u => (u : Aird2026.PMnm n m) ∈ S) with hG'
    have key : ∀ l : List (Aird2026.PMnm n m), (∀ x ∈ l, x ∈ S) → IsUnit l.prod →
        ∃ v ∈ Subgroup.closure (G' : Set (Aird2026.PMnm n m)ˣ), (v : Aird2026.PMnm n m) = l.prod := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨1, Subgroup.one_mem _, by simp⟩
      | cons a l ih =>
        intro hl hu
        rw [List.prod_cons] at hu
        have ha : IsUnit a := isUnit_of_mul_isUnit_left hu
        have hl' : IsUnit l.prod := isUnit_of_mul_isUnit_right hu
        obtain ⟨v, hv, hve⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hl'
        refine ⟨ha.unit * v, Subgroup.mul_mem _ (Subgroup.subset_closure ?_) hv, ?_⟩
        · simp [hG', ha.unit_spec, hl a (List.mem_cons_self)]
        · simp [hve, ha.unit_spec]
    have hgen : Subgroup.closure (G' : Set (Aird2026.PMnm n m)ˣ) = ⊤ := by
      rw [eq_top_iff]; intro u _
      have hmem : (u : Aird2026.PMnm n m) ∈ Submonoid.closure (S : Set _) := by rw [hSg]; trivial
      obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hmem
      obtain ⟨v, hv, hve⟩ := key l hl (by rw [hp]; exact u.isUnit)
      have : v = u := Units.ext (by rw [hve, hp])
      rw [← this]; exact hv
    have hgr : Aird2026.grank ((Aird2026.PMnm n m)ˣ) ≤ G'.card := Nat.sInf_le ⟨G', rfl, hgen⟩
    have hGS : G'.card ≤ (S.filter (fun x => IsUnit x)).card := by
      refine Finset.card_le_card_of_injOn (fun u => (u : Aird2026.PMnm n m)) ?_ ?_
      · intro u hu
        simp only [hG', Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu
        simp [hu]
      · intro a _ b _ h; exact Units.ext h
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => IsUnit x)
    have hdiff : ((S : Set (Aird2026.PMnm n m)) \ {x | IsUnit x}) = ↑(S.filter (fun x => ¬ IsUnit x)) := by
      ext x; simp
    rw [hdiff, Set.ncard_coe_finset] at hom
    omega
