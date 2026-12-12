-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P55.corollary_3_18
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:18:01.584684+00:00
-- url     : https://prove2.me/submissions/ae5c8613-1e96-4a48-8929-48e32ac4ada0

import Definitions.hex_10.hex_e5.Def_QAlgorithms_Papers_Independent_Intake100_P55

open QAlgorithms.Papers.Independent.Intake100.P55
open scoped Pointwise

noncomputable section

section SubmoduleProducts

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem triple_span_le {U V W : Set A} {S : Submodule R A}
    (h : ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, a * b * c ∈ S) :
    Submodule.span R U * Submodule.span R V * Submodule.span R W ≤ S := by
  rw [Submodule.span_mul_span, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
  exact h a ha b hb c hc

private theorem subalgebra_product_le (B : Subalgebra R A) :
    B.toSubmodule * B.toSubmodule ≤ B.toSubmodule :=
  Submodule.mul_le.mpr fun _ ha _ hb => B.mul_mem ha hb

private theorem corner_eq_product (B : Subalgebra R A) (e : A) :
    bmwCornerSpan e (B : Set A) = Submodule.span R {e} * B.toSubmodule * Submodule.span R {e} := by
  have h : ((Submodule.span R {e} * B.toSubmodule * Submodule.span R {e} : Submodule R A) : Set A) =
      {v | ∃ a ∈ (B : Set A), v = e * a * e} := by
    ext v
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Submodule.mem_mul_span_singleton,
      Submodule.mem_span_singleton_mul, Subalgebra.mem_toSubmodule]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e * a, ⟨a, ha, rfl⟩, rfl⟩
  rw [bmwCornerSpan, ← h, Submodule.span_eq]

private theorem right_eq_product (B : Subalgebra R A) (e : A) :
    rightSpan (B : Set A) e = B.toSubmodule * Submodule.span R {e} := by
  have h : ((B.toSubmodule * Submodule.span R {e} : Submodule R A) : Set A) =
      {v | ∃ a ∈ (B : Set A), v = a * e} := by
    ext v
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Submodule.mem_mul_span_singleton,
      Subalgebra.mem_toSubmodule, eq_comm (a := v)]
  rw [rightSpan, ← h, Submodule.span_eq]

end SubmoduleProducts

section Ordinary

variable {R : Type*} [CommRing R] (P : Ground R) (q : ℕ → R) {N : ℕ}

local notation "A" => OrdinaryAffineBMW P q false N
local notation "G" i:max => ghCrossing P q false N i false
local notation "H" i:max => ghCrossing P q false N i true
local notation "E" => ghContraction P q false N
local notation "L" => bmwLevel P q false false N
local notation "B" k:max => Subalgebra.toSubmodule (L k)
local notation "T" k:max => ({1, G k, E k} : Set A)
local notation "C" k:max => Submodule.span R (T k)
local notation "S" k:max => B k * C k * B k

private theorem crossing_inverse {i : ℕ} (hi : BMWIndex N i) : H i * G i = 1 := by
  simpa only [ghCrossing, presentation, map_mul, map_one] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.invR (P := P) (q := q) (aff := false) i hi)

private theorem crossing_inverse_right {i : ℕ} (hi : BMWIndex N i) : G i * H i = 1 := by
  simpa only [ghCrossing, presentation, map_mul, map_one] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.invL (P := P) (q := q) (aff := false) i hi)

private theorem crossing_skein {i : ℕ} (hi : BMWIndex N i) :
    H i = G i - P.z • (E i - 1) := by
  apply eq_sub_of_add_eq'
  symm
  apply sub_eq_iff_eq_add.mp
  simpa only [ghCrossing, ghContraction, presentation, Algebra.smul_def, AlgHom.commutes,
    map_mul, map_sub, map_one] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.skein (P := P) (q := q) (aff := false) i hi)

private theorem contraction_square {i : ℕ} (hi : BMWIndex N i) :
    E i * E i = (P.delta : R) • E i := by
  simpa only [ghContraction, presentation, Algebra.smul_def, AlgHom.commutes, pow_two, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.squareE (P := P) (q := q) (aff := false) i hi)

private theorem adjacent_contraction {i j : ℕ} (hi : BMWIndex N i) (hj : BMWIndex N j)
    (hij : BMWAdjacent i j) : E i * E j * E i = E i := by
  simpa only [ghContraction, presentation, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.tripleE (P := P) (q := q) (aff := false) i j hi hj hij)

private theorem adjacent_untwist {i j : ℕ} (hi : BMWIndex N i) (hj : BMWIndex N j)
    (hij : BMWAdjacent i j) : E i * G j * E i = (P.lam : R) • E i := by
  simpa only [ghContraction, ghCrossing, presentation, Algebra.smul_def, AlgHom.commutes, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.untwistNear (P := P) (q := q) (aff := false) i j hi hj hij)

private theorem tangle_left {i j : ℕ} (hi : BMWIndex N i) (hj : BMWIndex N j)
    (hij : BMWAdjacent i j) : G i * G j * E i = E j * E i := by
  simpa only [ghCrossing, ghContraction, presentation, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.tangleL (P := P) (q := q) (aff := false) i j hi hj hij)

private theorem tangle_right {i j : ℕ} (hi : BMWIndex N i) (hj : BMWIndex N j)
    (hij : BMWAdjacent i j) : E i * G j * G i = E i * E j := by
  simpa only [ghCrossing, ghContraction, presentation, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.tangleR (P := P) (q := q) (aff := false) i j hi hj hij)

private theorem crossing_untwist_left {i : ℕ} (hi : BMWIndex N i) :
    G i * E i = (↑P.lam⁻¹ : R) • E i := by
  simpa only [ghCrossing, ghContraction, presentation, Algebra.smul_def, AlgHom.commutes, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.untwistL (P := P) (q := q) (aff := false) i hi)

private theorem crossing_untwist_right {i : ℕ} (hi : BMWIndex N i) :
    E i * G i = (↑P.lam⁻¹ : R) • E i := by
  simpa only [ghCrossing, ghContraction, presentation, Algebra.smul_def, AlgHom.commutes, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.untwistR (P := P) (q := q) (aff := false) i hi)

private theorem level_le_of {m : ℕ} (hm : m ≤ N) {D : Subalgebra R A}
    (hg : ∀ i, BMWIndex m i → G i ∈ D) (he : ∀ i, BMWIndex m i → E i ∈ D) :
    L m ≤ D := by
  apply Algebra.adjoin_le
  rintro _ (⟨i, hi, rfl | rfl | rfl⟩ | ⟨hf, _⟩)
  · exact hg i hi
  · rw [crossing_skein P q ⟨hi.1, hi.2.trans_le hm⟩]
    exact D.sub_mem (hg i hi) (D.toSubmodule.smul_mem _ (D.sub_mem (he i hi) D.one_mem))
  · exact he i hi
  · cases hf

private theorem crossing_mem_level (m i : ℕ) (hi : BMWIndex m i) (inv : Bool) :
    ghCrossing P q false N i inv ∈ L m := by
  apply Algebra.subset_adjoin
  cases inv
  · exact Or.inl ⟨i, hi, Or.inl rfl⟩
  · exact Or.inl ⟨i, hi, Or.inr (Or.inl rfl)⟩

private theorem contraction_mem_level (m i : ℕ) (hi : BMWIndex m i) : E i ∈ L m :=
  Algebra.subset_adjoin (Or.inl ⟨i, hi, Or.inr (Or.inr rfl)⟩)

private theorem level_mono {m k : ℕ} (hm : m ≤ k) : L m ≤ L k := by
  apply Algebra.adjoin_mono
  rintro a (⟨i, hi, h⟩ | ⟨hf, _⟩)
  · exact Or.inl ⟨i, ⟨hi.1, hi.2.trans_le hm⟩, h⟩
  · cases hf

private theorem level_scalar (m : ℕ) (hm : m ≤ 1) : B m = 1 := by
  have hempty : L m = ⊥ := by
    unfold bmwLevel
    rw [← Algebra.adjoin_empty R A]
    congr 1
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a (⟨i, hi, _⟩ | ⟨hf, _⟩)
    · exact (Nat.not_lt_of_ge (hi.1.trans' hm)) hi.2
    · cases hf
  ext a
  rw [Subalgebra.mem_toSubmodule, hempty, Algebra.mem_bot, Submodule.mem_one]
  rfl

private theorem distant_commute {j i : ℕ} (hi : BMWIndex N i) (hj : j + 1 ≤ i)
    {x : A} (hx : x ∈ C i) {a : A} (ha : a ∈ B j) : Commute x a := by
  refine Commute.span_left (fun y hy => ?_) x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact Commute.one_left a
  · have ha' : a ∈ Subalgebra.centralizer R ({G i} : Set A) := by
      have hiN := hi.2
      refine level_le_of P q (show j ≤ N by omega) (fun t ht => ?_) (fun t ht => ?_) ha
      all_goals
        have htj := ht.2
        apply (Subalgebra.mem_centralizer_iff R).mpr
        intro b hb
        rw [Set.mem_singleton_iff.mp hb]
      · simpa only [ghCrossing, presentation, map_mul] using
          RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.ggFar (P := P) (q := q)
            (aff := false) i t hi ⟨ht.1, by omega⟩ (Or.inr (by omega)))
      · simpa only [ghCrossing, ghContraction, presentation, map_mul] using
          RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.geFar (P := P) (q := q)
            (aff := false) i t hi ⟨ht.1, by omega⟩ (Or.inr (by omega)))
    exact ((Subalgebra.mem_centralizer_iff R).mp ha') _ rfl
  · have ha' : a ∈ Subalgebra.centralizer R ({E i} : Set A) := by
      have hiN := hi.2
      refine level_le_of P q (show j ≤ N by omega) (fun t ht => ?_) (fun t ht => ?_) ha
      all_goals
        have htj := ht.2
        apply (Subalgebra.mem_centralizer_iff R).mpr
        intro b hb
        rw [Set.mem_singleton_iff.mp hb]
      · symm
        simpa only [ghCrossing, ghContraction, presentation, map_mul] using
          RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.geFar (P := P) (q := q)
            (aff := false) t i ⟨ht.1, by omega⟩ hi (Or.inl (by omega)))
      · simpa only [ghContraction, presentation, map_mul] using
          RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.eeFar (P := P) (q := q)
            (aff := false) i t hi ⟨ht.1, by omega⟩ (Or.inr (by omega)))
    exact ((Subalgebra.mem_centralizer_iff R).mp ha') _ rfl

private theorem normal_mem {k : ℕ} {a x b : A}
    (ha : a ∈ B k) (hx : x ∈ T k) (hb : b ∈ B k) : a * x * b ∈ S k :=
  Submodule.mul_mem_mul (Submodule.mul_mem_mul ha (Submodule.subset_span hx)) hb

private theorem middle_mem (k : ℕ) {x : A} (hx : x ∈ T k) : x ∈ S k := by
  simpa only [one_mul, mul_one] using normal_mem P q (L k).one_mem hx (L k).one_mem

private theorem bottom_mem (k : ℕ) {x : A} (hx : x ∈ B k) : x ∈ S k := by
  simpa only [mul_one] using normal_mem P q hx (Set.mem_insert 1 _) (L k).one_mem

private theorem same_level_products {k : ℕ} (hk : BMWIndex N k) : C k * C k ≤ C k := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change x * y ∈ C k
  have hg : G k ∈ C k := Submodule.subset_span (by simp)
  have he : E k ∈ C k := Submodule.subset_span (by simp)
  have h1 : (1 : A) ∈ C k := Submodule.subset_span (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals try (simp only [one_mul, mul_one]; assumption)
  · have h := congrArg (fun x : A => G k * x) (crossing_skein P q hk)
    simp only [crossing_inverse_right P q hk, mul_sub, mul_smul_comm, mul_one,
      crossing_untwist_left P q hk] at h
    rw [sub_eq_iff_eq_add.mp h.symm]
    exact (C k).add_mem h1 ((C k).smul_mem _ ((C k).sub_mem ((C k).smul_mem _ he) hg))
  · rw [crossing_untwist_left P q hk]
    exact (C k).smul_mem _ he
  · rw [crossing_untwist_right P q hk]
    exact (C k).smul_mem _ he
  · rw [contraction_square P q hk]
    exact (C k).smul_mem _ he

/-- Reduce the products at two adjacent levels using the BMW relations. -/
private theorem adjacent_level_products {j : ℕ} (hj : 1 ≤ j) (hk : j + 1 < N) :
    C (j+1) * C j * C (j+1) ≤ S (j+1) := by
  have hjN : BMWIndex N j := ⟨hj, by omega⟩
  have hkN : BMWIndex N (j+1) := ⟨by omega, hk⟩
  have hkj : BMWAdjacent (j+1) j := Or.inr rfl
  have hjk : BMWAdjacent j (j+1) := Or.inl rfl
  have hg : G j ∈ B (j+1) := crossing_mem_level P q (j+1) j ⟨hj, by omega⟩ false
  have hh : H j ∈ B (j+1) := crossing_mem_level P q (j+1) j ⟨hj, by omega⟩ true
  have he : E j ∈ B (j+1) := contraction_mem_level P q (j+1) j ⟨hj, by omega⟩
  have h1 : (1 : A) ∈ B (j+1) := (L (j+1)).one_mem
  have hleft : G (j+1) * E j = H j * (E (j+1) * E j) := by
    rw [← tangle_left P q hjN hkN hjk, ← mul_assoc, ← mul_assoc, crossing_inverse P q hjN, one_mul]
  have hright : E j * G (j+1) = (E j * E (j+1)) * H j := by
    rw [← tangle_right P q hjN hkN hjk, mul_assoc, crossing_inverse_right P q hjN, mul_one]
  have hbrace : G (j+1) * E j * E (j+1) = H j * E (j+1) := by
    rw [hleft, mul_assoc, adjacent_contraction P q hkN hjN hkj]
  have hbraid : G (j+1) * G j * G (j+1) = G j * G (j+1) * G j := by
    symm
    simpa only [ghCrossing, presentation, map_mul] using
      RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.braid (P := P) (q := q) (aff := false) j hj hk)
  have hspan : C (j+1) ≤ S (j+1) := Submodule.span_le.mpr fun _ h => middle_mem P q _ h
  apply triple_span_le
  intro x hx y hy z hz
  have hyB : y ∈ B (j+1) := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy |>.elim
      (fun h => h ▸ h1) (fun h => h.elim (fun h => h ▸ hg) (fun h => h ▸ he))
  have hpair : x * 1 * z ∈ S (j+1) := by
    rw [mul_one]
    exact hspan (same_level_products P q hkN
      (Submodule.mul_mem_mul (Submodule.subset_span hx) (Submodule.subset_span hz)))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl
  · rcases hz with rfl | rfl | rfl
    · simpa only [one_mul, mul_one] using bottom_mem P q (j+1) hyB
    · simpa only [one_mul, mul_one] using normal_mem P q hyB (by simp) h1
    · simpa only [one_mul, mul_one] using normal_mem P q hyB (by simp) h1
  · rcases hz with rfl | rfl | rfl
    · simpa only [one_mul, mul_one] using normal_mem P q h1 (by simp) hyB
    · rcases hy with rfl | rfl | rfl
      · exact hpair
      · rw [hbraid]
        exact normal_mem P q hg (by simp) hg
      · rw [hleft, mul_assoc (H j), mul_assoc (E (j+1)) (E j), hright,
          ← mul_assoc (E (j+1)) (E j * E (j+1)), ← mul_assoc (E (j+1)) (E j),
          adjacent_contraction P q hkN hjN hkj, ← mul_assoc (H j)]
        exact normal_mem P q hh (by simp) hh
    · rcases hy with rfl | rfl | rfl
      · exact hpair
      · rw [tangle_left P q hkN hjN hkj]
        simpa only [mul_one] using normal_mem P q he (by simp) h1
      · rw [hbrace]
        simpa only [mul_one] using normal_mem P q hh (by simp) h1
  · rcases hz with rfl | rfl | rfl
    · simpa only [one_mul, mul_one] using normal_mem P q h1 (by simp) hyB
    · rcases hy with rfl | rfl | rfl
      · exact hpair
      · rw [tangle_right P q hkN hjN hkj]
        simpa only [one_mul] using normal_mem P q h1 (by simp) he
      · rw [mul_assoc (E (j+1)) (E j), hright, ← mul_assoc (E (j+1)) (E j * E (j+1)),
          ← mul_assoc (E (j+1)) (E j), adjacent_contraction P q hkN hjN hkj]
        simpa only [one_mul] using normal_mem P q h1 (by simp) hh
    · rcases hy with rfl | rfl | rfl
      · exact hpair
      · rw [adjacent_untwist P q hkN hjN hkj]
        exact (S (j+1)).smul_mem _ (middle_mem P q _ (by simp))
      · rw [adjacent_contraction P q hkN hjN hkj]
        exact middle_mem P q _ (by simp)

/-- Proposition 3.14 applied to the generator images inside a fixed ambient algebra. -/
private theorem ordinary_bimodule_span (k : ℕ) (hk : k < N) : B (k+1) ≤ S k := by
  induction k with
  | zero =>
    rw [level_scalar P q 1 (by omega), level_scalar P q 0 (by omega), one_mul, mul_one]
    exact Submodule.one_le.mpr (Submodule.subset_span (by simp))
  | succ j ih =>
    let k := j + 1
    change B (k+1) ≤ S k
    have hkN : BMWIndex N k := ⟨by omega, hk⟩
    have h1 : (1 : A) ∈ S k := middle_mem P q k (by simp)
    have hmid : C k * B k * C k ≤ S k := by
      cases j with
      | zero =>
        rw [show k = 1 from rfl, level_scalar P q 1 (by omega), mul_one, one_mul, mul_one]
        exact same_level_products P q hkN
      | succ t =>
        have hcomm : C k * B (t+1) = B (t+1) * C k :=
          Submodule.mul_comm_of_commute fun _ hx _ ha =>
            distant_commute P q hkN (by rfl) hx ha
        have hwiden : B (t+1) ≤ B k := fun _ h => level_mono P q (Nat.le_succ _) h
        calc
          C k * B k * C k ≤ C k * S (t+1) * C k :=
            mul_le_mul_left (mul_le_mul_right (ih (Nat.lt_of_succ_lt hk)) _) _
          _ = (C k * B (t+1)) * (C (t+1) * (B (t+1) * C k)) := by
            simp only [mul_assoc]
          _ = (B (t+1) * C k) * (C (t+1) * (C k * B (t+1))) :=
            congrArg₂ (· * ·) hcomm (congrArg (C (t+1) * ·) hcomm.symm)
          _ = B (t+1) * (C k * C (t+1) * C k) * B (t+1) := by
            simp only [mul_assoc]
          _ ≤ B k * S k * B k := mul_le_mul' (mul_le_mul' hwiden
            (adjacent_level_products P q (Nat.succ_pos t) hk)) hwiden
          _ = (B k * B k) * C k * (B k * B k) := by simp only [mul_assoc]
          _ ≤ S k := mul_le_mul' (mul_le_mul_left (subalgebra_product_le (L k)) _)
            (subalgebra_product_le (L k))
    have hB : B k * B k ≤ B k := subalgebra_product_le (L k)
    have hclosed : S k * S k ≤ S k := calc
      _ = B k * (C k * (B k * B k) * C k) * B k := by simp only [mul_assoc]
      _ ≤ B k * (C k * B k * C k) * B k :=
        mul_le_mul_left (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hB _) _) _) _
      _ ≤ B k * S k * B k := mul_le_mul_left (mul_le_mul_right hmid _) _
      _ = (B k * B k) * C k * (B k * B k) := by simp only [mul_assoc]
      _ ≤ S k := mul_le_mul' (mul_le_mul_left hB _) hB
    let D := (S k).toSubalgebra h1 fun _ _ ha hb => hclosed (Submodule.mul_mem_mul ha hb)
    have hlevel : L (k+1) ≤ D := by
      refine level_le_of P q (Nat.succ_le_of_lt hk) ?_ ?_
      · intro i hi
        change G i ∈ S k
        by_cases h : i = k
        · subst i
          exact middle_mem P q k (by simp)
        · have hi' : BMWIndex k i := ⟨hi.1, by have := hi.2; omega⟩
          exact bottom_mem P q k (crossing_mem_level P q k i hi' false)
      · intro i hi
        change E i ∈ S k
        by_cases h : i = k
        · subst i
          exact middle_mem P q k (by simp)
        · have hi' : BMWIndex k i := ⟨hi.1, by have := hi.2; omega⟩
          exact bottom_mem P q k (contraction_mem_level P q k i hi')
    exact fun _ h => hlevel h

local notation "F" i:max => Submodule.span R ({E i} : Set A)

private theorem contraction_line_square {i : ℕ} (hi : BMWIndex N i) : F i * F i = F i := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton, contraction_square P q hi]
  exact Submodule.span_singleton_smul_eq P.delta.isUnit _

private theorem compress_middle {k : ℕ} (hk : 1 ≤ k) (hN : k+1 < N) :
    F (k+1) * C k * F (k+1) ≤ F (k+1) := by
  have hkN : BMWIndex N k := ⟨hk, by omega⟩
  have hnext : BMWIndex N (k+1) := ⟨by omega, hN⟩
  have hadj : BMWAdjacent (k+1) k := Or.inr rfl
  have he : E (k+1) ∈ F (k+1) := Submodule.subset_span (by simp)
  apply triple_span_le
  intro a ha b hb c hc
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hc]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
  rcases hb with rfl | rfl | rfl
  · rw [mul_one, contraction_square P q hnext]
    exact (F (k+1)).smul_mem _ he
  · rw [adjacent_untwist P q hnext hkN hadj]
    exact (F (k+1)).smul_mem _ he
  · rw [adjacent_contraction P q hnext hkN hadj]
    exact he

private theorem ordinary_corner (k : ℕ) (hN : k+1 < N) :
    bmwCornerSpan (R := R) (E (k+1)) (L (k+1) : Set A) = rightSpan (L k : Set A) (E (k+1)) := by
  rw [corner_eq_product, right_eq_product]
  change F (k+1) * B (k+1) * F (k+1) = B k * F (k+1)
  have hnext : BMWIndex N (k+1) := ⟨by omega, hN⟩
  have hsq : F (k+1) * F (k+1) = F (k+1) := contraction_line_square P q hnext
  have hline : F (k+1) ≤ C (k+1) := Submodule.span_mono (by simp)
  have hcomm : F (k+1) * B k = B k * F (k+1) :=
    Submodule.mul_comm_of_commute fun _ hx _ ha => distant_commute P q hnext le_rfl (hline hx) ha
  have hmon : B k ≤ B (k+1) := fun _ h => level_mono P q (Nat.le_succ k) h
  apply le_antisymm
  · cases k with
    | zero => rw [level_scalar P q 1 (by omega), level_scalar P q 0 (by omega), mul_one, one_mul, hsq]
    | succ t =>
      calc
        _ ≤ F (t+2) * S (t+1) * F (t+2) :=
          mul_le_mul_left (mul_le_mul_right (ordinary_bimodule_span P q (t+1) (by omega)) _) _
        _ = (F (t+2) * B (t+1)) * (C (t+1) * (B (t+1) * F (t+2))) := by
          simp only [mul_assoc]
        _ = (B (t+1) * F (t+2)) * (C (t+1) * (F (t+2) * B (t+1))) :=
          congrArg₂ (· * ·) hcomm (congrArg (C (t+1) * ·) hcomm.symm)
        _ = B (t+1) * (F (t+2) * C (t+1) * F (t+2)) * B (t+1) := by
          simp only [mul_assoc]
        _ ≤ B (t+1) * F (t+2) * B (t+1) :=
          mul_le_mul_left (mul_le_mul_right (compress_middle P q (Nat.succ_pos t) hN) _) _
        _ = (B (t+1) * B (t+1)) * F (t+2) := by rw [mul_assoc, hcomm, ← mul_assoc]
        _ ≤ B (t+1) * F (t+2) := mul_le_mul_left (subalgebra_product_le (L (t+1))) _
  · calc
      B k * F (k+1) = B k * (F (k+1) * F (k+1)) := congrArg (B k * ·) hsq.symm
      _ = F (k+1) * B k * F (k+1) := by rw [← mul_assoc, hcomm]
      _ ≤ F (k+1) * B (k+1) * F (k+1) := mul_le_mul_left (mul_le_mul_right hmon _) _

end Ordinary

variable {R : Type*} [CommRing R] (P : Ground R) (q : ℕ → R)

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    bmwCornerSpan (R := R) (ghContraction P q false (n+1) n)
      (bmwLevel P q false false (n+1) n : Set (OrdinaryAffineBMW P q false (n+1))) =
    rightSpan (R := R) (bmwLevel P q false false (n+1) (n-1) : Set (OrdinaryAffineBMW P q false (n+1)))
      (ghContraction P q false (n+1) n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ordinary_corner P q k (N := k+2) (by omega)
