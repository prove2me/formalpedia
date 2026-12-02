-- Prove2me | solution 1 for CoverModular.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @ywei
-- created : 2026-12-02T13:46:53.181728+00:00
-- url     : https://prove2.me/submissions/4aec07cb-866c-491e-97ed-cc4dfce9ee3d

import Definitions.hex_ea.hex_78.Def_CoverModular_IsCoverModular
import Definitions.hex_d8.hex_35.Def_CoverModular_Supplement_h
import Definitions.hex_21.hex_b5.Def_CoverModular_Supplement_colSparsity
import Definitions.hex_37.hex_f1.Def_CoverModular_Supplement_hZ
import Theorems.hex_6a.hex_c5.Thm_PochetWolsey_Decomposition_tu_box_integral

namespace CoverModular.Supplement.TheoremTwoProof

variable {U : Type*} [DecidableEq U] {m n : ℕ}
variable {a : Fin m → Fin n → ℕ} {p : Fin n → ℝ} {b : Fin m → ℝ} {J : U → Finset (Fin n)}

private theorem mem_jUnion {S : Finset U} {j : Fin n} :
    j ∈ jUnion J S ↔ ∃ k ∈ S, j ∈ J k := Finset.mem_biUnion

theorem feasible_zero (hb : ∀ i, 0 ≤ b i) (S : Finset U) :
    Feasible a b J S (fun _ => 0) := ⟨fun i => by simpa using hb i, fun _ _ => rfl, fun _ => le_rfl⟩

theorem values_nonempty (hb : ∀ i, 0 ≤ b i) (S : Finset U) :
    (objective p '' {x | Feasible a b J S x}).Nonempty :=
  ⟨objective p (fun _ => 0), _, feasible_zero hb S, rfl⟩

theorem objective_le_h {S : Finset U} {x : Fin n → ℝ}
    (hbound : BddAbove (objective p '' {y | Feasible a b J S y})) (hx : Feasible a b J S x) :
    objective p x ≤ h a p b J S := le_csSup hbound ⟨x, hx, rfl⟩

private theorem feasible_mono {S T : Finset U} {x : Fin n → ℝ} (hST : S ⊆ T)
    (hx : Feasible a b J S x) : Feasible a b J T x :=
  ⟨hx.1, fun j hj => hx.2.1 j fun h => by
    obtain ⟨k, hk, hjk⟩ := mem_jUnion.mp h
    exact hj (mem_jUnion.mpr ⟨k, hST hk, hjk⟩), hx.2.2⟩

noncomputable def load (a : Fin m → Fin n → ℕ) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j, (a i j : ℝ) * x j

private theorem load_nonneg (a : Fin m → Fin n → ℕ) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin m) :
    0 ≤ load a x i := Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx j)

private noncomputable def fraction (a : Fin m → Fin n → ℕ) (b : Fin m → ℝ)
    (v : Fin n → ℝ) (i : Fin m) : ℝ := load a v i / b i

private noncomputable def columnCharge (a : Fin m → Fin n → ℕ) (b : Fin m → ℝ)
    (v : Fin n → ℝ) (j : Fin n) : ℝ := ∑ i, (a i j : ℝ) * fraction a b v i

private noncomputable def charge (a : Fin m → Fin n → ℕ) (p : Fin n → ℝ) (b : Fin m → ℝ)
    (u v : Fin n → ℝ) : ℝ := ∑ j, (p j * u j) * columnCharge a b v j

private theorem fraction_bounds (hb : ∀ i, 0 ≤ b i) {S : Finset U} {v : Fin n → ℝ}
    (hv : Feasible a b J S v) (i : Fin m) : 0 ≤ fraction a b v i ∧ fraction a b v i ≤ 1 := by
  refine ⟨div_nonneg (load_nonneg a hv.2.2 i) (hb i), ?_⟩
  by_cases hi : b i = 0
  · simp [fraction, hi]
  · exact (div_le_iff₀ (lt_of_le_of_ne (hb i) (Ne.symm hi))).2 (by simpa [load] using hv.1 i)

private theorem fraction_mul {S : Finset U} {v : Fin n → ℝ}
    (hv : Feasible a b J S v) (i : Fin m) : fraction a b v i * b i = load a v i := by
  by_cases hi : b i = 0
  · have hle : load a v i ≤ b i := hv.1 i
    have hz : load a v i = 0 := le_antisymm (hle.trans_eq hi) (load_nonneg a hv.2.2 i)
    simp [hi, hz]
  · exact div_mul_cancel₀ _ hi

/-- Keep as much of the incumbent as the new allocation permits on every row. -/
private theorem augmentation_le (hp : ∀ j, 0 ≤ p j) (hb : ∀ i, 0 ≤ b i)
    {S : Finset U} {k : U} {u v : Fin n → ℝ} (hu : Feasible a b J S u)
    (hv : Feasible a b J {k} v)
    (hbdd : BddAbove (objective p '' {x | Feasible a b J (insert k S) x})) :
    objective p v + objective p u - charge a p b u v ≤ h a p b J (insert k S) := by
  let keep := fun j => max 0 (1 - columnCharge a b v j)
  let y := fun j => v j + keep j * u j
  have hr (i : Fin m) (j : Fin n) (hij : a i j ≠ 0) : fraction a b v i ≤ columnCharge a b v j := by
    have hA : (1 : ℝ) ≤ a i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hij
    have hnon := (fraction_bounds hb hv i).1
    calc
      fraction a b v i ≤ (a i j : ℝ) * fraction a b v i := by
        simpa using mul_le_mul_of_nonneg_right hA hnon
      _ ≤ _ := Finset.single_le_sum (f := fun r => (a r j : ℝ) * fraction a b v r)
        (fun r _ => mul_nonneg (Nat.cast_nonneg _) (fraction_bounds hb hv r).1) (Finset.mem_univ i)
  have hy : Feasible a b J (insert k S) y := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      let q := fraction a b v i
      have hq : q ≤ 1 := (fraction_bounds hb hv i).2
      have hterm (j : Fin n) : (a i j : ℝ) * (keep j * u j) ≤ (1 - q) * ((a i j : ℝ) * u j) := by
        by_cases hij : a i j = 0
        · simp [hij]
        · have hkeep : keep j ≤ 1 - q := max_le (sub_nonneg.mpr hq) (sub_le_sub_left (hr i j hij) _)
          calc
            _ = keep j * ((a i j : ℝ) * u j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hkeep (mul_nonneg (Nat.cast_nonneg _) (hu.2.2 j))
      have hu_i : load a u i ≤ b i := hu.1 i
      change load a y i ≤ b i
      calc
        load a y i = load a v i + ∑ j, (a i j : ℝ) * (keep j * u j) := by
          simp [load, y, mul_add, Finset.sum_add_distrib]
        _ ≤ load a v i + (1 - q) * load a u i := by
          unfold load
          rw [Finset.mul_sum]
          exact add_le_add_right (Finset.sum_le_sum fun j _ => hterm j) _
        _ ≤ load a v i + (1 - q) * b i :=
          add_le_add_right (mul_le_mul_of_nonneg_left hu_i (sub_nonneg.mpr hq)) _
        _ = b i := by
          have he : q * b i = load a v i := fraction_mul hv i
          linarith only [he]
    · intro j hj
      have hu' := feasible_mono (Finset.subset_insert k S) hu
      have hv' := feasible_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self k S)) hv
      simp [y, hu'.2.1 j hj, hv'.2.1 j hj]
    · intro j
      exact add_nonneg (hv.2.2 j) (mul_nonneg (le_max_left _ _) (hu.2.2 j))
  calc
    objective p v + objective p u - charge a p b u v =
        ∑ j, (p j * v j + (1 - columnCharge a b v j) * (p j * u j)) := by
      unfold objective charge
      simp only [mul_comm (1 - _) (p _ * _), mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    _ ≤ objective p y := by
      apply Finset.sum_le_sum
      intro j _
      have hi := mul_le_mul_of_nonneg_right (le_max_right 0 (1 - columnCharge a b v j))
        (mul_nonneg (hp j) (hu.2.2 j))
      change _ ≤ p j * (v j + keep j * u j)
      change _ ≤ keep j * (p j * u j) at hi
      linarith only [hi]
    _ ≤ h a p b J (insert k S) := objective_le_h hbdd hy

private theorem partition_feasible {K : Finset U} (hK : K.Nonempty) {x : Fin n → ℝ}
    (hx : Feasible a b J K x) :
    ∃ v : U → Fin n → ℝ, (∀ k ∈ K, Feasible a b J {k} (v k)) ∧ (∀ j, ∑ k ∈ K, v k j = x j) := by
  classical
  obtain ⟨k₀, hk₀⟩ := hK
  let owner := fun j => if hj : j ∈ jUnion J K then (mem_jUnion.mp hj).choose else k₀
  have howner (j : Fin n) : owner j ∈ K := by
    unfold owner
    split
    · rename_i hj
      exact (mem_jUnion.mp hj).choose_spec.1
    · exact hk₀
  have henabled (j : Fin n) (hj : j ∈ jUnion J K) : j ∈ J (owner j) := by
    rw [show owner j = (mem_jUnion.mp hj).choose by simp [owner, hj]]
    exact (mem_jUnion.mp hj).choose_spec.2
  let v := fun k j => if owner j = k then x j else 0
  refine ⟨v, ?_, ?_⟩
  · intro k _
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine (Finset.sum_le_sum (fun j _ => ?_)).trans (hx.1 i)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      by_cases he : owner j = k <;> simp [v, he, hx.2.2 j]
    · intro j hj
      by_cases he : owner j = k
      · have hnot : j ∉ jUnion J K := by
          intro hk
          apply hj
          exact mem_jUnion.mpr ⟨k, Finset.mem_singleton_self _, he ▸ henabled j hk⟩
        simp [v, he, hx.2.1 j hnot]
      · simp [v, he]
    · intro j
      by_cases he : owner j = k <;> simp [v, he, hx.2.2 j]
  · intro j
    simp [v, Finset.sum_ite_eq, howner]

private theorem charge_le (hp : ∀ j, 0 ≤ p j) (hb : ∀ i, 0 ≤ b i)
    {S K : Finset U} {u x : Fin n → ℝ} (hu : Feasible a b J S u) (hx : Feasible a b J K x) :
    charge a p b u x ≤ (colSparsity a : ℝ) * objective p u := by
  unfold charge objective
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm (colSparsity a : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp j) (hu.2.2 j))
  calc
    columnCharge a b x j ≤ ∑ i, (a i j : ℝ) := by
      exact Finset.sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_left (fraction_bounds hb hx i).2 (Nat.cast_nonneg (a i j))
    _ ≤ _ := by
      have hs : (∑ i, a i j) ≤ colSparsity a := Finset.le_sup (f := fun k => ∑ i, a i k) (Finset.mem_univ j)
      exact_mod_cast hs

theorem real_properties (hp : ∀ j, 0 ≤ p j) (hb : ∀ i, 0 ≤ b i)
    (hbdd : ∀ S : Finset U, BddAbove (objective p '' {x | Feasible a b J S x})) :
    (∀ S, 0 ≤ h a p b J S) ∧
      (∀ S T, S ⊆ T → h a p b J S ≤ h a p b J T) ∧
      (∀ S T, h a p b J (S ∪ T) - (colSparsity a : ℝ) * h a p b J S ≤
        ∑ k ∈ T \ S, (h a p b J (insert k S) - h a p b J S)) := by
  classical
  have hn (S : Finset U) : 0 ≤ h a p b J S := by
    simpa [objective] using objective_le_h (hbdd S) (feasible_zero hb S)
  have he : h a p b J ∅ = 0 := by
    apply le_antisymm _ (hn ∅)
    apply csSup_le (values_nonempty hb ∅)
    rintro _ ⟨x, hx, rfl⟩
    have hz (j : Fin n) : x j = 0 := hx.2.1 j (by simp [jUnion])
    simp [objective, hz]
  refine ⟨hn, ?_, ?_⟩
  · intro S T hST
    apply csSup_le (values_nonempty hb S)
    rintro _ ⟨x, hx, rfl⟩
    exact objective_le_h (hbdd T) (feasible_mono hST hx)
  · intro S T
    let K := S ∪ T
    let gain := fun k => h a p b J (insert k S) - h a p b J S
    have hgains : (∑ k ∈ T \ S, gain k) = ∑ k ∈ K, gain k := by
      apply Finset.sum_subset (fun k hk => Finset.mem_union_right _ (Finset.mem_sdiff.mp hk).1)
      intro k hk hnot
      have hkS : k ∈ S := by
        rcases Finset.mem_union.mp hk with h | h
        · exact h
        · by_contra hS
          exact hnot (Finset.mem_sdiff.mpr ⟨h, hS⟩)
      simp [gain, Finset.insert_eq_of_mem hkS]
    change h a p b J K - _ ≤ ∑ k ∈ T \ S, gain k
    rw [hgains]
    apply sub_le_iff_le_add.mpr
    by_cases hK : K.Nonempty
    · apply csSup_le (values_nonempty hb K)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨v, hv, hsplit⟩ := partition_feasible hK hx
      have hobj : ∑ k ∈ K, objective p (v k) = objective p x := by
        unfold objective
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hsplit]
      have hload (i : Fin m) : ∑ k ∈ K, load a (v k) i = load a x i := by
        unfold load
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hsplit]
      have hfrac (i : Fin m) : ∑ k ∈ K, fraction a b (v k) i = fraction a b x i := by
        simp only [fraction]
        rw [← Finset.sum_div, hload]
      have hcol (j : Fin n) : ∑ k ∈ K, columnCharge a b (v k) j = columnCharge a b x j := by
        unfold columnCharge
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hfrac]
      have hcharge (u : Fin n → ℝ) : ∑ k ∈ K, charge a p b u (v k) = charge a p b u x := by
        unfold charge
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hcol]
      have hcard : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hK
      let bound := (∑ k ∈ K, gain k) + (colSparsity a : ℝ) * h a p b J S
      have hu_le {u : Fin n → ℝ} (hu : Feasible a b J S u) :
          objective p u ≤ (bound + (K.card : ℝ) * h a p b J S - objective p x) / (K.card : ℝ) := by
        have hs := Finset.sum_le_sum (s := K) fun k hk => augmentation_le hp hb hu (hv k hk) (hbdd _)
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hobj, Finset.sum_const, nsmul_eq_mul, hcharge] at hs
        have hg : (∑ k ∈ K, h a p b J (insert k S)) = (∑ k ∈ K, gain k) + (K.card : ℝ) * h a p b J S := by
          simp only [gain, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_add_cancel]
        have hc := charge_le hp hb hu hx
        have hc' := mul_le_mul_of_nonneg_left (objective_le_h (hbdd S) hu) (Nat.cast_nonneg (colSparsity a))
        apply (le_div_iff₀ hcard).mpr
        unfold bound
        linarith only [hs, hg, hc, hc']
      have hsup : h a p b J S ≤ (bound + (K.card : ℝ) * h a p b J S - objective p x) / (K.card : ℝ) := by
        apply csSup_le (values_nonempty hb S)
        rintro _ ⟨u, hu, rfl⟩
        exact hu_le hu
      have hf := (le_div_iff₀ hcard).mp hsup
      change objective p x ≤ bound
      linarith only [hf]
    · have hKe : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hK
      have hSe : S = ∅ := Finset.subset_empty.mp (hKe ▸ Finset.subset_union_left (s₂ := T))
      rw [hKe, hSe, he]
      simp

end CoverModular.Supplement.TheoremTwoProof

namespace CoverModular.Supplement.TheoremTwoProof

open Set

variable {U : Type*} [DecidableEq U] {m n : ℕ}
variable {a : Fin m → Fin n → ℕ} {p : Fin n → ℝ} {b : Fin m → ℝ} {J : U → Finset (Fin n)}

noncomputable def floorCapacities (b : Fin m → ℝ) : Fin m → ℝ := fun i => (⌊b i⌋ : ℝ)

theorem floor_nonneg (hb : ∀ i, 0 ≤ b i) (i : Fin m) : 0 ≤ floorCapacities b i := by
  change 0 ≤ (⌊b i⌋ : ℝ)
  exact_mod_cast (Int.floor_nonneg.mpr (hb i))

private theorem feasible_of_floor {S : Finset U} {x : Fin n → ℝ}
    (hx : Feasible a (floorCapacities b) J S x) : Feasible a b J S x :=
  ⟨fun i => (hx.1 i).trans (Int.floor_le _), hx.2⟩

theorem floor_bdd (hbdd : ∀ S : Finset U, BddAbove (objective p '' {x | Feasible a b J S x}))
    (S : Finset U) : BddAbove (objective p '' {x | Feasible a (floorCapacities b) J S x}) := by
  apply (hbdd S).mono
  rintro r ⟨x, hx, rfl⟩
  exact ⟨x, feasible_of_floor hx, rfl⟩

private theorem integral_feasible_floor {S : Finset U} {x : Fin n → ℝ}
    (hx : Feasible a b J S x) (hxZ : ∀ j, x j ∈ Set.range (Int.cast : ℤ → ℝ)) :
    Feasible a (floorCapacities b) J S x := by
  choose z hz using hxZ
  refine ⟨fun i => ?_, hx.2⟩
  have hc : ((∑ j, (a i j : ℤ) * z j : ℤ) : ℝ) = load a x i := by
    simp only [load, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hz]
  have hrow : load a x i ≤ b i := hx.1 i
  have hf : (∑ j, (a i j : ℤ) * z j : ℤ) ≤ ⌊b i⌋ := Int.le_floor.mpr (hc.trans_le hrow)
  change load a x i ≤ (⌊b i⌋ : ℝ)
  rw [← hc]
  exact_mod_cast hf

private theorem real_total_unimodular
    (hTU : (Matrix.of fun i j => (a i j : ℤ)).IsTotallyUnimodular) :
    (Matrix.of fun i j => (a i j : ℝ)).IsTotallyUnimodular := by
  intro k f g hf hg
  obtain ⟨s, hs⟩ := hTU k f g hf hg
  refine ⟨s, ?_⟩
  calc
    (s : ℝ) = (Int.castRingHom ℝ) (s : ℤ) := by cases s <;> simp
    _ = _ := by
      rw [hs, RingHom.map_det]
      congr 1

private theorem continuous_objective (c : Fin n → ℝ) : Continuous (objective c) := by
  unfold objective
  fun_prop

private theorem convex_sublevel (c : Fin n → ℝ) (C : ℝ) : Convex ℝ {x | objective c x ≤ C} := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ j : Fin n, c j • LinearMap.proj j
  have hf (x : Fin n → ℝ) : f x = objective c x := by
    simp [f, objective, LinearMap.sum_apply, smul_eq_mul]
  have he : {x | objective c x ≤ C} = f ⁻¹' Set.Iic C := by
    ext x
    simp [hf]
  rw [he]
  exact (convex_Iic C).linear_preimage f

/-- The integer value agrees with the continuous value at the rounded capacities. -/
theorem integer_eq_floor (hb : ∀ i, 0 ≤ b i)
    (hbdd : ∀ S : Finset U, BddAbove (objective p '' {x | Feasible a b J S x}))
    (hTU : (Matrix.of fun i j => (a i j : ℤ)).IsTotallyUnimodular) :
    hZ a p b J = h a p (floorCapacities b) J := by
  classical
  funext S
  have hint_bdd : BddAbove (objective p '' {x | Feasible a b J S x ∧ ∀ j, x j ∈ Set.range (Int.cast : ℤ → ℝ)}) := by
    apply (hbdd S).mono
    rintro r ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩
  apply le_antisymm
  · apply csSup_le
    · exact ⟨objective p (fun _ => 0), _, ⟨feasible_zero hb S, fun _ => ⟨0, by simp⟩⟩, rfl⟩
    · rintro r ⟨x, hx, rfl⟩
      exact objective_le_h (floor_bdd hbdd S) (integral_feasible_floor hx.1 hx.2)
  · apply csSup_le (values_nonempty (floor_nonneg hb) S)
    rintro r ⟨x, hx, rfl⟩
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => (a i j : ℝ)
    let P : Set (Fin n → ℝ) := {y | (∀ i, ∑ j, A i j * y j ≤ (⌊b i⌋ : ℝ)) ∧
      (∀ j, ((0 : ℤ) : ℝ) ≤ y j) ∧ (∀ j, y j ≤ (⌈x j⌉ : ℝ))}
    have hxP : x ∈ P := ⟨hx.1, fun j => by simpa using hx.2.2 j, fun j => Int.le_ceil (x j)⟩
    let B : Set (Fin n → ℝ) := Set.Icc 0 (fun j => (⌈x j⌉ : ℝ))
    let R : Fin m → Set (Fin n → ℝ) := fun i =>
      {y | objective (fun j => (a i j : ℝ)) y ≤ floorCapacities b i}
    have hP : P = (⋂ i, R i) ∩ B := by
      ext y
      simp [P, R, B, A, floorCapacities, objective, Pi.le_def]
    have hcompact : IsCompact P := by
      rw [hP, Set.inter_comm]
      exact isCompact_Icc.inter_right (isClosed_iInter fun i => isClosed_le (continuous_objective _) continuous_const)
    have hconvex : Convex ℝ P := by
      rw [hP]
      exact (convex_iInter fun i => convex_sublevel _ _).inter (convex_Icc _ _)
    have hpoints : P.extremePoints ℝ ⊆ {y | objective p y ≤ hZ a p b J S} := by
      intro y hy
      have ht : A.IsTotallyUnimodular := real_total_unimodular hTU
      have hZpoint := PochetWolsey.Decomposition.tu_box_integral A (fun i => ⌊b i⌋)
        (fun _ => 0) (fun j => ⌈x j⌉) ht ⟨x, hxP⟩ y hy
      have hyP : y ∈ P := hy.1
      obtain ⟨hyrows, hylo, hyhi⟩ := hyP
      have hy0 (j : Fin n) : 0 ≤ y j := by simpa using hylo j
      have hy_feasible : Feasible a (floorCapacities b) J S y := by
        refine ⟨hyrows, fun j hj => le_antisymm ?_ (hy0 j), hy0⟩
        simpa [hx.2.1 j hj] using hyhi j
      exact le_csSup hint_bdd ⟨y, ⟨feasible_of_floor hy_feasible,
        fun j => (hZpoint j).imp (fun _ hs => hs.symm)⟩, rfl⟩
    have hall : P ⊆ {y | objective p y ≤ hZ a p b J S} := by
      rw [← closure_convexHull_extremePoints hcompact hconvex]
      exact closure_minimal (convexHull_min hpoints (convex_sublevel _ _))
        (isClosed_le (continuous_objective _) continuous_const)
    exact hall hxP

end CoverModular.Supplement.TheoremTwoProof

open CoverModular CoverModular.Supplement CoverModular.Supplement.TheoremTwoProof

theorem solution {U : Type*} [DecidableEq U] {m n : ℕ} (a : Fin m → Fin n → ℕ)
    (p : Fin n → ℝ) (b : Fin m → ℝ) (J : U → Finset (Fin n)) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ i, 0 ≤ b i)
    (hbdd : ∀ A : Finset U, BddAbove (objective p '' {x | Feasible a b J A x})) :
    ((∀ A : Finset U, 0 ≤ h a p b J A) ∧
      (∀ A B : Finset U, A ⊆ B → h a p b J A ≤ h a p b J B) ∧
      (∀ S T : Finset U, h a p b J (S ∪ T) - (colSparsity a : ℝ) * h a p b J S ≤
        ∑ k ∈ T \ S, (h a p b J (insert k S) - h a p b J S)) ∧
      ((1 : ℝ) ≤ colSparsity a → IsCoverModular (colSparsity a : ℝ) (h a p b J))) ∧
    ((Matrix.of fun i j => (a i j : ℤ)).IsTotallyUnimodular →
      (∀ A : Finset U, 0 ≤ hZ a p b J A) ∧
      (∀ A B : Finset U, A ⊆ B → hZ a p b J A ≤ hZ a p b J B) ∧
      (∀ S T : Finset U, hZ a p b J (S ∪ T) - (colSparsity a : ℝ) * hZ a p b J S ≤
        ∑ k ∈ T \ S, (hZ a p b J (insert k S) - hZ a p b J S)) ∧
      ((1 : ℝ) ≤ colSparsity a → IsCoverModular (colSparsity a : ℝ) (hZ a p b J))) := by
  obtain ⟨hn, hm, hc⟩ := real_properties hp hb hbdd
  refine ⟨⟨hn, hm, hc, fun hγ => ⟨hγ, hc⟩⟩, ?_⟩
  intro hTU
  rw [integer_eq_floor hb hbdd hTU]
  obtain ⟨hzn, hzm, hzc⟩ := real_properties hp (floor_nonneg hb) (floor_bdd hbdd)
  exact ⟨hzn, hzm, hzc, fun hγ => ⟨hγ, hzc⟩⟩
