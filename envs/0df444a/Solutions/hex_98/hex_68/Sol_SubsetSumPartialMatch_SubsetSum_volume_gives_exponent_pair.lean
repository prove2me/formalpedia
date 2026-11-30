-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.volume_gives_exponent_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:06.453623+00:00
-- url     : https://prove2.me/submissions/e673ce3c-f315-49bd-9f2f-1042d2ba0fb7

import Theorems.hex_dd.hex_f1.Thm_SubsetSumPartialMatch_SubsetSum_weighted_degree_rebalancing
import Theorems.hex_a3.hex_03.Thm_SubsetSumPartialMatch_SubsetSum_balance_wildcards

open SubsetSumPartialMatch.SubsetSum

namespace CIRC36

lemma floor_half (n : ℕ) : ⌊(1 / 2 : ℝ) * n⌋₊ = n / 2 := by
  rw [show (1 / 2 : ℝ) * n = (n : ℝ) / ((2 : ℕ) : ℝ) by push_cast; ring]
  exact Nat.floor_div_eq_div n 2

lemma card_filter_lt (k m : ℕ) (h : m ≤ k) :
    (Finset.univ.filter fun i : Fin k => i.val < m).card = m := by
  have : (Finset.univ.filter fun i : Fin k => i.val < m).map Fin.valEmbedding = Finset.range m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

lemma pm_entry_ne_zero {n : ℕ} {x : BinStr n} {y : QueryStr n} (h : pmEntry x y ≠ 0) (i : Fin n) :
    y i = none ∨ y i = some (x i) := by
  unfold pmEntry at h
  have hi := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _)
  unfold P1 at hi
  rcases hy : y i with _ | b
  · left; rfl
  · right
    rw [hy] at hi
    by_cases hb : x i = b
    · rw [hb]
    · simp [hb] at hi

/-- A query with `n/2` specified zeros, matched by the all-zero string. -/
def y0 (k : ℕ) : PMCol k (1 / 2) :=
  ⟨fun i => if i.val < k / 2 then some false else none, by
    rw [floor_half]
    unfold specified
    have : (Finset.univ.filter fun i : Fin k =>
        (if i.val < k / 2 then some false else none) ≠ (none : Option Bool)) =
        Finset.univ.filter fun i : Fin k => i.val < k / 2 := by
      ext i; by_cases h : i.val < k / 2 <;> simp [h]
    rw [this, card_filter_lt k (k / 2) (Nat.div_le_self _ _)]⟩

lemma pm_y0 (k : ℕ) : pm k (1 / 2) (fun _ => false) (y0 k) = 1 := by
  unfold pm pmEntry y0
  apply Finset.prod_eq_one
  intro i _
  by_cases h : i.val < k / 2 <;> simp [h, P1]

lemma pm_ne_zero (k : ℕ) : pm k (1 / 2) ≠ 0 := by
  intro h
  have := pm_y0 k
  rw [h] at this
  simp at this

/-- Degrees of a color class are bounded by the degrees of the circuit. -/
lemma part_degLAt_le {I J Z : Type} (C : ColoredCircuit I J Z) (ζ : Z) (x : I) :
    (C.part ζ).degLAt x ≤ C.toLinCircuit.degLAt x := by
  classical
  unfold LinCircuit.degLAt
  apply Finset.card_le_card_of_injOn (fun e : (C.part ζ).Mid => (e.1 : C.Mid))
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he ⊢
    exact he
  · intro e _ f _ h; exact Subtype.ext h

lemma part_degRAt_le {I J Z : Type} (C : ColoredCircuit I J Z) (ζ : Z) (y : J) :
    (C.part ζ).degRAt y ≤ C.toLinCircuit.degRAt y := by
  classical
  unfold LinCircuit.degRAt
  apply Finset.card_le_card_of_injOn (fun e : (C.part ζ).Mid => (e.1 : C.Mid))
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he ⊢
    exact he
  · intro e _ f _ h; exact Subtype.ext h

lemma part_degL_le {I J Z : Type} [Fintype I] (C : ColoredCircuit I J Z) (ζ : Z) :
    (C.part ζ).degL ≤ C.toLinCircuit.degL :=
  Finset.sup_le fun x _ => (part_degLAt_le C ζ x).trans (Finset.le_sup (Finset.mem_univ x))

lemma part_degR_le {I J Z : Type} [Fintype J] (C : ColoredCircuit I J Z) (ζ : Z) :
    (C.part ζ).degR ≤ C.toLinCircuit.degR :=
  Finset.sup_le fun x _ => (part_degRAt_le C ζ x).trans (Finset.le_sup (Finset.mem_univ x))

/-- Volume of a single-colored circuit. -/
lemma volume_single_le {I J Z : Type} [Fintype I] [Fintype J] (C : ColoredCircuit I J Z) (z0 : Z)
    (hc : ∀ e, C.color e = z0) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    C.volume t ≤ (C.degL : ℝ) ^ t * (C.degR : ℝ) ^ (1 - t) := by
  classical
  have hsub : C.colors ⊆ {z0} := by
    intro ζ hζ
    simp only [ColoredCircuit.colors, Finset.mem_image] at hζ
    obtain ⟨e, _, rfl⟩ := hζ
    simp [hc]
  unfold ColoredCircuit.volume
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [Finset.sum_singleton]
  obtain ⟨h0, h1⟩ := ht
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by exact_mod_cast part_degL_le C z0) h0)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast part_degR_le C z0) (by linarith))
    (by positivity) (by positivity)

lemma degL_one {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] (R : Matrix I J ℤ) :
    (LinCircuit.mk I inferInstance (1 : Matrix I I ℤ) R).degL = 1 := by
  unfold LinCircuit.degL LinCircuit.degLAt
  have h : ∀ x : I, (Finset.univ.filter fun e : I => (1 : Matrix I I ℤ) x e ≠ 0).card = 1 := by
    intro x
    rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext e; simp [Matrix.one_apply, eq_comm]
  simp only [h]
  obtain ⟨x⟩ := ‹Nonempty I›
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Finset.le_sup (f := fun _ => 1) (Finset.mem_univ x))

lemma degR_one {I J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (L : Matrix I J ℤ) :
    (LinCircuit.mk J inferInstance L (1 : Matrix J J ℤ)).degR = 1 := by
  unfold LinCircuit.degR LinCircuit.degRAt
  have h : ∀ y : J, (Finset.univ.filter fun e : J => (1 : Matrix J J ℤ) e y ≠ 0).card = 1 := by
    intro y
    rw [Finset.card_eq_one]
    refine ⟨y, ?_⟩
    ext e; simp [Matrix.one_apply]
  simp only [h]
  obtain ⟨y⟩ := ‹Nonempty J›
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Finset.le_sup (f := fun _ => 1) (Finset.mem_univ y))

/-- A string matches at most `2^k` half-specified queries. -/
lemma rowcount (k : ℕ) (x : BinStr k) :
    (Finset.univ.filter fun y : PMCol k (1 / 2) => pm k (1 / 2) x y ≠ 0).card ≤ 2 ^ k := by
  classical
  have : (Finset.univ : Finset (Finset (Fin k))).card = 2 ^ k := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun y : PMCol k (1 / 2) => specified y.1)
  · intro _ _; simp
  · intro y hy y' hy' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy hy'
    apply Subtype.ext
    funext i
    have h1 := pm_entry_ne_zero hy i
    have h2 := pm_entry_ne_zero hy' i
    have hs : (i ∈ specified y.1) ↔ (i ∈ specified y'.1) := by rw [show specified y.1 = specified y'.1 from h]
    simp only [specified, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2]
    · exact absurd h1 (hs.2 (by rw [h2]; simp))
    · exact absurd h2 (hs.1 (by rw [h1]; simp))
    · rw [h1, h2]

/-- A half-specified query is matched by at most `2^{k/2}` strings. -/
lemma colcount (k : ℕ) (hk : Even k) (y : PMCol k (1 / 2)) :
    (Finset.univ.filter fun x : BinStr k => pm k (1 / 2) x y ≠ 0).card ≤ 2 ^ (k / 2) := by
  classical
  have hcard : Fintype.card {i : Fin k // i ∉ specified y.1} = k / 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, y.2, floor_half]
    obtain ⟨m, rfl⟩ := hk; omega
  have : (Finset.univ : Finset ({i : Fin k // i ∉ specified y.1} → Bool)).card = 2 ^ (k / 2) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard]
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun (x : BinStr k) (i : {i : Fin k // i ∉ specified y.1}) => x i.1)
  · intro _ _; simp
  · intro x hx x' hx' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hx'
    funext i
    by_cases hi : i ∈ specified y.1
    · have h1 := pm_entry_ne_zero hx i
      have h2 := pm_entry_ne_zero hx' i
      simp only [specified, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases h1 with h1 | h1
      · exact absurd h1 hi
      rcases h2 with h2 | h2
      · exact absurd h2 hi
      rw [h1] at h2; exact Option.some_injective _ h2
    · exact congrFun h ⟨i, hi⟩

lemma spec_snoc {n : ℕ} (f : QueryStr n) :
    (specified (Fin.snoc (α := fun _ => Option Bool) f (some false))).card =
      (specified f).card + 1 := by
  unfold specified
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Embedding of odd lengths: a circuit for `P_{n+1,1/2}` gives one for `P_{n,1/2}`, `n` odd. -/
lemma embed_odd (n : ℕ) (hn : Odd n) (C : LinCircuit (BinStr (n + 1)) (PMCol (n + 1) (1 / 2)))
    (hC : C.Computes (pm (n + 1) (1 / 2))) :
    ∃ C' : LinCircuit (BinStr n) (PMCol n (1 / 2)), C'.Computes (pm n (1 / 2)) ∧
      C'.degL ≤ C.degL ∧ C'.degR ≤ C.degR := by
  classical
  let px : BinStr n → BinStr (n + 1) := fun x => Fin.snoc (α := fun _ => Bool) x false
  have hspec : ∀ y : PMCol n (1 / 2),
      (specified (Fin.snoc (α := fun _ => Option Bool) y.1 (some false))).card =
        ⌊(1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ := by
    intro y
    rw [floor_half (n + 1), spec_snoc]
    have hy : (specified y.1).card = n / 2 := y.2.trans (floor_half n)
    rw [hy]
    obtain ⟨m, rfl⟩ := hn; omega
  let py : PMCol n (1 / 2) → PMCol (n + 1) (1 / 2) := fun y =>
    ⟨Fin.snoc (α := fun _ => Option Bool) y.1 (some false), hspec y⟩
  refine ⟨⟨C.Mid, inferInstance, Matrix.of fun x e => C.L (px x) e,
    Matrix.of fun e y => C.R e (py y)⟩, ?_, ?_, ?_⟩
  · unfold LinCircuit.Computes at hC ⊢
    ext x y
    have := congrFun (congrFun hC (px x)) (py y)
    simp only [Matrix.mul_apply, Matrix.of_apply] at this ⊢
    rw [this]
    unfold pm pmEntry
    rw [Fin.prod_univ_castSucc]
    simp [px, py, Fin.snoc_castSucc, Fin.snoc_last, P1]
  · unfold LinCircuit.degL
    exact Finset.sup_le fun x _ => Finset.le_sup (f := C.degLAt) (Finset.mem_univ (px x))
  · unfold LinCircuit.degR
    exact Finset.sup_le fun y _ => Finset.le_sup (f := C.degRAt) (Finset.mem_univ (py y))

lemma choose_le (k d : ℕ) : ((k * d).choose d : ℝ) ≤ (3 * k : ℝ) ^ d := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) d (k * d)
  have h2 := Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) d
  have h3 : Real.exp (d : ℝ) ≤ 3 ^ d := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) d
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  calc ((k * d).choose d : ℝ) ≤ ((k * d : ℕ) : ℝ) ^ d / d.factorial := h1
    _ = (k : ℝ) ^ d * ((d : ℝ) ^ d / d.factorial) := by push_cast; rw [mul_pow]; ring
    _ ≤ (k : ℝ) ^ d * 3 ^ d := by gcongr; exact h2.trans h3
    _ = (3 * k : ℝ) ^ d := by rw [mul_pow]; ring

lemma rpow_pow (x : ℝ) (d : ℕ) : ((2 : ℝ) ^ x) ^ d = (2 : ℝ) ^ (x * d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

end CIRC36

open CIRC36 in
theorem solution {Z : Type} (V : ℝ → ℝ)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V t)
    (err : ℕ → ℝ) (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hC : ∀ k : ℕ, 2 ≤ k → Even k →
      ∃ C : ColoredCircuit (BinStr k) (PMCol k (1 / 2)) Z,
        C.toLinCircuit.Computes (pm k (1 / 2)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, C.volume t ≤ (2 : ℝ) ^ ((V t + err k) * k))
    (l r : ℝ)
    (hlr : ∀ t ∈ Set.Icc (0 : ℝ) 1, min (V t) (min t ((1 - t) / 2)) ≤ t * l + (1 - t) * r) :
    (l, r) ∈ K (1 / 2) := by
  classical
  -- `l, r ≥ 0` from `τ = 1` and `τ = 0`.
  have hl : 0 ≤ l := by
    have h := hlr 1 ⟨by norm_num, le_rfl⟩
    have := hV 1 ⟨by norm_num, le_rfl⟩
    simp only [sub_self, zero_div, zero_mul, add_zero, one_mul] at h
    rw [min_eq_right (zero_le_one), min_eq_right this] at h
    exact h
  have hr : 0 ≤ r := by
    have h := hlr 0 ⟨le_rfl, by norm_num⟩
    have := hV 0 ⟨le_rfl, by norm_num⟩
    simp only [sub_zero, zero_mul, zero_add, one_mul] at h
    rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), min_eq_right this] at h
    exact h
  refine ⟨hl, hr, fun ε hε => ?_⟩
  set δ := ε / 8 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- Step A: choose `k`.
  have hA1 : ∀ᶠ k : ℕ in Filter.atTop, err k ≤ δ :=
    (herr.eventually (gt_mem_nhds hδ0)).mono fun _ h => h.le
  have hA2 : ∀ᶠ k : ℕ in Filter.atTop, (3 * k : ℝ) ≤ (2 : ℝ) ^ (δ * k) := by
    have hr1 : |(2 : ℝ) ^ (-δ)| < 1 := by
      rw [abs_of_pos (by positivity)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr1
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with k hk
    rw [pow_one, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hk
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (δ * k) := by positivity
    have : (2 : ℝ) ^ (-δ * k) * (2 : ℝ) ^ (δ * k) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have h1 := mul_lt_mul_of_pos_right hk hpos
    rw [mul_assoc, this] at h1
    linarith
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 (hA1.and hA2)
  set k := 2 * (K0 + 1) with hkdef
  have hk2 : 2 ≤ k := by omega
  have hke : Even k := ⟨K0 + 1, by omega⟩
  obtain ⟨hek, h3k⟩ := hK0 k (by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  -- Step B: the three circuits.
  obtain ⟨C1, hC1, hvol1⟩ := hC k hk2 hke
  have hz : ∃ z : Z, True := by
    have h := congrFun (congrFun hC1 (fun _ => false)) (y0 k)
    rw [pm_y0] at h
    simp only [Matrix.mul_apply] at h
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; norm_num)
    exact ⟨C1.color e, trivial⟩
  obtain ⟨z0, -⟩ := hz
  have : Nonempty (PMCol k (1 / 2)) := ⟨y0 k⟩
  let C2 : ColoredCircuit (BinStr k) (PMCol k (1 / 2)) Z :=
    { Mid := PMCol k (1 / 2), midFintype := inferInstance, L := pm k (1 / 2), R := 1,
      color := fun _ => z0 }
  let C3 : ColoredCircuit (BinStr k) (PMCol k (1 / 2)) Z :=
    { Mid := BinStr k, midFintype := inferInstance, L := 1, R := pm k (1 / 2),
      color := fun _ => z0 }
  have hC2 : C2.toLinCircuit.Computes (pm k (1 / 2)) := Matrix.mul_one _
  have hC3 : C3.toLinCircuit.Computes (pm k (1 / 2)) := Matrix.one_mul _
  have hC2R : C2.toLinCircuit.degR = 1 := degR_one (pm k (1 / 2))
  have hC3L : C3.toLinCircuit.degL = 1 := degL_one (pm k (1 / 2))
  have hC2L : (C2.toLinCircuit.degL : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Finset.sup_le fun x _ => rowcount k x
  have hC3R : (C3.toLinCircuit.degR : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
    have : (2 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ (k / 2) := by
      rw [← Real.rpow_natCast]; congr 1
      obtain ⟨m, hm⟩ := hke; rw [hm]; push_cast; rw [show (m + m) / 2 = m by omega]; ring
    rw [this]
    exact_mod_cast Finset.sup_le fun y _ => colcount k hke y
  let Cs : Fin 3 → ColoredCircuit (BinStr k) (PMCol k (1 / 2)) Z := ![C1, C2, C3]
  obtain ⟨g, hg, hE⟩ := weighted_degree_rebalancing Cs (pm k (1 / 2)) (pm_ne_zero k)
    (fun i => by fin_cases i <;> assumption)
    ⟨1, fun _ _ => rfl, hC2R⟩ ⟨2, fun _ _ => rfl, hC3L⟩
  -- volume bound `ρ(τ) ≤ 2^{(τ l + (1-τ) r + δ) k}`
  have hρ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (⨅ i, (Cs i).volume t) ≤ (2 : ℝ) ^ ((t * l + (1 - t) * r + δ) * k) := by
    intro t ht
    have hb : BddBelow (Set.range fun i => (Cs i).volume t) := (Set.finite_range _).bddBelow
    rcases min_le_iff.1 (hlr t ht) with h | h
    · refine (ciInf_le hb 0).trans ((hvol1 t ht).trans ?_)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) hkpos.le
    rcases min_le_iff.1 h with h | h
    · refine (ciInf_le hb 1).trans ((volume_single_le C2 z0 (fun _ => rfl) t ht).trans ?_)
      rw [hC2R, Nat.cast_one, Real.one_rpow, mul_one]
      calc (C2.toLinCircuit.degL : ℝ) ^ t ≤ ((2 : ℝ) ^ (k : ℝ)) ^ t :=
            Real.rpow_le_rpow (by positivity) hC2L ht.1
        _ = (2 : ℝ) ^ (t * k) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (by linarith) hkpos.le)
    · refine (ciInf_le hb 2).trans ((volume_single_le C3 z0 (fun _ => rfl) t ht).trans ?_)
      rw [hC3L, Nat.cast_one, Real.one_rpow, one_mul]
      calc (C3.toLinCircuit.degR : ℝ) ^ (1 - t) ≤ ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ (1 - t) :=
            Real.rpow_le_rpow (by positivity) hC3R (by linarith [ht.2])
        _ = (2 : ℝ) ^ ((1 - t) / 2 * k) := by
            rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (by linarith) hkpos.le)
  have hρ0 : ∀ t, 0 ≤ ⨅ i, (Cs i).volume t := by
    intro t
    apply le_ciInf
    intro i
    unfold ColoredCircuit.volume
    exact Finset.sum_nonneg fun _ _ => by positivity
  -- Step C: the `o(d)` term.
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.1 (hg.bound hδ0)
  -- Step D: even lengths.
  have heven : ∀ n : ℕ, Even n → 2 ≤ n → k * D ≤ n → (l + 3 * δ) * k ≤ δ * n →
      (r + 2 * δ) * k ≤ 2 * δ * n →
      ∃ C : LinCircuit (BinStr n) (PMCol n (1 / 2)), C.Computes (pm n (1 / 2)) ∧
        (C.degL : ℝ) ≤ (2 : ℝ) ^ ((l + 4 * δ) * n) ∧ (C.degR : ℝ) ≤ (2 : ℝ) ^ ((r + 4 * δ) * n) := by
    intro n hne hn2 hnD hn1 hn2'
    set d := ⌈(n : ℝ) / k⌉₊ with hd
    have hdge : (n : ℝ) / k ≤ d := Nat.le_ceil _
    have hdlt : (d : ℝ) < (n : ℝ) / k + 1 := Nat.ceil_lt_add_one (by positivity)
    have hkd1 : (n : ℝ) ≤ k * d := by rw [div_le_iff₀ hkpos] at hdge; linarith
    have hkd2 : (k : ℝ) * d ≤ n + k := by
      have := mul_lt_mul_of_pos_left hdlt hkpos
      rw [mul_add, mul_div_cancel₀ _ hkpos.ne', mul_one] at this; linarith
    have hdD : D ≤ d := by
      have : (D : ℝ) ≤ d := by
        have h1 : (k : ℝ) * D ≤ n := by exact_mod_cast hnD
        have h2 : (D : ℝ) ≤ (n : ℝ) / k := by rw [le_div_iff₀ hkpos]; linarith
        linarith
      exact_mod_cast this
    have hgd : g d ≤ δ * d := by
      have := hD d hdD
      simp only [Real.norm_eq_abs, Nat.abs_cast] at this
      exact (le_abs_self _).trans this
    set lam : ℝ := (2 : ℝ) ^ ((l - r) * (k * d)) with hlam
    have hlam0 : 0 < lam := by positivity
    obtain ⟨E, hEc, t, ht, hEb⟩ := hE d lam hlam0
    set Q : ℝ := (2 : ℝ) ^ (g d + (l + δ) * (k * d)) with hQ
    have hbound : (E.degL : ℝ) + lam * E.degR ≤ Q := by
      refine hEb.trans ?_
      have h1 : (⨅ i, (Cs i).volume t) ^ d ≤ (2 : ℝ) ^ ((t * l + (1 - t) * r + δ) * k * d) := by
        refine (pow_le_pow_left₀ (hρ0 t) (hρ t ht) d).trans (le_of_eq ?_)
        rw [rpow_pow]
      have h2 : lam ^ (1 - t) = (2 : ℝ) ^ ((l - r) * (k * d) * (1 - t)) := by
        rw [hlam, ← Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ g d * (⨅ i, (Cs i).volume t) ^ d * lam ^ (1 - t)
          ≤ (2 : ℝ) ^ g d * (2 : ℝ) ^ ((t * l + (1 - t) * r + δ) * k * d) * lam ^ (1 - t) := by
            gcongr
        _ = Q := by
            rw [h2, hQ, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
    have hEL : (E.degL : ℝ) ≤ Q := by
      have : 0 ≤ lam * E.degR := by positivity
      linarith
    have hER : (E.degR : ℝ) ≤ (2 : ℝ) ^ (g d + (r + δ) * (k * d)) := by
      have h1 : lam * E.degR ≤ Q := by
        have : (0 : ℝ) ≤ E.degL := by positivity
        linarith
      have h2 : (2 : ℝ) ^ (g d + (r + δ) * (k * d)) = Q / lam := by
        rw [hQ, hlam, ← Real.rpow_sub (by norm_num)]; congr 1; ring
      rw [h2, le_div_iff₀ hlam0]; linarith
    obtain ⟨Cn, hCn, hCnL, hCnR⟩ := balance_wildcards hk2 hn2 hke hne hd E hEc
    refine ⟨Cn, hCn, ?_, ?_⟩
    · have hch : (((k * d).choose d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (δ * (k * d)) := by
        refine (choose_le k d).trans ?_
        calc (3 * k : ℝ) ^ d ≤ ((2 : ℝ) ^ (δ * k)) ^ d := pow_le_pow_left₀ (by positivity) h3k d
          _ = _ := by rw [rpow_pow]; ring_nf
      calc (Cn.degL : ℝ) ≤ (((k * d).choose d : ℕ) : ℝ) * E.degL := by exact_mod_cast hCnL
        _ ≤ (2 : ℝ) ^ (δ * (k * d)) * Q := by gcongr
        _ = (2 : ℝ) ^ (δ * (k * d) + g d + (l + δ) * (k * d)) := by
            rw [hQ, ← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ (2 : ℝ) ^ ((l + 4 * δ) * n) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
            have : δ * d ≤ δ * (k * d) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd0 hk1) hδ0.le
            have h5 := mul_le_mul_of_nonneg_left hkd2 (by positivity : (0 : ℝ) ≤ l + 3 * δ)
            linarith
    · calc (Cn.degR : ℝ) ≤ E.degR := by exact_mod_cast hCnR
        _ ≤ (2 : ℝ) ^ (g d + (r + δ) * (k * d)) := hER
        _ ≤ (2 : ℝ) ^ ((r + 4 * δ) * n) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
            have : δ * d ≤ δ * (k * d) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd0 hk1) hδ0.le
            have h5 := mul_le_mul_of_nonneg_left hkd2 (by positivity : (0 : ℝ) ≤ r + 2 * δ)
            linarith
  -- thresholds
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, ((l + 3 * δ) * k / δ + (r + 2 * δ) * k / δ + (l + 4 * δ) / δ + (r + 4 * δ) / δ : ℝ)
      ≤ N1 := exists_nat_ge _
  refine ⟨N1 + k * D + 2, fun n hn => ?_⟩
  have hn' : (N1 : ℝ) + 1 ≤ n := by
    have : N1 + 1 ≤ n := by omega
    exact_mod_cast this
  have q1 : 0 ≤ (l + 3 * δ) * k / δ := by positivity
  have q2 : 0 ≤ (r + 2 * δ) * k / δ := by positivity
  have q3 : 0 ≤ (l + 4 * δ) / δ := by positivity
  have q4 : 0 ≤ (r + 4 * δ) / δ := by positivity
  have c1 : ∀ m : ℝ, (N1 : ℝ) ≤ m → (l + 3 * δ) * k ≤ δ * m := by
    intro m hm
    have : (l + 3 * δ) * k / δ ≤ m := by linarith
    rw [div_le_iff₀ hδ0] at this; linarith
  have c2 : ∀ m : ℝ, (N1 : ℝ) ≤ m → (r + 2 * δ) * k ≤ 2 * δ * m := by
    intro m hm
    have : (r + 2 * δ) * k / δ ≤ m := by linarith
    have h0 : 0 ≤ δ * m := mul_nonneg hδ0.le (le_trans (Nat.cast_nonneg _) hm)
    rw [div_le_iff₀ hδ0] at this; linarith
  rcases Nat.even_or_odd n with hne | hno
  · obtain ⟨C, hC', hL, hR⟩ := heven n hne (by omega) (by omega) (c1 n (by linarith))
      (c2 n (by linarith))
    refine ⟨C, hC', hL.trans ?_, hR.trans ?_⟩ <;>
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · have hne1 : Even (n + 1) := hno.add_one
    have hm : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
    obtain ⟨C, hC', hL, hR⟩ := heven (n + 1) hne1 (by omega) (by omega)
      (c1 _ (by rw [hm]; linarith)) (c2 _ (by rw [hm]; linarith))
    obtain ⟨C', hC'', hL', hR'⟩ := embed_odd n hno C hC'
    have hn4 : (l + 4 * δ) ≤ 4 * δ * n := by
      have : (l + 4 * δ) / δ ≤ n := by linarith
      have h0 : 0 ≤ δ * n := mul_nonneg hδ0.le (Nat.cast_nonneg n)
      rw [div_le_iff₀ hδ0] at this; linarith
    have hn4r : (r + 4 * δ) ≤ 4 * δ * n := by
      have : (r + 4 * δ) / δ ≤ n := by linarith
      have h0 : 0 ≤ δ * n := mul_nonneg hδ0.le (Nat.cast_nonneg n)
      rw [div_le_iff₀ hδ0] at this; linarith
    refine ⟨C', hC'', ?_, ?_⟩
    · calc (C'.degL : ℝ) ≤ C.degL := by exact_mod_cast hL'
        _ ≤ _ := hL
        _ ≤ _ := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [hm]; rw [hδ] at hn4 ⊢; linarith
    · calc (C'.degR : ℝ) ≤ C.degR := by exact_mod_cast hR'
        _ ≤ _ := hR
        _ ≤ _ := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [hm]; rw [hδ] at hn4r ⊢; linarith
