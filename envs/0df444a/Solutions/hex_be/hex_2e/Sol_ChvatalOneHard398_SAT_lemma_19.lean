-- Prove2me | solution 1 for ChvatalOneHard398.SAT.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:08:48.065252+00:00
-- url     : https://prove2.me/submissions/62f61594-8e05-4ad6-89cb-0bb59393be46

import Mathlib
import Definitions.hex_0b.hex_51.Def_ChvatalOneHard398_SAT_Functional
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT
open scoped BigOperators
theorem functionalExact_N (X : Functional) : (functionalExact X).N = X.dim := rfl
theorem forIn_id_append {α β : Type} (L : List α) (init : List β) (f : α → List β) :
    (forIn (m := Id) L init (fun a s => pure (ForInStep.yield (s ++ f a)))) = init ++ L.flatMap f := by
  induction L generalizing init with
  | nil => simp; rfl
  | cons a L ih => simp; rfl
theorem forIn_id_append' {α β : Type} (L : List α) (init : List β) (f : α → List β)
    (body : α → List β → Id (ForInStep (List β)))
    (h : ∀ a s, body a s = pure (ForInStep.yield (s ++ f a))) :
    forIn (m := Id) L init body = init ++ L.flatMap f := by
  rw [show body = fun a s => pure (ForInStep.yield (s ++ f a)) from funext fun a => funext fun s => h a s]
  exact forIn_id_append L init f
def auxRow (X : Functional) (j : ℕ) : Clause :=
  ((List.range (2 ^ X.gates[j]!.inputs.length)).map
    (fun v => (⟨X.base j + X.gates[j]!.outputs + v,true⟩ : Literal))).toFinset
def inRow (X : Functional) (j l : ℕ) : Clause :=
  ((⟨X.gates[j]!.inputs[l]!,false⟩ : Literal) ::
    (((List.range (2 ^ X.gates[j]!.inputs.length)).filter fun v => Nat.testBit v l).map
      fun v => (⟨X.base j + X.gates[j]!.outputs + v,true⟩ : Literal))).toFinset
def outRow (X : Functional) (j o : ℕ) : Clause :=
  ((⟨X.base j + o,false⟩ : Literal) ::
    (((List.range (2 ^ X.gates[j]!.inputs.length)).filter
      fun v => (X.gates[j]!.table[v]!).getD o false).map
      fun v => (⟨X.base j + X.gates[j]!.outputs + v,true⟩ : Literal))).toFinset
def gateRows (X : Functional) (j : ℕ) : List Clause :=
  [auxRow X j] ++ (List.range X.gates[j]!.inputs.length).map (inRow X j) ++
    (List.range X.gates[j]!.outputs).map (outRow X j)
theorem functionalExact_clauses (X : Functional) : (functionalExact X).clauses =
    X.choices.map (fun I => I.image (fun u => (⟨u,true⟩ : Literal))) ++
      (List.range X.gates.length).flatMap (gateRows X) ++
      X.fixings.map (fun ub => ({⟨ub.1,ub.2⟩} : Clause)) := by
  simp only [functionalExact, Id.run, bind_pure_comp, forIn_id_append]
  rw [forIn_id_append' _ _ (gateRows X)]
  · rfl
  · intro j s
    simp only [gateRows, auxRow, inRow, outRow, List.append_assoc, List.map_eq_flatMap]
    change Id.run _ = Id.run _
    simp only [Id.run_bind, Id.run_map, Id.run_pure]
    simp only [Id.run, List.append_assoc]
theorem base_succ (X : Functional) {j : ℕ} (hj : j < X.gates.length) :
    X.base (j+1) = X.base j + X.gates[j]!.size := by
  unfold Functional.base
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hj,
    getElem!_pos X.gates j hj]
  simp [Nat.add_assoc]
theorem base_le_dim (X : Functional) (j : ℕ) : X.base j ≤ X.dim := by
  unfold Functional.base Functional.dim
  have := List.sum_take_add_sum_drop (X.gates.map Gate.size) j
  rw [← List.map_take] at this
  omega
theorem base_length (X : Functional) : X.base X.gates.length = X.dim := by
  simp [Functional.base, Functional.dim]
theorem base_zero (X : Functional) : X.base 0 = X.free := by
  simp [Functional.base]
theorem toFinset_listRange (n : ℕ) : (List.range n).toFinset = Finset.range n := by
  ext; simp
theorem coord_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (u : ℕ) :
    0 ≤ coord x u ∧ coord x u ≤ 1 := by
  unfold coord; split_ifs <;> simp [hx]
theorem literalValue_pos {n : ℕ} (x : Fin n → ℝ) (u : ℕ) :
    literalValue x ⟨u,true⟩ = coord x u := by
  simp [literalValue, coord]
theorem literalValue_neg {n : ℕ} (x : Fin n → ℝ) {u : ℕ} (hu : u < n) :
    literalValue x ⟨u,false⟩ = 1 - coord x u := by
  simp [literalValue, coord, hu]
theorem sum_posLits {n : ℕ} (x : Fin n → ℝ) (c : ℕ) (L : List ℕ) :
    ∑ l ∈ (L.map fun v => (⟨c+v,true⟩ : Literal)).toFinset, literalValue x l =
      ∑ v ∈ L.toFinset, coord x (c+v) := by
  have hm : (L.map fun v => (⟨c+v,true⟩ : Literal)).toFinset =
      L.toFinset.image (fun v => (⟨c+v,true⟩ : Literal)) := by ext; simp
  rw [hm, Finset.sum_image]
  · simp [literalValue_pos]
  · intro a _ b _ h
    simp only [JohnsonApprox.Shared.Literal.mk.injEq] at h
    omega
theorem sum_negPosLits {n : ℕ} (x : Fin n → ℝ) (u c : ℕ) (hu : u < n) (L : List ℕ) :
    ∑ l ∈ ((⟨u,false⟩ : Literal) :: L.map fun v => (⟨c+v,true⟩ : Literal)).toFinset, literalValue x l =
      1 - coord x u + ∑ v ∈ L.toFinset, coord x (c+v) := by
  rw [List.toFinset_cons, Finset.sum_insert, sum_posLits, literalValue_neg x hu]
  simp
theorem gate_facts (X : Functional) (hX : X.Valid) {x : Fin X.dim → ℝ} (hx : x ∈ functionalPoly X)
    {j : ℕ} (hj : j < X.gates.length) :
    (∑ v ∈ Finset.range (2 ^ X.gates[j]!.inputs.length),
        coord x (X.base j + X.gates[j]!.outputs + v) = 1) ∧
    (∀ l < X.gates[j]!.inputs.length, coord x (X.gates[j]!.inputs[l]!) =
      ∑ v ∈ (Finset.range (2 ^ X.gates[j]!.inputs.length)).filter (fun v => Nat.testBit v l),
        coord x (X.base j + X.gates[j]!.outputs + v)) ∧
    (∀ o < X.gates[j]!.outputs, coord x (X.base j + o) =
      ∑ v ∈ (Finset.range (2 ^ X.gates[j]!.inputs.length)).filter
          (fun v => (X.gates[j]!.table[v]!).getD o false),
        coord x (X.base j + X.gates[j]!.outputs + v)) := by
  have hrow : ∀ T ∈ (functionalExact X).clauses, ∑ l ∈ T, literalValue x l = 1 := hx.2
  rw [functionalExact_clauses] at hrow
  have hmem : ∀ T ∈ gateRows X j, ∑ l ∈ T, literalValue x l = 1 := by
    intro T hT
    apply hrow
    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inr ⟨j, hj, hT⟩)
  have hb := base_succ X hj
  have hd := base_le_dim X (j+1)
  have hV := (hX.2.2.1 j hj).2.1
  refine ⟨?_, ?_, ?_⟩
  · have h := hmem (auxRow X j) (by simp [gateRows])
    rw [auxRow, sum_posLits, toFinset_listRange] at h
    exact h
  · intro l hl
    have h := hmem (inRow X j l)
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)))))
    have hin : X.gates[j]!.inputs[l]! < X.dim := by
      have : X.gates[j]!.inputs[l]! ∈ X.gates[j]!.inputs := by
        rw [getElem!_pos X.gates[j]!.inputs l hl]; exact List.getElem_mem hl
      have := hV _ this
      have := base_le_dim X j
      omega
    rw [inRow, sum_negPosLits x _ _ hin] at h
    simp only [List.toFinset_filter, toFinset_listRange] at h
    linarith
  · intro o ho
    have h := hmem (outRow X j o)
      (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨o, List.mem_range.2 ho, rfl⟩)))
    have hin : X.base j + o < X.dim := by
      have : X.base j + X.gates[j]!.outputs ≤ X.base (j+1) := by
        rw [hb, Gate.size, ← Nat.add_assoc]; exact Nat.le_add_right _ _
      omega
    rw [outRow, sum_negPosLits x _ _ hin] at h
    simp only [List.toFinset_filter, toFinset_listRange] at h
    linarith
theorem part_a (X : Functional) (hX : X.Valid) {j : ℕ} (hj : j < X.gates.length)
    (eta : (Fin (X.gates[j]!.inputs.length + X.gates[j]!.outputs) → ℝ) →ᵃ[ℝ] ℝ)
    (heta : ∀ v < 2 ^ X.gates[j]!.inputs.length, eta (gateVertex X.gates[j]! v) = 0)
    {x : Fin X.dim → ℝ} (hx : x ∈ functionalPoly X) : eta (gateCoordinates X j x) = 0 := by
  obtain ⟨h1, h2, h3⟩ := gate_facts X hX hx hj
  have hcomb : gateCoordinates X j x = ∑ v ∈ Finset.range (2 ^ X.gates[j]!.inputs.length),
      coord x (X.base j + X.gates[j]!.outputs + v) • gateVertex X.gates[j]! v := by
    funext i
    rw [Finset.sum_apply]
    refine Fin.addCases (fun i => ?_) (fun o => ?_) i
    · simp only [gateCoordinates, gateVertex, Fin.append_left, Pi.smul_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [h2 i i.2, Finset.sum_filter]
    · simp only [gateCoordinates, gateVertex, Fin.append_right, Pi.smul_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [h3 o o.2, Finset.sum_filter]
  have hdec : ∀ y, eta y = eta.linear y + eta 0 := fun y => by
    have := eta.map_vadd 0 y
    simpa using this
  have hlin : ∀ v ∈ Finset.range (2 ^ X.gates[j]!.inputs.length),
      eta.linear (gateVertex X.gates[j]! v) = - eta 0 := by
    intro v hv
    have := heta v (Finset.mem_range.1 hv)
    rw [hdec] at this
    linarith
  rw [hcomb, hdec, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun v hv => by rw [hlin v hv]), ← Finset.sum_mul, h1]
  ring
theorem gate_weights (X : Functional) (hX : X.Valid) {x : Fin X.dim → ℝ} (hx : x ∈ functionalPoly X)
    {j : ℕ} (hj : j < X.gates.length)
    (hin : ∀ l < X.gates[j]!.inputs.length,
      coord x (X.gates[j]!.inputs[l]!) = 0 ∨ coord x (X.gates[j]!.inputs[l]!) = 1) :
    ∀ v < 2 ^ X.gates[j]!.inputs.length, coord x (X.base j + X.gates[j]!.outputs + v) =
      if (∀ l < X.gates[j]!.inputs.length,
        Nat.testBit v l = decide (coord x (X.gates[j]!.inputs[l]!) = 1)) then 1 else 0 := by
  obtain ⟨h1, h2, _⟩ := gate_facts X hX hx hj
  have hnn : ∀ u, 0 ≤ coord x u := fun u => (coord_nonneg hx.1 u).1
  set k := X.gates[j]!.inputs.length with hk
  set a := X.base j + X.gates[j]!.outputs with ha
  have hA : ∀ v < 2 ^ k, ¬ (∀ l < k,
      Nat.testBit v l = decide (coord x (X.gates[j]!.inputs[l]!) = 1)) → coord x (a + v) = 0 := by
    intro v hv hM
    push Not at hM
    obtain ⟨l, hl, hne⟩ := hM
    rcases hin l hl with h0 | h1'
    · have hb : Nat.testBit v l = true := by
        rw [h0] at hne; simpa using hne
      have hs := h2 l hl
      rw [h0] at hs
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hnn (a + w))).1 hs.symm v
        (by simp [hv, hb])
      exact this
    · have hb : Nat.testBit v l = false := by
        rw [h1'] at hne; simpa using hne
      have hs := h2 l hl
      rw [h1'] at hs
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ k))
        (fun w => Nat.testBit w l = true) (fun w => coord x (a + w))
      have h0 : ∑ w ∈ (Finset.range (2 ^ k)).filter (fun w => ¬ Nat.testBit w l = true),
          coord x (a + w) = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hnn (a + w))).1 h0 v (by simp [hv, hb])
  intro v hv
  split_ifs with hM
  · have huniq : ∀ w ∈ Finset.range (2 ^ k), w ≠ v → coord x (a + w) = 0 := by
      intro w hw hwv
      apply hA w (Finset.mem_range.1 hw)
      intro hMw
      apply hwv
      apply Nat.eq_of_testBit_eq
      intro l
      by_cases hl : l < k
      · rw [hMw l hl, hM l hl]
      · have hw' : w < 2 ^ l := lt_of_lt_of_le (Finset.mem_range.1 hw)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hv' : v < 2 ^ l := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_lt_two_pow hw', Nat.testBit_lt_two_pow hv']
    rw [← h1, Finset.sum_eq_single v huniq (fun h => absurd (Finset.mem_range.2 hv) h)]
  · exact hA v hv hM
theorem int01 {r : ℝ} (h : ∃ z : ℤ, r = z) (h0 : 0 ≤ r) (h1 : r ≤ 1) : r = 0 ∨ r = 1 := by
  obtain ⟨z, rfl⟩ := h
  have : (0 : ℤ) ≤ z := by exact_mod_cast h0
  have : z ≤ 1 := by exact_mod_cast h1
  interval_cases z <;> simp
theorem induct (X : Functional) (hX : X.Valid) {x y : Fin X.dim → ℝ}
    (hx : x ∈ functionalPoly X) (hy : y ∈ functionalPoly X)
    (hfx : ∀ u < X.free, ∃ z : ℤ, coord x u = z) (hxy : ∀ u < X.free, coord y u = coord x u) :
    ∀ j ≤ X.gates.length, ∀ u < X.base j, (∃ z : ℤ, coord x u = z) ∧ coord y u = coord x u := by
  intro j
  induction j with
  | zero => intro _ u hu; rw [base_zero] at hu; exact ⟨hfx u hu, hxy u hu⟩
  | succ j ih =>
    intro hj u hu
    have hj' : j < X.gates.length := hj
    have IH := ih (by omega)
    have hV := (hX.2.2.1 j hj').2.1
    have hinx : ∀ l < X.gates[j]!.inputs.length,
        (∃ z : ℤ, coord x (X.gates[j]!.inputs[l]!) = z) ∧
          coord y (X.gates[j]!.inputs[l]!) = coord x (X.gates[j]!.inputs[l]!) := by
      intro l hl
      apply IH
      apply hV
      rw [getElem!_pos X.gates[j]!.inputs l hl]; exact List.getElem_mem hl
    have hin01x : ∀ l < X.gates[j]!.inputs.length,
        coord x (X.gates[j]!.inputs[l]!) = 0 ∨ coord x (X.gates[j]!.inputs[l]!) = 1 :=
      fun l hl => int01 (hinx l hl).1 (coord_nonneg hx.1 _).1 (coord_nonneg hx.1 _).2
    have hin01y : ∀ l < X.gates[j]!.inputs.length,
        coord y (X.gates[j]!.inputs[l]!) = 0 ∨ coord y (X.gates[j]!.inputs[l]!) = 1 :=
      fun l hl => by rw [(hinx l hl).2]; exact hin01x l hl
    have wx := gate_weights X hX hx hj' hin01x
    have wy := gate_weights X hX hy hj' hin01y
    have wxy : ∀ v < 2 ^ X.gates[j]!.inputs.length,
        coord y (X.base j + X.gates[j]!.outputs + v) = coord x (X.base j + X.gates[j]!.outputs + v) := by
      intro v hv
      rw [wx v hv, wy v hv]
      have : (∀ l < X.gates[j]!.inputs.length,
          Nat.testBit v l = decide (coord y (X.gates[j]!.inputs[l]!) = 1)) ↔
          (∀ l < X.gates[j]!.inputs.length,
          Nat.testBit v l = decide (coord x (X.gates[j]!.inputs[l]!) = 1)) := by
        constructor
        · intro h l hl; rw [h l hl, (hinx l hl).2]
        · intro h l hl; rw [h l hl, (hinx l hl).2]
      simp only [this]
    have hb := base_succ X hj'
    rw [hb, Gate.size] at hu
    by_cases h1 : u < X.base j
    · exact IH u h1
    by_cases h2 : u < X.base j + X.gates[j]!.outputs
    · obtain ⟨o, rfl⟩ : ∃ o, u = X.base j + o := ⟨u - X.base j, by omega⟩
      have ho : o < X.gates[j]!.outputs := by omega
      obtain ⟨_, _, f3x⟩ := gate_facts X hX hx hj'
      obtain ⟨_, _, f3y⟩ := gate_facts X hX hy hj'
      rw [f3x o ho, f3y o ho]
      constructor
      · rw [Finset.sum_congr rfl (fun v hv => wx v (Finset.mem_range.1 (Finset.mem_filter.1 hv).1)),
          Finset.sum_boole]
        exact ⟨_, by rfl⟩
      · exact Finset.sum_congr rfl (fun v hv => wxy v (Finset.mem_range.1 (Finset.mem_filter.1 hv).1))
    · obtain ⟨v, rfl⟩ : ∃ v, u = X.base j + X.gates[j]!.outputs + v :=
        ⟨u - (X.base j + X.gates[j]!.outputs), by omega⟩
      have hv : v < 2 ^ X.gates[j]!.inputs.length := by omega
      refine ⟨?_, wxy v hv⟩
      rw [wx v hv]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
theorem lemma19 (X : Functional) (hX : X.Valid) :
    (∀ j, j < X.gates.length →
      ∀ eta : (Fin (X.gates[j]!.inputs.length + X.gates[j]!.outputs) → ℝ) →ᵃ[ℝ] ℝ,
        (∀ v < 2 ^ X.gates[j]!.inputs.length, eta (gateVertex X.gates[j]! v) = 0) →
        ∀ x ∈ functionalPoly X, eta (gateCoordinates X j x) = 0) ∧
    (∀ x ∈ functionalPoly X,
      (∀ i : Fin X.free, ∃ z : ℤ, coord x i.val = z) →
      CombOpt.ChvatalRank.IsIntegralVector x ∧ ∀ y ∈ functionalPoly X,
        (∀ i : Fin X.free, coord y i.val = coord x i.val) → y = x) := by
  refine ⟨fun j hj eta heta x hx => part_a X hX hj eta heta hx, fun x hx hfree => ?_⟩
  have hfx : ∀ u < X.free, ∃ z : ℤ, coord x u = z := fun u hu => hfree ⟨u, hu⟩
  have key := fun (y : Fin X.dim → ℝ) (hy : y ∈ functionalPoly X)
      (hxy : ∀ u < X.free, coord y u = coord x u) (i : Fin X.dim) =>
    induct X hX hx hy hfx hxy X.gates.length le_rfl i.val (by rw [base_length]; exact i.2)
  have hcoord : ∀ {z : Fin X.dim → ℝ} (i : Fin X.dim), coord z i.val = z i := fun i => by
    simp [coord, i.2]
  refine ⟨fun i => ?_, fun y hy hxy => ?_⟩
  · obtain ⟨⟨z, hz⟩, _⟩ := key x hx (fun _ _ => rfl) i
    exact ⟨z, by rw [← hcoord (z := x) i]; exact hz⟩
  · funext i
    have := (key y hy (fun u hu => hxy ⟨u, hu⟩) i).2
    rwa [hcoord (z := y) i, hcoord (z := x) i] at this
end ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem solution (X : Functional) (hX : X.Valid) :
    (∀ j, j < X.gates.length →
      ∀ eta : (Fin (X.gates[j]!.inputs.length + X.gates[j]!.outputs) → ℝ) →ᵃ[ℝ] ℝ,
        (∀ v < 2 ^ X.gates[j]!.inputs.length, eta (gateVertex X.gates[j]! v) = 0) →
        ∀ x ∈ functionalPoly X, eta (gateCoordinates X j x) = 0) ∧
    (∀ x ∈ functionalPoly X,
      (∀ i : Fin X.free, ∃ z : ℤ, coord x i.val = z) →
      IsIntegralVector x ∧ ∀ y ∈ functionalPoly X,
        (∀ i : Fin X.free, coord y i.val = coord x i.val) → y = x) :=
  ChvatalOneHard398.SAT.L21.lemma19 X hX
