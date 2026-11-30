-- Prove2me | solution 1 for ChvatalOneHard398.SAT.lemma_20_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:35:50.668615+00:00
-- url     : https://prove2.me/submissions/c01d2bf3-0640-4442-affd-4f090a05fa0a

import Mathlib
import Definitions.hex_d3.hex_71.Def_ChvatalOneHard398_SAT_Residue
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
    simp only [gateRows, auxRow, inRow, outRow, List.append_assoc, List.flatMap_singleton', List.map_eq_flatMap]
    change Id.run _ = Id.run _
    simp only [Id.run_bind, Id.run_map, Id.run_pure, List.append_assoc]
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
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
open scoped BigOperators
theorem base_mono (X : Functional) {i j : ℕ} (h : i ≤ j) : X.base i ≤ X.base j := by
  unfold Functional.base
  have : ((X.gates.map Gate.size).take i).sum ≤ ((X.gates.map Gate.size).take j).sum := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.take_add, List.sum_append]; omega
  simpa [List.map_take] using Nat.add_le_add_left this X.free
theorem gate_end_le (X : Functional) {j : ℕ} (hj : j < X.gates.length) :
    X.base j + X.gates[j]!.size ≤ X.dim := by
  rw [← base_succ X hj]; exact base_le_dim X _
theorem outputIDs_lt (X : Functional) {v : ℕ} (hv : v ∈ X.outputIDs) : v < X.dim := by
  simp only [Functional.outputIDs, List.mem_flatMap, List.mem_range, List.mem_map] at hv
  obtain ⟨j, hj, o, ho, rfl⟩ := hv
  have := gate_end_le X hj
  simp only [Gate.size] at this
  have : 0 < 2 ^ X.gates[j]!.inputs.length := Nat.two_pow_pos _
  omega
def Ext (X Y : Functional) : Prop :=
  Y.free = X.free ∧ Y.choices = X.choices ∧ Y.gates.take X.gates.length = X.gates ∧
    Y.fixings.take X.fixings.length = X.fixings
theorem Ext.refl (X : Functional) : Ext X X := by simp [Ext]
theorem Ext.len_le {X Y : Functional} (h : Ext X Y) : X.gates.length ≤ Y.gates.length := by
  have := congrArg List.length h.2.2.1
  simp at this; omega
theorem Ext.flen_le {X Y : Functional} (h : Ext X Y) : X.fixings.length ≤ Y.fixings.length := by
  have := congrArg List.length h.2.2.2
  simp at this; omega
theorem Ext.trans {X Y Z : Functional} (h1 : Ext X Y) (h2 : Ext Y Z) : Ext X Z := by
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, ?_, ?_⟩
  · have := h1.len_le
    calc Z.gates.take X.gates.length = (Z.gates.take Y.gates.length).take X.gates.length := by
          rw [List.take_take, Nat.min_eq_left this]
      _ = X.gates := by rw [h2.2.2.1, h1.2.2.1]
  · have := h1.flen_le
    calc Z.fixings.take X.fixings.length = (Z.fixings.take Y.fixings.length).take X.fixings.length := by
          rw [List.take_take, Nat.min_eq_left this]
      _ = X.fixings := by rw [h2.2.2.2, h1.2.2.2]
theorem Ext.gate_eq {X Y : Functional} (h : Ext X Y) {j : ℕ} (hj : j < X.gates.length) :
    Y.gates[j]! = X.gates[j]! := by
  have hY : j < Y.gates.length := lt_of_lt_of_le hj h.len_le
  rw [getElem!_pos Y.gates j hY, getElem!_pos X.gates j hj]
  have e := h.2.2.1
  calc Y.gates[j] = (Y.gates.take X.gates.length)[j]'(by simp; omega) := by rw [List.getElem_take]
    _ = X.gates[j] := by simp only [e]
theorem Ext.base_eq {X Y : Functional} (h : Ext X Y) {j : ℕ} (hj : j ≤ X.gates.length) :
    Y.base j = X.base j := by
  unfold Functional.base
  rw [h.1, ← h.2.2.1, List.take_take, Nat.min_eq_left hj]
theorem Ext.dim_le {X Y : Functional} (h : Ext X Y) : X.dim ≤ Y.dim := by
  rw [← base_length X, ← h.base_eq le_rfl]; exact base_le_dim Y _
theorem Ext.gateRows_eq {X Y : Functional} (h : Ext X Y) {j : ℕ} (hj : j < X.gates.length) :
    gateRows Y j = gateRows X j := by
  have hin : inRow Y j = inRow X j := by
    funext l; simp only [inRow, h.gate_eq hj, h.base_eq hj.le]
  have hout : outRow Y j = outRow X j := by
    funext l; simp only [outRow, h.gate_eq hj, h.base_eq hj.le]
  simp only [gateRows, auxRow, hin, hout, h.gate_eq hj, h.base_eq hj.le]
theorem Ext.fix (X : Functional) (u : ℕ) (b : Bool) : Ext X (fixOutput X u b) := by
  simp [Ext, fixOutput]
theorem Ext.fixes (X : Functional) (L : List (ℕ × Bool)) :
    Ext X (L.foldl (fun Y ub => fixOutput Y ub.1 ub.2) X) := by
  induction L generalizing X with
  | nil => exact Ext.refl X
  | cons a L ih => exact (Ext.fix X a.1 a.2).trans (ih _)
theorem clauses_vars {X : Functional} (hX : X.Valid) :
    ∀ T ∈ (functionalExact X).clauses, ∀ l ∈ T, l.var < X.dim := by
  intro T hT l hl
  rw [functionalExact_clauses] at hT
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hT
  rcases hT with (⟨I, hI, rfl⟩ | ⟨j, hj, hT⟩) | ⟨ub, hub, rfl⟩
  · simp only [Finset.mem_image] at hl
    obtain ⟨v, hv, rfl⟩ := hl
    have := hX.1 I hI v hv
    have : X.free ≤ X.dim := by rw [← base_zero]; exact base_le_dim X 0
    simp; omega
  · have hend := gate_end_le X hj
    have hV := (hX.2.2.1 j hj).2.1
    have hb := base_le_dim X j
    simp only [Gate.size] at hend
    simp only [gateRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range, List.mem_singleton] at hT
    rcases hT with (rfl | ⟨l', hl', rfl⟩) | ⟨o, ho, rfl⟩
    · simp only [auxRow, List.mem_toFinset, List.mem_map, List.mem_range] at hl
      obtain ⟨v, hv, rfl⟩ := hl
      dsimp only; simp only [List.getElem!_eq_getElem?_getD] at *; omega
    · simp only [inRow, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_filter,
        List.mem_range] at hl
      rcases hl with rfl | ⟨v, ⟨hv, _⟩, rfl⟩
      · have : X.gates[j]!.inputs[l']! ∈ X.gates[j]!.inputs := by
          rw [getElem!_pos X.gates[j]!.inputs l' hl']; exact List.getElem_mem hl'
        have := hV _ this
        dsimp only; simp only [List.getElem!_eq_getElem?_getD] at *; omega
      · show X.base j + X.gates[j]!.outputs + v < X.dim; omega
    · simp only [outRow, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_filter,
        List.mem_range] at hl
      rcases hl with rfl | ⟨v, ⟨hv, _⟩, rfl⟩
      · have ho' : o < X.gates[j]!.outputs := ho
        have hpos := Nat.two_pow_pos (X.gates[j]!.inputs.length)
        show X.base j + o < X.dim; omega
      · show X.base j + X.gates[j]!.outputs + v < X.dim; omega
  · simp only [Finset.mem_singleton] at hl
    subst hl
    exact outputIDs_lt X (hX.2.2.2 ub hub)
theorem clauses_ext {X Y : Functional} (h : Ext X Y) :
    ∀ T ∈ (functionalExact X).clauses, T ∈ (functionalExact Y).clauses := by
  intro T hT
  rw [functionalExact_clauses] at hT ⊢
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hT ⊢
  rcases hT with (⟨I, hI, rfl⟩ | ⟨j, hj, hT⟩) | ⟨ub, hub, rfl⟩
  · exact Or.inl (Or.inl ⟨I, h.2.1 ▸ hI, rfl⟩)
  · exact Or.inl (Or.inr ⟨j, lt_of_lt_of_le hj h.len_le, (h.gateRows_eq hj).symm ▸ hT⟩)
  · refine Or.inr ⟨ub, ?_, rfl⟩
    rw [← h.2.2.2] at hub
    exact List.mem_of_mem_take hub
def res (n : ℕ) (y : ℕ → ℝ) : Fin n → ℝ := fun i => y i
theorem coord_res {n : ℕ} (y : ℕ → ℝ) {u : ℕ} (hu : u < n) : coord (res n y) u = y u := by
  simp [coord, res, hu]
theorem coord_lt {n : ℕ} (x : Fin n → ℝ) {u : ℕ} (hu : u < n) : coord x u = x ⟨u, hu⟩ := by
  simp [coord, hu]
theorem literalValue_res {m n : ℕ} (x : Fin n → ℝ) (hmn : m ≤ n) {l : Literal} (hl : l.var < m) :
    literalValue (res m (coord x)) l = literalValue x l := by
  have : l.var < n := lt_of_lt_of_le hl hmn
  simp [literalValue, hl, this, res, coord]
theorem mem_restrict {X Y : Functional} (hX : X.Valid) (h : Ext X Y) {x : Fin Y.dim → ℝ}
    (hx : x ∈ functionalPoly Y) : res X.dim (coord x) ∈ functionalPoly X := by
  refine ⟨fun i => ?_, fun T hT => ?_⟩
  · simp only [res]; exact coord_nonneg hx.1 _
  · have hT' := hx.2 T (clauses_ext h T hT)
    rw [← hT']
    exact Finset.sum_congr rfl (fun l hl => literalValue_res x h.dim_le (clauses_vars hX T hT l hl))
theorem integral_restrict {n : ℕ} {x : Fin n → ℝ} (hx : IsIntegralVector x) (m : ℕ) :
    IsIntegralVector (res m (coord x)) := by
  intro i
  simp only [res, coord]
  split_ifs with h
  · exact hx ⟨i, h⟩
  · exact ⟨0, by simp⟩
theorem ext_restrict {n m : ℕ} (x : Fin n → ℝ) (hmn : m ≤ n) : Extends x (res m (coord x)) := by
  intro i
  exact ⟨lt_of_lt_of_le i.2 hmn, by simp [res, coord, lt_of_lt_of_le i.2 hmn]⟩
theorem fix_clauses (X : Functional) (u : ℕ) (b : Bool) :
    (functionalExact (fixOutput X u b)).clauses = (functionalExact X).clauses ++ [{⟨u, b⟩}] := by
  rw [functionalExact_clauses, functionalExact_clauses,
    show gateRows (fixOutput X u b) = gateRows X from rfl]
  simp [fixOutput]
theorem mem_fix (X : Functional) (u : ℕ) (b : Bool) (hu : u < X.dim) (x : Fin X.dim → ℝ) :
    x ∈ functionalPoly (fixOutput X u b) ↔
      x ∈ functionalPoly X ∧ coord x u = if b then 1 else 0 := by
  have hval : literalValue x ⟨u, b⟩ = 1 ↔ coord x u = if b then 1 else 0 := by
    cases b
    · rw [literalValue_neg x hu]; simp only [Bool.false_eq_true, if_false]
      constructor <;> intro h <;> linarith
    · rw [literalValue_pos]; simp
  change x ∈ exactOne (functionalExact (fixOutput X u b)) ↔ x ∈ exactOne (functionalExact X) ∧ _
  simp only [exactOne, Set.mem_ofPred_eq]
  have hc := fix_clauses X u b
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun T hT => h2 T (by rw [hc]; simp [hT])⟩, ?_⟩
    have := h2 {⟨u, b⟩} (by rw [hc]; simp)
    rw [Finset.sum_singleton] at this
    exact hval.1 this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun T hT => ?_⟩
    rw [hc] at hT
    rcases List.mem_append.1 hT with hT | hT
    · exact h2 T hT
    · simp only [List.mem_singleton] at hT
      subst hT
      rw [Finset.sum_singleton]; exact hval.2 h3
theorem fix_valid {X : Functional} (hX : X.Valid) {u : ℕ} (hu : u ∈ X.outputIDs) (b : Bool) :
    (fixOutput X u b).Valid := by
  refine ⟨hX.1, hX.2.1, hX.2.2.1, fun ub hub => ?_⟩
  simp only [fixOutput, List.mem_append, List.mem_singleton] at hub
  rcases hub with hub | rfl
  · exact hX.2.2.2 ub hub
  · exact hu
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem forIn_list_id {α σ : Type} (L : List α) (init : σ) (f : σ → α → σ) :
    forIn (m := Id) L init (fun a s => pure (ForInStep.yield (f s a))) = L.foldl f init := by
  induction L generalizing init with
  | nil => rfl
  | cons a L ih => simp only [List.forIn_cons, List.foldl_cons]; exact ih (f init a)
theorem forIn_list_id' {α σ : Type} (L : List α) (init : σ) (body : α → σ → Id (ForInStep σ))
    (f : σ → α → σ) (h : ∀ a s, body a s = pure (ForInStep.yield (f s a))) :
    forIn (m := Id) L init body = L.foldl f init := by
  rw [show body = fun a s => pure (ForInStep.yield (f s a)) from funext fun a => funext fun s => h a s]
  exact forIn_list_id L init f
def fixAll (X : Functional) (L : List (ℕ × Bool)) : Functional :=
  L.foldl (fun Y ub => fixOutput Y ub.1 ub.2) X
theorem fixAll_dim (X : Functional) (L : List (ℕ × Bool)) : (fixAll X L).dim = X.dim := by
  induction L generalizing X with
  | nil => rfl
  | cons a L ih => exact ih (fixOutput X a.1 a.2)
theorem fixAll_gates (X : Functional) (L : List (ℕ × Bool)) : (fixAll X L).gates = X.gates := by
  induction L generalizing X with
  | nil => rfl
  | cons a L ih => exact ih (fixOutput X a.1 a.2)
theorem fixAll_free (X : Functional) (L : List (ℕ × Bool)) : (fixAll X L).free = X.free := by
  induction L generalizing X with
  | nil => rfl
  | cons a L ih => exact ih (fixOutput X a.1 a.2)
theorem fixAll_fixings (X : Functional) (L : List (ℕ × Bool)) :
    (fixAll X L).fixings = X.fixings ++ L := by
  induction L generalizing X with
  | nil => simp [fixAll]
  | cons a L ih => simp only [fixAll, List.foldl_cons] at ih ⊢; rw [ih]; simp [fixOutput]
theorem fixAll_choices (X : Functional) (L : List (ℕ × Bool)) : (fixAll X L).choices = X.choices := by
  induction L generalizing X with
  | nil => rfl
  | cons a L ih => exact ih (fixOutput X a.1 a.2)
theorem fixAll_outputIDs (X : Functional) (L : List (ℕ × Bool)) :
    (fixAll X L).outputIDs = X.outputIDs := by
  induction L generalizing X with
  | nil => rfl
  | cons a L ih => exact ih (fixOutput X a.1 a.2)
theorem Ext.fixAll (X : Functional) (L : List (ℕ × Bool)) : Ext X (fixAll X L) := Ext.fixes X L
theorem fixAll_valid {X : Functional} (hX : X.Valid) (L : List (ℕ × Bool))
    (hL : ∀ ub ∈ L, ub.1 ∈ X.outputIDs) : (fixAll X L).Valid := by
  induction L generalizing X with
  | nil => exact hX
  | cons a L ih =>
    exact ih (fix_valid hX (hL a (by simp)) a.2) (fun ub hub => hL ub (by simp [hub]))
def InP (X : Functional) (y : ℕ → ℝ) : Prop := res X.dim y ∈ functionalPoly X
theorem inP_fix (X : Functional) (u : ℕ) (b : Bool) (hu : u < X.dim) (y : ℕ → ℝ) :
    InP (fixOutput X u b) y ↔ InP X y ∧ y u = if b then 1 else 0 := by
  unfold InP
  have h := mem_fix X u b hu (res X.dim y)
  rw [coord_res y hu] at h
  exact h
theorem inP_fixAll (X : Functional) (L : List (ℕ × Bool)) (hL : ∀ ub ∈ L, ub.1 < X.dim)
    (y : ℕ → ℝ) :
    InP (fixAll X L) y ↔ InP X y ∧ ∀ ub ∈ L, y ub.1 = if ub.2 then 1 else 0 := by
  induction L generalizing X with
  | nil => simp [fixAll]
  | cons a L ih =>
    have := ih (fixOutput X a.1 a.2) (fun ub hub => hL ub (by simp [hub]))
    simp only [fixAll, List.foldl_cons] at this ⊢
    rw [this, inP_fix X a.1 a.2 (hL a (by simp))]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto
def choicesOf (a : Params) : List (Finset ℕ) :=
  (List.range a.m).flatMap fun i =>
    (List.range a.p.length).map fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset
def base0 (a : Params) : Functional := ⟨a.m * a.p.sum, choicesOf a, [], []⟩
def st2Step (a : Params) (s : Functional × List (List ℕ) × List IntLinear) (i : ℕ) :
    Functional × List (List ℕ) × List IntLinear :=
  let z := extendResidue s.1 (a.freeInputs i) a.freeWeights a.prod
  (fixAll z.model ((z.digits.drop a.h).map fun u => (u, false)), s.2.1 ++ [z.digits],
    s.2.2 ++ [z.quotient])
def st2 (a : Params) (n : ℕ) : Functional × List (List ℕ) × List IntLinear :=
  (List.range n).foldl (st2Step a) (base0 a, [], [])
theorem stageTwo_eq (a : Params) :
    residueStageTwo a = ⟨(st2 a a.m).1, (st2 a a.m).2.1, (st2 a a.m).2.2⟩ := by
  unfold residueStageTwo
  simp only [Id.run, forIn_list_id]
  rw [forIn_list_id' _ _ _ (st2Step a) (fun i s => by
    simp only [st2Step, fixAll, List.foldl_map]; rfl)]
  rfl
def insOf (a : Params) : List ℕ :=
  (List.range a.m).flatMap fun i => (List.range a.h).map fun l => ((residueStageTwo a).rho[i]!).getD l 0
def wtsOf (a : Params) (r : Fin a.r) : List ℕ :=
  (List.finRange a.m).flatMap fun i =>
    (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat
def st3Step (a : Params) (X : Functional) (r : Fin a.r) : Functional :=
  let w := extendResidue X (insOf a) (wtsOf a r) a.D
  fixAll w.model ((List.range w.digits.length).map fun l => (w.digits[l]!, Nat.testBit (a.d r).toNat l))
theorem system_eq (a : Params) :
    residueSystem a = ⟨(List.finRange a.r).foldl (st3Step a) (residueStageTwo a).model,
      (residueStageTwo a).rho, (residueStageTwo a).kappa⟩ := by
  unfold residueSystem
  simp only [Id.run, forIn_list_id]
  rw [forIn_list_id' _ _ _ (st3Step a) (fun r s => by
    simp only [st3Step, fixAll, List.foldl_map, insOf, wtsOf]; rfl)]
  rfl
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT
theorem forIn_range_id {σ : Type} (n : ℕ) (init : σ) (body : ℕ → σ → Id (ForInStep σ))
    (g : ℕ → σ → σ) (h : ∀ l s, body l s = pure (ForInStep.yield (g l s))) :
    forIn (List.range n) init body = (List.range n).foldl (fun s l => g l s) init := by
  rw [show body = fun l s => pure (ForInStep.yield (g l s)) from funext fun l => funext fun s => h l s]
  generalize List.range n = L
  induction L generalizing init with
  | nil => rfl
  | cons a L ih => simp only [List.forIn_cons, List.foldl_cons]; exact ih (g a init)
def carryAt (base zeroID l : ℕ) : ℕ := if l = 0 then zeroID else base + 10 * (l - 1) + 1
def digitGate (base : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (l : ℕ) : Gate :=
  ⟨[r.getD l zeroID, u, carryAt base zeroID l], 2, truthTable 3 (digitFunction subtract (Nat.testBit theta l))⟩
def arithGates (base : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (n : ℕ) : List Gate :=
  (List.range n).map (digitGate base r u theta zeroID subtract)
theorem dim_append (X : Functional) (G : List Gate) :
    ({X with gates := X.gates ++ G} : Functional).dim = X.dim + (G.map Gate.size).sum := by
  simp [Functional.dim, Nat.add_assoc]
theorem digitGate_size (base : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (l : ℕ) :
    (digitGate base r u theta zeroID subtract l).size = 10 := by
  simp [digitGate, Gate.size]
theorem arithGates_sizes (base : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (n : ℕ) :
    ((arithGates base r u theta zeroID subtract n).map Gate.size).sum = 10 * n := by
  simp [arithGates, digitGate_size, Function.comp_def, mul_comm]
theorem arith_fold (X : Functional) (r : List ℕ) (u theta zeroID : ℕ) (subtract : Bool) (n : ℕ) :
    (List.range n).foldl (fun (s : Functional × ℕ × List ℕ) l =>
      let z := pushGate s.1 [r.getD l zeroID, u, s.2.1] 2 (digitFunction subtract (theta.testBit l))
      (z.1, z.2[1]!, s.2.2 ++ [z.2[0]!])) (X, zeroID, []) =
    ({X with gates := X.gates ++ arithGates X.dim r u theta zeroID subtract n},
      carryAt X.dim zeroID n, (List.range n).map (fun l => X.dim + 10 * l)) := by
  induction n with
  | zero => simp [arithGates, carryAt]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, pushGate]
    have hd := dim_append X (arithGates X.dim r u theta zeroID subtract n)
    rw [arithGates_sizes] at hd
    simp only [arithGates] at hd
    simp only [hd, arithGates, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [digitGate, carryAt]
    · simp [hd, carryAt]
    · simp [hd]
theorem arithmetic_eq (X : Functional) (L : ℕ) (r : List ℕ) (u theta zeroID : ℕ)
    (subtract fixLast : Bool) :
    arithmetic X L r u theta zeroID subtract fixLast =
      ((if fixLast then fixOutput {X with gates := X.gates ++ arithGates X.dim r u theta zeroID subtract L}
          (carryAt X.dim zeroID L) false
        else {X with gates := X.gates ++ arithGates X.dim r u theta zeroID subtract L}),
       (List.range L).map (fun l => X.dim + 10 * l), carryAt X.dim zeroID L) := by
  unfold arithmetic
  simp only [Id.run]
  rw [forIn_range_id _ _ _ (fun l (s : Functional × ℕ × List ℕ) =>
      let z := pushGate s.1 [r.getD l zeroID, u, s.2.1] 2 (digitFunction subtract (theta.testBit l))
      (z.1, z.2[1]!, s.2.2 ++ [z.2[0]!])) (fun _ _ => rfl), arith_fold]
  cases fixLast <;> rfl
def tD (k L i : ℕ) : ℕ := k + 4 + i * (30 * L + 3)
def resAt (k L i : ℕ) : List ℕ :=
  if i = 0 then List.replicate L k else (List.range L).map (fun l => tD k L (i-1) + 20 * L + 3 + 10 * l)
def qGate (beta : ℕ) : Gate := ⟨[beta], 1, truthTable 1 (fun v => [!(v.getD 0 false)])⟩
def constGate (b : Bool) : Gate := ⟨[], 1, truthTable 0 (fun _ => [b])⟩
def tBlock (w : List ℕ) (K L i : ℕ) : List Gate :=
  let k := w.length
  arithGates (tD k L i) (resAt k L i) i (w[i]! % K) k false L ++
  arithGates (tD k L i + 10 * L) ((List.range L).map (fun l => tD k L i + 10 * l)) (k+2) K k true L ++
  [qGate (carryAt (tD k L i + 10 * L) k L)] ++
  arithGates (tD k L i + 20 * L + 3) ((List.range L).map (fun l => tD k L i + 10 * l))
    (tD k L i + 20 * L) K k true L
def tBlockFix (k L i : ℕ) : List (ℕ × Bool) :=
  [(carryAt (tD k L i) k L, false), (carryAt (tD k L i + 20 * L + 3) k L, false)]
def tBlockQ (w : List ℕ) (K L i : ℕ) : IntLinear :=
  [(i, ((w[i]! / K : ℕ) : ℤ)), (tD w.length L i + 20 * L, 1)]
def tState (w : List ℕ) (K L i : ℕ) : Functional × List ℕ × IntLinear :=
  (⟨w.length, [], [constGate false, constGate true] ++ (List.range i).flatMap (tBlock w K L),
     (List.range i).flatMap (tBlockFix w.length L)⟩,
   resAt w.length L i, (List.range i).flatMap (tBlockQ w K L))
theorem qGate_size (b : ℕ) : (qGate b).size = 3 := by simp [qGate, Gate.size]
theorem constGate_size (b : Bool) : (constGate b).size = 2 := by simp [constGate, Gate.size]
theorem tBlock_sizes (w : List ℕ) (K L i : ℕ) : ((tBlock w K L i).map Gate.size).sum = 30 * L + 3 := by
  simp only [tBlock, List.map_append, List.sum_append, arithGates_sizes, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, qGate_size]
  ring
theorem sum_flatMap' {α : Type} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]
theorem tState_dim (w : List ℕ) (K L i : ℕ) : (tState w K L i).1.dim = tD w.length L i := by
  simp only [tState, Functional.dim, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, constGate_size, List.map_flatMap, sum_flatMap', tBlock_sizes]
  simp [tD]
  ring
def tStep (w : List ℕ) (K L : ℕ) (i : ℕ) (s : Functional × List ℕ × IntLinear) :
    Functional × List ℕ × IntLinear :=
  let add := arithmetic s.1 L s.2.1 i (w[i]! % K) w.length false true
  let cmp := arithmetic add.1 L add.2.1 (w.length+2) K w.length true false
  let q := pushGate cmp.1 [cmp.2.2] 1 (fun v => [!(v.getD 0 false)])
  let sub := arithmetic q.1 L add.2.1 q.2[0]! K w.length true true
  (sub.1, sub.2.1, s.2.2 ++ [(i, ((w[i]!/K : ℕ) : ℤ)), (q.2[0]!, 1)])
theorem fext {Y : Functional} {a : ℕ} {b : List (Finset ℕ)} {c : List Gate} {d : List (ℕ × Bool)}
    (h1 : Y.free = a) (h2 : Y.choices = b) (h3 : Y.gates = c) (h4 : Y.fixings = d) : Y = ⟨a, b, c, d⟩ := by
  cases Y; simp_all
section arith
variable (X : Functional) (L : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (subtract fixLast : Bool)
theorem arith_free : (arithmetic X L r u theta zeroID subtract fixLast).1.free = X.free := by
  rw [arithmetic_eq]; cases fixLast <;> rfl
theorem arith_choices : (arithmetic X L r u theta zeroID subtract fixLast).1.choices = X.choices := by
  rw [arithmetic_eq]; cases fixLast <;> rfl
theorem arith_gates : (arithmetic X L r u theta zeroID subtract fixLast).1.gates =
    X.gates ++ arithGates X.dim r u theta zeroID subtract L := by
  rw [arithmetic_eq]; cases fixLast <;> rfl
theorem arith_fixings : (arithmetic X L r u theta zeroID subtract fixLast).1.fixings =
    X.fixings ++ (if fixLast then [(carryAt X.dim zeroID L, false)] else []) := by
  rw [arithmetic_eq]; cases fixLast <;> simp [fixOutput]
theorem arith_dim : (arithmetic X L r u theta zeroID subtract fixLast).1.dim = X.dim + 10 * L := by
  have : (arithmetic X L r u theta zeroID subtract fixLast).1.dim =
      ({X with gates := X.gates ++ arithGates X.dim r u theta zeroID subtract L} : Functional).dim := by
    rw [arithmetic_eq]; cases fixLast <;> rfl
  rw [this, dim_append, arithGates_sizes]
theorem arith_res : (arithmetic X L r u theta zeroID subtract fixLast).2.1 =
    (List.range L).map (fun l => X.dim + 10 * l) := by
  rw [arithmetic_eq]
theorem arith_carry : (arithmetic X L r u theta zeroID subtract fixLast).2.2 = carryAt X.dim zeroID L := by
  rw [arithmetic_eq]
end arith
section push
variable (X : Functional) (ins : List ℕ) (outs : ℕ) (f : List Bool → List Bool)
theorem push_free : (pushGate X ins outs f).1.free = X.free := rfl
theorem push_choices : (pushGate X ins outs f).1.choices = X.choices := rfl
theorem push_fixings : (pushGate X ins outs f).1.fixings = X.fixings := rfl
theorem push_gates : (pushGate X ins outs f).1.gates = X.gates ++ [⟨ins, outs, truthTable ins.length f⟩] := rfl
theorem push_dim : (pushGate X ins outs f).1.dim = X.dim + (outs + 2 ^ ins.length) := by
  simp [pushGate, Functional.dim, Gate.size, Nat.add_assoc]
theorem push_out : (pushGate X ins outs f).2 = (List.range outs).map (X.dim + ·) := rfl
end push
theorem tStep_eq (w : List ℕ) (K L i : ℕ) : tStep w K L i (tState w K L i) = tState w K L (i+1) := by
  have hd := tState_dim w K L i
  refine Prod.ext (fext ?_ ?_ ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only [tStep] <;>
  simp only [arith_free, arith_choices, arith_gates, arith_fixings, arith_dim, arith_res, arith_carry,
    push_free, push_choices, push_gates, push_fixings, push_dim, push_out, hd, if_true, if_false,
    Bool.false_eq_true]
  · rfl
  · rfl
  · simp [tState, tBlock, List.range_succ, qGate]
    simp only [show ∀ a : ℕ, a + 10 * L + 10 * L = a + 20 * L from fun a => by ring]
  · simp [tState, tBlockFix, List.range_succ]
    simp only [show ∀ a : ℕ, a + 10 * L + 10 * L = a + 20 * L from fun a => by ring]
  · simp [tState, resAt, tD]
    intros; ring
  · simp [tState, tBlockQ, List.range_succ]
    simp only [show ∀ a : ℕ, a + 10 * L + 10 * L = a + 20 * L from fun a => by ring]
theorem tFold (w : List ℕ) (K L n : ℕ) :
    (List.range n).foldl (fun s i => tStep w K L i s) (tState w K L 0) = tState w K L n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; exact tStep_eq w K L n
theorem residueTemplate_eq (w : List ℕ) (K : ℕ) :
    residueTemplate w K = ⟨(tState w K (residueBits K) w.length).1,
      (tState w K (residueBits K) w.length).2.1, (tState w K (residueBits K) w.length).2.2⟩ := by
  unfold residueTemplate
  simp only [Id.run]
  rw [forIn_range_id _ _ _ (tStep w K (residueBits K)) (fun _ _ => by
    simp [tStep, pushGate, Functional.dim]; rfl)]
  have h0 : ((pushGate (pushGate ⟨w.length, [], [], []⟩ [] 1 fun _ => [false]).1 [] 1 fun _ => [true]).1,
      List.replicate (residueBits K) (pushGate ⟨w.length, [], [], []⟩ [] 1 fun _ => [false]).2[0]!,
      ([] : IntLinear)) = tState w K (residueBits K) 0 := by
    simp [tState, pushGate, Functional.dim, resAt, constGate]
  rw [h0, tFold]; rfl
theorem renamed_sizes (G : List Gate) (f : ℕ → ℕ) :
    ((G.map fun g => {g with inputs := g.inputs.map f}).map Gate.size).sum = (G.map Gate.size).sum := by
  induction G with
  | nil => rfl
  | cons g G ih => simp only [List.map_cons, List.sum_cons, ih, Gate.size, List.length_map]
theorem template_dim (w : List ℕ) (K : ℕ) :
    w.length + (((residueTemplate w K).model.gates).map Gate.size).sum = tD w.length (residueBits K) w.length := by
  rw [residueTemplate_eq]
  exact tState_dim w K _ _
theorem extendResidue_dim (X0 : Functional) (u w : List ℕ) (K : ℕ) :
    (extendResidue X0 u w K).model.dim = X0.dim + (tD w.length (residueBits K) w.length - w.length) := by
  have h := template_dim w K
  simp only [extendResidue, Functional.dim, List.map_append, List.sum_append, renamed_sizes]
  omega
theorem extendResidue_extra' (X0 : Functional) (u weights : List ℕ) (K : ℕ)
    (hu : u.length = weights.length) (hlt : ∀ v ∈ u, v < X0.dim) :
    (∀ uz ∈ (extendResidue X0 u weights K).quotient,
        uz.1 < (extendResidue X0 u weights K).model.dim) ∧
    (extendResidue X0 u weights K).model.fixings.length = X0.fixings.length + 2 * weights.length ∧
    (extendResidue X0 u weights K).model.gates.length =
      X0.gates.length + 2 + weights.length * (3 * residueBits K + 1) := by
  have hdim := extendResidue_dim X0 u weights K
  refine ⟨?_, ?_, ?_⟩
  · intro uz huz
    rw [hdim]
    simp only [extendResidue, residueTemplate_eq, tState, List.mem_map, List.mem_flatMap,
      List.mem_range, tBlockQ, List.mem_cons, List.not_mem_nil, or_false] at huz
    obtain ⟨a, ⟨i, hi', hc⟩, rfl⟩ := huz
    rcases hc with rfl | rfl
    · simp only [hi', if_true]
      have : u.getD i 0 ∈ u := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have := hlt _ this
      omega
    · have h1 : ¬ (tD weights.length (residueBits K) i + 20 * residueBits K < weights.length) := by
        simp [tD]; omega
      simp only [h1, if_false]
      have : tD weights.length (residueBits K) i + 20 * residueBits K <
          tD weights.length (residueBits K) weights.length := by
        have : i + 1 ≤ weights.length := hi'
        simp only [tD]
        nlinarith
      omega
  · simp [extendResidue, residueTemplate_eq, tState, tBlockFix]
    ring
  · simp [extendResidue, residueTemplate_eq, tState, tBlock, arithGates]
    ring
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem tt_get (k : ℕ) (f : List Bool → List Bool) {v : ℕ} (hv : v < 2 ^ k) :
    (truthTable k f)[v]! = f (bits k v) := by
  unfold truthTable
  rw [getElem!_pos _ v (by simpa using hv)]
  simp
theorem digit_sem (X : Functional) (hX : X.Valid) {x : Fin X.dim → ℝ} (hx : x ∈ functionalPoly X)
    {j : ℕ} (hj : j < X.gates.length) {a b c : ℕ} {s θ : Bool}
    (hg : X.gates[j]! = ⟨[a, b, c], 2, truthTable 3 (digitFunction s θ)⟩) :
    (if s then coord x a - (if θ then coord x b else 0) - coord x c - coord x (X.base j) +
        2 * coord x (X.base j + 1)
     else coord x a + (if θ then coord x b else 0) + coord x c - coord x (X.base j) -
        2 * coord x (X.base j + 1)) = 0 := by
  obtain ⟨h1, h2, h3⟩ := gate_facts X hX hx hj
  rw [hg] at h1 h2 h3
  have e0 := h2 0 (by simp)
  have e1 := h2 1 (by simp)
  have e2 := h2 2 (by simp)
  have o0 := h3 0 (by simp)
  have o1 := h3 1 (by simp)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow] at h1 e0 e1 e2 o0 o1
  rw [Finset.sum_filter] at e0 e1 e2 o0 o1
  rw [Finset.sum_congr rfl (fun v hv => by rw [tt_get 3 _ (Finset.mem_range.1 hv)])] at o0 o1
  set A := fun v => coord x (X.base j + 2 + v) with hA
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 e0 e1 e2 o0 o1
  simp (config := {decide := true}) only [bits, digitFunction, List.range_succ, List.range_zero,
    List.map, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
    Bool.and_true, Bool.and_false, zero_add, ↓reduceIte, Nat.add_zero] at e0 e1 e2 o0 o1
  have g0 : ([a, b, c] : List ℕ)[0]! = a := rfl
  have g1 : ([a, b, c] : List ℕ)[1]! = b := rfl
  have g2 : ([a, b, c] : List ℕ)[2]! = c := rfl
  rw [g0] at e0; rw [g1] at e1; rw [g2] at e2
  cases s <;> cases θ <;> simp (config := {decide := true}) at o0 o1 ⊢ <;> linarith
theorem q_sem (X : Functional) (hX : X.Valid) {x : Fin X.dim → ℝ} (hx : x ∈ functionalPoly X)
    {j : ℕ} (hj : j < X.gates.length) {β : ℕ}
    (hg : X.gates[j]! = qGate β) : coord x (X.base j) = 1 - coord x β := by
  obtain ⟨h1, h2, h3⟩ := gate_facts X hX hx hj
  rw [show qGate β = ⟨[β], 1, truthTable 1 (fun v => [!(v.getD 0 false)])⟩ from rfl] at hg
  rw [hg] at h1 h2 h3
  have e0 := h2 0 (by simp)
  have o0 := h3 0 (by simp)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow] at h1 e0 o0
  rw [Finset.sum_filter] at e0 o0
  rw [Finset.sum_congr rfl (fun v hv => by rw [tt_get 1 _ (Finset.mem_range.1 hv)])] at o0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 e0 o0
  simp (config := {decide := true}) only [bits, List.range_succ, List.range_zero,
    List.map, List.nil_append, List.getD_cons_zero, zero_add, ↓reduceIte, Nat.add_zero] at e0 o0
  have g0 : ([β] : List ℕ)[0]! = β := rfl
  rw [g0] at e0
  simp (config := {decide := true}) at o0 e0
  linarith
theorem const_sem (X : Functional) (hX : X.Valid) {x : Fin X.dim → ℝ} (hx : x ∈ functionalPoly X)
    {j : ℕ} (hj : j < X.gates.length) {b : Bool}
    (hg : X.gates[j]! = constGate b) : coord x (X.base j) = if b then 1 else 0 := by
  obtain ⟨h1, -, h3⟩ := gate_facts X hX hx hj
  rw [show constGate b = ⟨[], 1, truthTable 0 (fun _ => [b])⟩ from rfl] at hg
  rw [hg] at h1 h3
  have o0 := h3 0 (by simp)
  simp only [List.length_nil, Nat.reducePow] at h1 o0
  rw [Finset.sum_filter] at o0
  rw [Finset.sum_congr rfl (fun v hv => by rw [tt_get 0 _ (Finset.mem_range.1 hv)])] at o0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1 o0
  cases b <;> simp at o0 ⊢ <;> linarith
theorem fix_sem (X : Functional) {x : Fin X.dim → ℝ} (hx : x ∈ functionalPoly X)
    {u : ℕ} {b : Bool} (hub : (u, b) ∈ X.fixings) : coord x u = if b then 1 else 0 := by
  have hT : ({⟨u, b⟩} : Clause) ∈ (functionalExact X).clauses := by
    rw [functionalExact_clauses]
    exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨(u, b), hub, rfl⟩))
  have h := hx.2 _ hT
  rw [Finset.sum_singleton] at h
  change @literalValue X.dim x _ = 1 at h
  by_cases hu : u < X.dim
  · rw [coord_lt x hu]
    cases b
    · rw [literalValue_neg x hu, coord_lt x hu] at h; simp; linarith
    · rw [literalValue_pos, coord_lt x hu] at h; simpa using h
  · exfalso
    have : literalValue x ⟨u, b⟩ = 0 := by
      unfold literalValue; rw [dif_neg (by exact hu)]
    rw [this] at h; norm_num at h
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
def cY (z b l : ℕ) : ℕ := if l = 0 then z else b + 10 * (l - 1) + 1
def digY (r uu c : ℕ) (s : Bool) (θ l : ℕ) : Gate :=
  ⟨[r, uu, c], 2, truthTable 3 (digitFunction s (Nat.testBit θ l))⟩
theorem bit_cast (θ n : ℕ) : (((θ / 2 ^ n % 2 : ℕ)) : ℝ) = if Nat.testBit θ n then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (θ / 2 ^ n) with h | h <;> (try simp [h])
theorem mod_succ_cast (θ n : ℕ) : ((θ % 2 ^ (n+1) : ℕ) : ℝ) =
    ((θ % 2 ^ n : ℕ) : ℝ) + 2 ^ n * (if Nat.testBit θ n then 1 else 0) := by
  rw [Nat.mod_pow_succ]; push_cast; rw [← bit_cast]
theorem arith_tel (X : Functional) (hX : X.Valid) {x : Fin X.dim → ℝ} (hx : x ∈ functionalPoly X)
    (J0 b z uu θ : ℕ) (r : ℕ → ℕ) (s : Bool) (n : ℕ)
    (hlen : J0 + n ≤ X.gates.length)
    (hg : ∀ l < n, X.gates[J0 + l]! = digY (r l) uu (cY z b l) s θ l)
    (hb : ∀ l < n, X.base (J0 + l) = b + 10 * l) :
    (if s then
      ((List.range n).map fun l => (2 : ℝ)^l * coord x (r l)).sum - ((θ % 2^n : ℕ) : ℝ) * coord x uu
        - coord x z =
      ((List.range n).map fun l => (2 : ℝ)^l * coord x (b + 10 * l)).sum - 2^n * coord x (cY z b n)
    else
      ((List.range n).map fun l => (2 : ℝ)^l * coord x (r l)).sum + ((θ % 2^n : ℕ) : ℝ) * coord x uu
        + coord x z =
      ((List.range n).map fun l => (2 : ℝ)^l * coord x (b + 10 * l)).sum + 2^n * coord x (cY z b n)) := by
  induction n with
  | zero => cases s <;> simp [cY, Nat.mod_one]
  | succ n ih =>
    have ih' := ih (by omega) (fun l hl => hg l (by omega)) (fun l hl => hb l (by omega))
    have hd := digit_sem X hX hx (j := J0 + n) (by omega) (hg n (by omega))
    rw [hb n (by omega)] at hd
    have hc : cY z b (n+1) = b + 10 * n + 1 := by simp [cY]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append, hc,
      mod_succ_cast]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    cases s <;> cases hθ : Nat.testBit θ n <;> simp only [hθ, Bool.false_eq_true, if_false, if_true] at hd ih' ⊢ <;>
      linear_combination ih' + (2:ℝ)^n * hd
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
def Bk (D0 L i : ℕ) : ℕ := D0 + 4 + i * (30 * L + 3)
def rhoY (D0 L i l : ℕ) : ℕ := if i = 0 then D0 else Bk D0 L (i-1) + 20 * L + 3 + 10 * l
def arithY (b z : ℕ) (r : ℕ → ℕ) (uu θ : ℕ) (s : Bool) (n : ℕ) : List Gate :=
  (List.range n).map fun l => digY (r l) uu (cY z b l) s θ l
def blockY (D0 L K : ℕ) (w u : List ℕ) (i : ℕ) : List Gate :=
  arithY (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false L ++
  arithY (Bk D0 L i + 10 * L) D0 (fun l => Bk D0 L i + 10 * l) (D0 + 2) K true L ++
  [qGate (cY D0 (Bk D0 L i + 10 * L) L)] ++
  arithY (Bk D0 L i + 20 * L + 3) D0 (fun l => Bk D0 L i + 10 * l) (Bk D0 L i + 20 * L) K true L
def fixY (D0 L i : ℕ) : List (ℕ × Bool) :=
  [(cY D0 (Bk D0 L i) L, false), (cY D0 (Bk D0 L i + 20 * L + 3) L, false)]
def quotY (D0 L K : ℕ) (w u : List ℕ) (i : ℕ) : IntLinear :=
  [(u[i]!, ((w[i]! / K : ℕ) : ℤ)), (Bk D0 L i + 20 * L, 1)]
def sig (D0 : ℕ) (u : List ℕ) (k j : ℕ) : ℕ := if j < k then u.getD j 0 else D0 + (j - k)
theorem extendResidue_unfold (X0 : Functional) (u w : List ℕ) (K : ℕ) :
    extendResidue X0 u w K =
      ⟨⟨X0.free, X0.choices, X0.gates ++ (residueTemplate w K).model.gates.map
          (fun g => {g with inputs := g.inputs.map (sig X0.dim u w.length)}),
        X0.fixings ++ (residueTemplate w K).model.fixings.map
          (fun ub => (sig X0.dim u w.length ub.1, ub.2))⟩,
       (residueTemplate w K).digits.map (sig X0.dim u w.length),
       (residueTemplate w K).quotient.map (fun uz => (sig X0.dim u w.length uz.1, uz.2))⟩ := rfl
theorem map_arith (σ : ℕ → ℕ) (base : ℕ) (r : List ℕ) (uu θ z : ℕ) (s : Bool) (n : ℕ) :
    (arithGates base r uu θ z s n).map (fun g => {g with inputs := g.inputs.map σ}) =
      (List.range n).map fun l => digY (σ (r.getD l z)) (σ uu) (σ (carryAt base z l)) s θ l := by
  simp only [arithGates, List.map_map]
  rfl
theorem sig_ge (D0 : ℕ) (u : List ℕ) {k j : ℕ} (h : k ≤ j) : sig D0 u k j = D0 + (j - k) := by
  simp [sig, show ¬ j < k by omega]
theorem sig_carry (D0 : ℕ) (u : List ℕ) {k base : ℕ} (h : k ≤ base) (l : ℕ) :
    sig D0 u k (carryAt base k l) = cY D0 (D0 + (base - k)) l := by
  unfold carryAt cY
  split_ifs with hl
  · rw [sig_ge _ _ le_rfl]; simp
  · rw [sig_ge _ _ (by omega)]; omega
theorem tD_sub (k L i : ℕ) : tD k L i - k = 4 + i * (30 * L + 3) := by simp [tD]; omega
theorem block_eq (D0 : ℕ) (u w : List ℕ) (K : ℕ) (hu : u.length = w.length) {i : ℕ} (hi : i < w.length) :
    (tBlock w K (residueBits K) i).map (fun g => {g with inputs := g.inputs.map (sig D0 u w.length)}) =
      blockY D0 (residueBits K) K w u i := by
  have hB : D0 + (tD w.length (residueBits K) i - w.length) = Bk D0 (residueBits K) i := by
    simp only [tD, Bk]; omega
  have hk : w.length ≤ tD w.length (residueBits K) i := by simp only [tD]; omega
  simp only [tBlock, List.map_append, map_arith, List.map_cons, List.map_nil, blockY, arithY]
  have hsu : sig D0 u w.length i = u[i]! := by
    simp only [sig, hi, if_true]; rw [List.getD_eq_getElem _ _ (by omega), getElem!_pos u i (by omega)]
  have hs2 : sig D0 u w.length (w.length + 2) = D0 + 2 := by rw [sig_ge _ _ (by omega)]; omega
  congr 1
  congr 1
  congr 1
  · apply List.map_congr_left
    intro l hl
    have hl := List.mem_range.1 hl
    rw [hsu, sig_carry _ _ hk, hB]
    congr 1
    unfold resAt rhoY
    split_ifs with h0
    · subst h0; simp [sig_ge]
    · rw [List.getD_eq_getElem _ _ (by simpa using hl)]
      simp only [List.getElem_map, List.getElem_range]
      rw [sig_ge _ _ (by simp only [tD]; omega)]
      simp only [tD, Bk]; omega
  · apply List.map_congr_left
    intro l hl
    have hl := List.mem_range.1 hl
    rw [hs2, sig_carry _ _ (by omega)]
    congr 1
    · rw [List.getD_eq_getElem _ _ (by simpa using hl)]
      simp only [List.getElem_map, List.getElem_range]
      rw [sig_ge _ _ (by omega)]; simp only [tD, Bk]; omega
    · simp only [tD, Bk]; congr 1; omega
  · simp only [qGate, List.map_cons, List.map_nil]
    rw [sig_carry _ _ (by omega), show D0 + (tD w.length (residueBits K) i + 10 * residueBits K - w.length)
      = Bk D0 (residueBits K) i + 10 * residueBits K by simp only [tD, Bk]; omega]
  · apply List.map_congr_left
    intro l hl
    have hl := List.mem_range.1 hl
    rw [sig_carry _ _ (by omega)]
    have hq : sig D0 u w.length (tD w.length (residueBits K) i + 20 * residueBits K) =
        Bk D0 (residueBits K) i + 20 * residueBits K := by
      rw [sig_ge _ _ (by omega)]; simp only [tD, Bk]; omega
    simp only [List.getElem!_cons_zero, hq]
    congr 1
    · rw [List.getD_eq_getElem _ _ (by simpa using hl)]
      simp only [List.getElem_map, List.getElem_range]
      rw [sig_ge _ _ (by omega)]; simp only [tD, Bk]; omega
    · simp only [tD, Bk]; congr 1; omega
theorem model_struct (X0 : Functional) (u w : List ℕ) (K : ℕ) (hu : u.length = w.length) :
    (extendResidue X0 u w K).model =
      ⟨X0.free, X0.choices, X0.gates ++ ([constGate false, constGate true] ++
          (List.range w.length).flatMap (blockY X0.dim (residueBits K) K w u)),
        X0.fixings ++ (List.range w.length).flatMap (fixY X0.dim (residueBits K))⟩ := by
  rw [extendResidue_unfold, residueTemplate_eq]
  simp only [tState, List.map_append, List.map_flatMap]
  congr 2
  · congr 1
    apply List.flatMap_congr
    intro i hi
    exact block_eq _ u w K hu (List.mem_range.1 hi)
  · apply List.flatMap_congr
    intro i hi
    have hk : w.length ≤ tD w.length (residueBits K) i := by simp only [tD]; omega
    simp only [tBlockFix, fixY, List.map_cons, List.map_nil]
    rw [sig_carry _ _ hk, sig_carry X0.dim u (show w.length ≤ tD w.length (residueBits K) i +
      20 * residueBits K + 3 by omega)]
    have e1 : X0.dim + (tD w.length (residueBits K) i - w.length) = Bk X0.dim (residueBits K) i := by
      simp only [tD, Bk]; omega
    have e2 : X0.dim + (tD w.length (residueBits K) i + 20 * residueBits K + 3 - w.length) =
        Bk X0.dim (residueBits K) i + 20 * residueBits K + 3 := by
      simp only [tD, Bk]; omega
    rw [e1, e2]
theorem digits_struct (X0 : Functional) (u w : List ℕ) (K : ℕ) (hk : 1 ≤ w.length) :
    (extendResidue X0 u w K).digits = (List.range (residueBits K)).map (rhoY X0.dim (residueBits K) w.length) := by
  rw [extendResidue_unfold, residueTemplate_eq]
  simp only [tState, resAt, show w.length ≠ 0 by omega, if_false, List.map_map]
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp, rhoY, show w.length ≠ 0 by omega, if_false]
  rw [sig_ge _ _ (by simp only [tD]; omega)]
  simp only [tD, Bk]; omega
theorem quot_struct (X0 : Functional) (u w : List ℕ) (K : ℕ) (hu : u.length = w.length) :
    (extendResidue X0 u w K).quotient = (List.range w.length).flatMap (quotY X0.dim (residueBits K) K w u) := by
  rw [extendResidue_unfold, residueTemplate_eq]
  simp only [tState, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  have hi := List.mem_range.1 hi
  simp only [tBlockQ, quotY, List.map_cons, List.map_nil]
  congr 2
  · simp only [sig, hi, if_true]; rw [List.getD_eq_getElem _ _ (by omega), getElem!_pos u i (by omega)]
  · rw [sig_ge X0.dim u (show w.length ≤ tD w.length (residueBits K) i + 20 * residueBits K by
      simp only [tD]; omega)]
    simp only [tD, Bk]; congr 1; omega
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
def sizes (G : List Gate) : ℕ := (G.map Gate.size).sum
theorem sizes_append (A B : List Gate) : sizes (A ++ B) = sizes A + sizes B := by
  simp [sizes]
theorem gR {α : Type} [Inhabited α] (A B : List α) (o : ℕ) : (A ++ B)[A.length + o]! = B[o]! := by
  by_cases h : o < B.length
  · rw [getElem!_pos (A ++ B) _ (by simp; omega), getElem!_pos B o h, List.getElem_append_right (by omega)]
    simp
  · rw [getElem!_neg (A ++ B) _ (by simp; omega), getElem!_neg B o h]
theorem gL {α : Type} [Inhabited α] (A B : List α) {o : ℕ} (h : o < A.length) : (A ++ B)[o]! = A[o]! := by
  rw [getElem!_pos (A ++ B) _ (by simp; omega), getElem!_pos A o h, List.getElem_append_left]
theorem tR {α : Type} (A B : List α) (o : ℕ) : (A ++ B).take (A.length + o) = A ++ B.take o := by
  rw [List.take_append, List.take_of_length_le (by omega)]; simp
theorem tL {α : Type} (A B : List α) {o : ℕ} (h : o ≤ A.length) : (A ++ B).take o = A.take o := by
  rw [List.take_append, show o - A.length = 0 by omega]; simp
theorem loc (Z : Functional) (P G S : List Gate) (hZ : Z.gates = P ++ G ++ S) {o : ℕ} (ho : o < G.length) :
    P.length + o < Z.gates.length ∧ Z.gates[P.length + o]! = G[o]! ∧
      Z.base (P.length + o) = Z.free + sizes P + sizes (G.take o) := by
  refine ⟨by rw [hZ]; simp; omega, by rw [hZ, List.append_assoc, gR, gL _ _ ho], ?_⟩
  unfold Functional.base
  rw [hZ, List.append_assoc, tR, tL _ _ (by omega)]
  simp [sizes, Nat.add_assoc]
theorem arithY_length (b z : ℕ) (r : ℕ → ℕ) (uu θ : ℕ) (s : Bool) (n : ℕ) :
    (arithY b z r uu θ s n).length = n := by simp [arithY]
theorem arithY_get (b z : ℕ) (r : ℕ → ℕ) (uu θ : ℕ) (s : Bool) {n l : ℕ} (hl : l < n) :
    (arithY b z r uu θ s n)[l]! = digY (r l) uu (cY z b l) s θ l := by
  rw [getElem!_pos _ l (by simp [arithY]; omega)]; simp [arithY]
theorem digY_size (r uu c : ℕ) (s : Bool) (θ l : ℕ) : (digY r uu c s θ l).size = 10 := by
  simp [digY, Gate.size]
theorem arithY_sizes (b z : ℕ) (r : ℕ → ℕ) (uu θ : ℕ) (s : Bool) {n l : ℕ} (hl : l ≤ n) :
    sizes ((arithY b z r uu θ s n).take l) = 10 * l := by
  unfold arithY sizes
  rw [← List.map_take, List.map_map, List.take_range, show min l n = l by omega]
  simp [Function.comp_def, digY_size, mul_comm]
theorem blockY_length (D0 L K : ℕ) (w u : List ℕ) (i : ℕ) : (blockY D0 L K w u i).length = 3 * L + 1 := by
  simp [blockY, arithY_length]; ring
theorem blockY_sizes (D0 L K : ℕ) (w u : List ℕ) (i : ℕ) : sizes (blockY D0 L K w u i) = 30 * L + 3 := by
  have h := fun b z r uu θ s => arithY_sizes b z r uu θ s (n := L) (l := L) le_rfl
  simp only [arithY_length, List.take_of_length_le, le_refl] at h
  simp only [blockY, sizes_append, h]
  simp [sizes, qGate, Gate.size]; ring
theorem flat_sizes (D0 L K : ℕ) (w u : List ℕ) (n : ℕ) :
    sizes ((List.range n).flatMap (blockY D0 L K w u)) = n * (30 * L + 3) := by
  induction n with
  | zero => simp [sizes]
  | succ n ih => rw [List.range_succ, List.flatMap_append, sizes_append, ih]; simp [blockY_sizes]; ring
theorem flat_length (D0 L K : ℕ) (w u : List ℕ) (n : ℕ) :
    ((List.range n).flatMap (blockY D0 L K w u)).length = n * (3 * L + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [blockY_length]; ring
def gatesY (X0 : Functional) (u w : List ℕ) (K : ℕ) : List Gate :=
  X0.gates ++ ([constGate false, constGate true] ++
    (List.range w.length).flatMap (blockY X0.dim (residueBits K) K w u))
theorem gatesY_split (X0 : Functional) (u w : List ℕ) (K : ℕ) {i : ℕ} (hi : i < w.length) :
    gatesY X0 u w K = (X0.gates ++ [constGate false, constGate true] ++
      (List.range i).flatMap (blockY X0.dim (residueBits K) K w u)) ++
      blockY X0.dim (residueBits K) K w u i ++
      ((List.range (w.length - (i+1))).map (i + 1 + ·)).flatMap (blockY X0.dim (residueBits K) K w u) := by
  unfold gatesY
  have : w.length = (i + 1) + (w.length - (i+1)) := by omega
  conv_lhs => rw [this, List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append]
  simp
theorem gatesY_length (X0 : Functional) (u w : List ℕ) (K : ℕ) :
    (gatesY X0 u w K).length = X0.gates.length + 2 + w.length * (3 * residueBits K + 1) := by
  have := flat_length X0.dim (residueBits K) K w u w.length
  simp only [gatesY, List.length_append, this, List.length_cons, List.length_nil]; ring
theorem dimX (X0 : Functional) : X0.free + sizes X0.gates = X0.dim := rfl
section blk
variable (D0 L K : ℕ) (w u : List ℕ) (i : ℕ)
theorem blk1 {l : ℕ} (hl : l < L) :
    (blockY D0 L K w u i)[l]! = digY (rhoY D0 L i l) u[i]! (cY D0 (Bk D0 L i) l) false (w[i]! % K) l ∧
    sizes ((blockY D0 L K w u i).take l) = 10 * l := by
  unfold blockY
  have h1 := arithY_length (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false L
  have h2 := arithY_length (Bk D0 L i + 10 * L) D0 (fun l => Bk D0 L i + 10 * l) (D0 + 2) K true L
  refine ⟨?_, ?_⟩
  · rw [gL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega), gL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega), gL _ _ (by omega),
      arithY_get _ _ _ _ _ _ hl]
  · rw [tL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega), tL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega), tL _ _ (by omega),
      arithY_sizes _ _ _ _ _ _ hl.le]
theorem blk2 {l : ℕ} (hl : l < L) :
    (blockY D0 L K w u i)[L + l]! =
      digY (Bk D0 L i + 10 * l) (D0 + 2) (cY D0 (Bk D0 L i + 10 * L) l) true K l ∧
    sizes ((blockY D0 L K w u i).take (L + l)) = 10 * L + 10 * l := by
  unfold blockY
  have h1 := arithY_length (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false L
  have h2 := arithY_length (Bk D0 L i + 10 * L) D0 (fun l => Bk D0 L i + 10 * l) (D0 + 2) K true L
  have h3 := arithY_sizes (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false (le_refl L)
  rw [List.take_of_length_le (by omega)] at h3
  refine ⟨?_, ?_⟩
  · rw [gL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega), gL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega)]
    conv_lhs => rw [show L + l = (arithY (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false L).length + l
      by rw [h1]]
    rw [gR, arithY_get _ _ _ _ _ _ hl]
  · rw [tL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega), tL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega)]
    conv_lhs => rw [show L + l = (arithY (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false L).length + l
      by rw [h1]]
    rw [tR, sizes_append, h3, arithY_sizes _ _ _ _ _ _ hl.le]
theorem blk3 :
    (blockY D0 L K w u i)[2 * L]! = qGate (cY D0 (Bk D0 L i + 10 * L) L) ∧
    sizes ((blockY D0 L K w u i).take (2 * L)) = 20 * L := by
  unfold blockY
  have h1 := arithY_length (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false L
  have h2 := arithY_length (Bk D0 L i + 10 * L) D0 (fun l => Bk D0 L i + 10 * l) (D0 + 2) K true L
  have h3 := arithY_sizes (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false (le_refl L)
  have h4 := arithY_sizes (Bk D0 L i + 10 * L) D0 (fun l => Bk D0 L i + 10 * l) (D0 + 2) K true (le_refl L)
  rw [List.take_of_length_le (by omega)] at h3 h4
  have hA : 2 * L = (arithY (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false L ++
      arithY (Bk D0 L i + 10 * L) D0 (fun l => Bk D0 L i + 10 * l) (D0 + 2) K true L).length + 0 := by
    simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega
  refine ⟨?_, ?_⟩
  · rw [gL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega), hA, gR]; rfl
  · rw [tL _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega), hA, tR]
    simp only [List.take_zero, List.append_nil, sizes_append, h3, h4]; ring
theorem blk4 {l : ℕ} (hl : l < L) :
    (blockY D0 L K w u i)[2 * L + 1 + l]! =
      digY (Bk D0 L i + 10 * l) (Bk D0 L i + 20 * L) (cY D0 (Bk D0 L i + 20 * L + 3) l) true K l ∧
    sizes ((blockY D0 L K w u i).take (2 * L + 1 + l)) = 20 * L + 3 + 10 * l := by
  unfold blockY
  have h1 := arithY_length (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false L
  have h2 := arithY_length (Bk D0 L i + 10 * L) D0 (fun l => Bk D0 L i + 10 * l) (D0 + 2) K true L
  have h3 := arithY_sizes (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false (le_refl L)
  have h4 := arithY_sizes (Bk D0 L i + 10 * L) D0 (fun l => Bk D0 L i + 10 * l) (D0 + 2) K true (le_refl L)
  rw [List.take_of_length_le (by omega)] at h3 h4
  have hA : 2 * L + 1 + l = (arithY (Bk D0 L i) D0 (rhoY D0 L i) u[i]! (w[i]! % K) false L ++
      arithY (Bk D0 L i + 10 * L) D0 (fun l => Bk D0 L i + 10 * l) (D0 + 2) K true L ++
      [qGate (cY D0 (Bk D0 L i + 10 * L) L)]).length + l := by
    simp only [List.length_append, List.length_cons, List.length_nil, h1, h2]; omega
  refine ⟨?_, ?_⟩
  · rw [hA, gR, arithY_get _ _ _ _ _ _ hl]
  · rw [hA, tR, sizes_append, sizes_append, sizes_append, h3, h4, arithY_sizes _ _ _ _ _ _ hl.le]
    simp [sizes, qGate, Gate.size]; ring
end blk
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
section locs
variable (X0 : Functional) (u w : List ℕ) (K : ℕ) (Z : Functional)
  (hZg : Z.gates = gatesY X0 u w K) (hZf : Z.free = X0.free)
include hZg hZf
theorem loc_const :
    X0.gates.length + 1 < Z.gates.length ∧
    Z.gates[X0.gates.length]! = constGate false ∧ Z.base X0.gates.length = X0.dim ∧
    Z.gates[X0.gates.length + 1]! = constGate true ∧ Z.base (X0.gates.length + 1) = X0.dim + 2 := by
  have hs : Z.gates = X0.gates ++ [constGate false, constGate true] ++
      (List.range w.length).flatMap (blockY X0.dim (residueBits K) K w u) := by
    rw [hZg]; simp [gatesY]
  obtain ⟨a0, b0, c0⟩ := loc Z _ _ _ hs (o := 0) (by simp)
  obtain ⟨a1, b1, c1⟩ := loc Z _ _ _ hs (o := 1) (by simp)
  simp only [Nat.add_zero] at a0 b0 c0
  refine ⟨a1, b0, ?_, b1, ?_⟩
  · rw [c0, hZf]; simp [sizes]; rfl
  · rw [c1, hZf]; simp [sizes, constGate, Gate.size]; rfl
def JJ (X0 : Functional) (L i : ℕ) : ℕ := X0.gates.length + 2 + i * (3 * L + 1)
theorem loc_block {i : ℕ} (hi : i < w.length) {o : ℕ} (ho : o < 3 * residueBits K + 1) :
    JJ X0 (residueBits K) i + o < Z.gates.length ∧
    Z.gates[JJ X0 (residueBits K) i + o]! = (blockY X0.dim (residueBits K) K w u i)[o]! ∧
    Z.base (JJ X0 (residueBits K) i + o) =
      Bk X0.dim (residueBits K) i + sizes ((blockY X0.dim (residueBits K) K w u i).take o) := by
  have hs := gatesY_split X0 u w K hi
  rw [← hZg] at hs
  obtain ⟨a, b, c⟩ := loc Z _ _ _ hs (o := o) (by rw [blockY_length]; exact ho)
  have hP : (X0.gates ++ [constGate false, constGate true] ++
      (List.range i).flatMap (blockY X0.dim (residueBits K) K w u)).length = JJ X0 (residueBits K) i := by
    simp only [List.length_append, List.length_cons, List.length_nil, flat_length, JJ]
  rw [hP] at a b c
  refine ⟨a, b, ?_⟩
  rw [c, hZf, sizes_append, sizes_append, flat_sizes]
  simp only [sizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, constGate, Gate.size, Bk]
  rw [← dimX X0]; simp [sizes]; ring
end locs
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem L_pos (K : ℕ) : 1 ≤ residueBits K := by unfold residueBits; omega
theorem Bk_succ (D0 L i : ℕ) : Bk D0 L (i+1) = Bk D0 L i + (30 * L + 3) := by simp only [Bk]; ring
section locs
variable (X0 : Functional) (u w : List ℕ) (K : ℕ) (Z : Functional)
  (hZg : Z.gates = gatesY X0 u w K) (hZf : Z.free = X0.free)
include hZg hZf
theorem locA {i : ℕ} (hi : i < w.length) {l : ℕ} (hl : l < residueBits K) :
    JJ X0 (residueBits K) i + l < Z.gates.length ∧
    Z.gates[JJ X0 (residueBits K) i + l]! = digY (rhoY X0.dim (residueBits K) i l) u[i]!
      (cY X0.dim (Bk X0.dim (residueBits K) i) l) false (w[i]! % K) l ∧
    Z.base (JJ X0 (residueBits K) i + l) = Bk X0.dim (residueBits K) i + 10 * l := by
  obtain ⟨a, b, c⟩ := loc_block X0 u w K Z hZg hZf hi (o := l) (by omega)
  obtain ⟨b1, c1⟩ := blk1 X0.dim (residueBits K) K w u i hl
  exact ⟨a, b.trans b1, by rw [c, c1]⟩
theorem locB {i : ℕ} (hi : i < w.length) {l : ℕ} (hl : l < residueBits K) :
    JJ X0 (residueBits K) i + (residueBits K + l) < Z.gates.length ∧
    Z.gates[JJ X0 (residueBits K) i + (residueBits K + l)]! =
      digY (Bk X0.dim (residueBits K) i + 10 * l) (X0.dim + 2)
        (cY X0.dim (Bk X0.dim (residueBits K) i + 10 * residueBits K) l) true K l ∧
    Z.base (JJ X0 (residueBits K) i + (residueBits K + l)) =
      Bk X0.dim (residueBits K) i + 10 * residueBits K + 10 * l := by
  obtain ⟨a, b, c⟩ := loc_block X0 u w K Z hZg hZf hi (o := residueBits K + l) (by omega)
  obtain ⟨b1, c1⟩ := blk2 X0.dim (residueBits K) K w u i hl
  exact ⟨a, b.trans b1, by rw [c, c1]; ring⟩
theorem locC {i : ℕ} (hi : i < w.length) :
    JJ X0 (residueBits K) i + 2 * residueBits K < Z.gates.length ∧
    Z.gates[JJ X0 (residueBits K) i + 2 * residueBits K]! =
      qGate (cY X0.dim (Bk X0.dim (residueBits K) i + 10 * residueBits K) (residueBits K)) ∧
    Z.base (JJ X0 (residueBits K) i + 2 * residueBits K) =
      Bk X0.dim (residueBits K) i + 20 * residueBits K := by
  obtain ⟨a, b, c⟩ := loc_block X0 u w K Z hZg hZf hi (o := 2 * residueBits K) (by omega)
  obtain ⟨b1, c1⟩ := blk3 X0.dim (residueBits K) K w u i
  exact ⟨a, b.trans b1, by rw [c, c1]⟩
theorem locD {i : ℕ} (hi : i < w.length) {l : ℕ} (hl : l < residueBits K) :
    JJ X0 (residueBits K) i + (2 * residueBits K + 1 + l) < Z.gates.length ∧
    Z.gates[JJ X0 (residueBits K) i + (2 * residueBits K + 1 + l)]! =
      digY (Bk X0.dim (residueBits K) i + 10 * l) (Bk X0.dim (residueBits K) i + 20 * residueBits K)
        (cY X0.dim (Bk X0.dim (residueBits K) i + 20 * residueBits K + 3) l) true K l ∧
    Z.base (JJ X0 (residueBits K) i + (2 * residueBits K + 1 + l)) =
      Bk X0.dim (residueBits K) i + 20 * residueBits K + 3 + 10 * l := by
  obtain ⟨a, b, c⟩ := loc_block X0 u w K Z hZg hZf hi (o := 2 * residueBits K + 1 + l) (by omega)
  obtain ⟨b1, c1⟩ := blk4 X0.dim (residueBits K) K w u i hl
  exact ⟨a, b.trans b1, by rw [c, c1]; ring⟩
theorem idx_cases {j : ℕ} (hj0 : X0.gates.length ≤ j) (hj : j < Z.gates.length) :
    j = X0.gates.length ∨ j = X0.gates.length + 1 ∨ ∃ i < w.length,
      (∃ l < residueBits K, j = JJ X0 (residueBits K) i + l) ∨
      (∃ l < residueBits K, j = JJ X0 (residueBits K) i + (residueBits K + l)) ∨
      j = JJ X0 (residueBits K) i + 2 * residueBits K ∨
      (∃ l < residueBits K, j = JJ X0 (residueBits K) i + (2 * residueBits K + 1 + l)) := by
  rw [hZg, gatesY_length] at hj
  rcases Nat.lt_or_ge j (X0.gates.length + 2) with h2 | h2
  · omega
  right; right
  set M := 3 * residueBits K + 1 with hM
  have hMp : 0 < M := by omega
  set t := j - (X0.gates.length + 2) with ht
  have htl : t < w.length * M := by omega
  refine ⟨t / M, (Nat.div_lt_iff_lt_mul hMp).2 htl, ?_⟩
  have hdm : t / M * M + t % M = t := Nat.div_add_mod' t M
  have hmo := Nat.mod_lt t hMp
  have hj' : j = JJ X0 (residueBits K) (t / M) + t % M := by
    simp only [JJ]; rw [← hM]; omega
  set o := t % M
  have hL := L_pos K
  rcases Nat.lt_or_ge o (residueBits K) with h | h
  · exact Or.inl ⟨o, h, hj'⟩
  rcases Nat.lt_or_ge o (2 * residueBits K) with h' | h'
  · exact Or.inr (Or.inl ⟨o - residueBits K, by omega, by rw [hj']; congr 1; omega⟩)
  rcases Nat.eq_or_lt_of_le h' with h'' | h''
  · exact Or.inr (Or.inr (Or.inl (by rw [hj', h''])))
  · exact Or.inr (Or.inr (Or.inr ⟨o - (2 * residueBits K + 1), by omega, by rw [hj']; congr 1; omega⟩))
end locs
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
def ZG (X0 : Functional) (u w : List ℕ) (K : ℕ) : Functional :=
  ⟨X0.free, X0.choices, gatesY X0 u w K, X0.fixings⟩
def fixAllY (X0 : Functional) (w : List ℕ) (K : ℕ) : List (ℕ × Bool) :=
  (List.range w.length).flatMap (fixY X0.dim (residueBits K))
def ZF (X0 : Functional) (u w : List ℕ) (K : ℕ) : Functional :=
  ⟨X0.free, X0.choices, gatesY X0 u w K, X0.fixings ++ fixAllY X0 w K⟩
theorem model_ZF (X0 : Functional) (u w : List ℕ) (K : ℕ) (hu : u.length = w.length) :
    (extendResidue X0 u w K).model = ZF X0 u w K := model_struct X0 u w K hu
theorem ZF_eq (X0 : Functional) (u w : List ℕ) (K : ℕ) : ZF X0 u w K = fixAll (ZG X0 u w K) (fixAllY X0 w K) := by
  symm
  apply fext
  · rw [fixAll_free]; rfl
  · rw [fixAll_choices]; rfl
  · rw [fixAll_gates]; rfl
  · rw [fixAll_fixings]; rfl
theorem ext_ZG (X0 : Functional) (u w : List ℕ) (K : ℕ) : Ext X0 (ZG X0 u w K) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [ZG, gatesY]
  · simp [ZG]
theorem ext_ZG_ZF (X0 : Functional) (u w : List ℕ) (K : ℕ) : Ext (ZG X0 u w K) (ZF X0 u w K) := by
  rw [ZF_eq]; exact Ext.fixAll _ _
def GCg (g : Gate) (b : ℕ) : Prop :=
  g.inputs.length ≤ 3 ∧ (∀ v ∈ g.inputs, v < b) ∧ g.table.length = 2 ^ g.inputs.length ∧
    ∀ row ∈ g.table, row.length = g.outputs
theorem gc_dig {r uu c b : ℕ} (s : Bool) (θ l : ℕ) (hr : r < b) (hu : uu < b) (hc : c < b) :
    GCg (digY r uu c s θ l) b := by
  refine ⟨by simp [digY], ?_, by simp [digY, truthTable], ?_⟩
  · intro v hv; simp [digY] at hv; rcases hv with rfl | rfl | rfl <;> assumption
  · intro row hrow
    simp only [digY, truthTable, List.mem_map, List.mem_range] at hrow
    obtain ⟨v, -, rfl⟩ := hrow
    simp [digitFunction, digY]
theorem gc_q {β b : ℕ} (h : β < b) : GCg (qGate β) b := by
  refine ⟨by simp [qGate], ?_, by simp [qGate, truthTable], ?_⟩
  · intro v hv; simp [qGate] at hv; rw [hv]; exact h
  · intro row hrow
    simp only [qGate, truthTable, List.mem_map, List.mem_range] at hrow
    obtain ⟨v, -, rfl⟩ := hrow
    simp [qGate]
theorem gc_const (c : Bool) (b : ℕ) : GCg (constGate c) b := by
  refine ⟨by simp [constGate], by simp [constGate], by simp [constGate, truthTable], ?_⟩
  intro row hrow
  simp only [constGate, truthTable, List.mem_map, List.mem_range] at hrow
  obtain ⟨v, -, rfl⟩ := hrow
  simp [constGate]
theorem outputIDs_ext {X Y : Functional} (h : Ext X Y) {v : ℕ} (hv : v ∈ X.outputIDs) : v ∈ Y.outputIDs := by
  simp only [Functional.outputIDs, List.mem_flatMap, List.mem_range, List.mem_map] at hv ⊢
  obtain ⟨j, hj, o, ho, rfl⟩ := hv
  exact ⟨j, lt_of_lt_of_le hj h.len_le, o, by rw [h.gate_eq hj]; exact ho, by rw [h.base_eq hj.le]⟩
theorem mem_outputIDs {Y : Functional} {j o : ℕ} (hj : j < Y.gates.length) (ho : o < Y.gates[j]!.outputs) :
    Y.base j + o ∈ Y.outputIDs := by
  simp only [Functional.outputIDs, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨j, hj, o, ho, rfl⟩
section valid
variable (X0 : Functional) (u w : List ℕ) (K : ℕ) (Z : Functional)
  (hZg : Z.gates = gatesY X0 u w K) (hZf : Z.free = X0.free)
include hZg hZf
theorem gc_new (hX0 : X0.Valid) (hu : u.length = w.length) (hlt : ∀ v ∈ u, v < X0.dim)
    {j : ℕ} (hj0 : X0.gates.length ≤ j) (hj : j < Z.gates.length) : GCg (Z.gates[j]!) (Z.base j) := by
  have hL := L_pos K
  rcases idx_cases X0 u w K Z hZg hZf hj0 hj with rfl | rfl | ⟨i, hi, hc⟩
  · obtain ⟨-, h1, -, -, -⟩ := loc_const X0 u w K Z hZg hZf
    rw [h1]; exact gc_const _ _
  · obtain ⟨-, -, -, h1, -⟩ := loc_const X0 u w K Z hZg hZf
    rw [h1]; exact gc_const _ _
  have hui : u[i]! < X0.dim := by
    apply hlt; rw [getElem!_pos u i (by omega)]; exact List.getElem_mem _
  have hB : X0.dim + 4 ≤ Bk X0.dim (residueBits K) i := by simp only [Bk]; omega
  rcases hc with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | rfl | ⟨l, hl, rfl⟩
  · obtain ⟨-, h1, h2⟩ := locA X0 u w K Z hZg hZf hi hl
    rw [h1, h2]
    refine gc_dig _ _ _ ?_ (by omega) ?_
    · unfold rhoY
      split_ifs with h0
      · omega
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [Bk_succ]; simp only [Nat.add_sub_cancel]; omega
    · unfold cY; split_ifs <;> omega
  · obtain ⟨-, h1, h2⟩ := locB X0 u w K Z hZg hZf hi hl
    rw [h1, h2]
    refine gc_dig _ _ _ (by omega) (by omega) ?_
    unfold cY; split_ifs <;> omega
  · obtain ⟨-, h1, h2⟩ := locC X0 u w K Z hZg hZf hi
    rw [h1, h2]
    refine gc_q ?_
    unfold cY; split_ifs <;> omega
  · obtain ⟨-, h1, h2⟩ := locD X0 u w K Z hZg hZf hi hl
    rw [h1, h2]
    refine gc_dig _ _ _ (by omega) (by omega) ?_
    unfold cY; split_ifs <;> omega
end valid
theorem valid_gen (X0 : Functional) (u w : List ℕ) (K : ℕ) (hX0 : X0.Valid) (hu : u.length = w.length)
    (hlt : ∀ v ∈ u, v < X0.dim) (Z : Functional) (hZg : Z.gates = gatesY X0 u w K) (hZf : Z.free = X0.free)
    (hZc : Z.choices = X0.choices) (hE : Ext X0 Z)
    (hfix : ∀ ub ∈ Z.fixings, ub.1 ∈ Z.outputIDs) : Z.Valid := by
  refine ⟨?_, ?_, ?_, hfix⟩
  · rw [hZc, hZf]; exact hX0.1
  · rw [hZc]; exact hX0.2.1
  · intro j hj
    rcases Nat.lt_or_ge j X0.gates.length with h | h
    · have := hX0.2.2.1 j h
      rw [hE.gate_eq h, hE.base_eq h.le]; exact this
    · exact gc_new X0 u w K Z hZg hZf hX0 hu hlt h hj
theorem ZG_valid (X0 : Functional) (u w : List ℕ) (K : ℕ) (hX0 : X0.Valid) (hu : u.length = w.length)
    (hlt : ∀ v ∈ u, v < X0.dim) : (ZG X0 u w K).Valid :=
  valid_gen X0 u w K hX0 hu hlt _ rfl rfl rfl (ext_ZG X0 u w K)
    (fun ub hub => outputIDs_ext (ext_ZG X0 u w K) (hX0.2.2.2 ub hub))
theorem fixAllY_out (X0 : Functional) (u w : List ℕ) (K : ℕ) :
    ∀ ub ∈ fixAllY X0 w K, ub.1 ∈ (ZG X0 u w K).outputIDs ∧ ub.2 = false := by
  intro ub hub
  simp only [fixAllY, List.mem_flatMap, List.mem_range, fixY, List.mem_cons, List.not_mem_nil,
    or_false] at hub
  obtain ⟨i, hi, hc⟩ := hub
  have hL := L_pos K
  have hZg : (ZG X0 u w K).gates = gatesY X0 u w K := rfl
  have hZf : (ZG X0 u w K).free = X0.free := rfl
  rcases hc with rfl | rfl
  · obtain ⟨a, b, c⟩ := locA X0 u w K _ hZg hZf hi (l := residueBits K - 1) (by omega)
    refine ⟨?_, rfl⟩
    have := mem_outputIDs a (o := 1) (by rw [b]; simp [digY])
    rw [c] at this
    convert this using 1
    simp only [cY]; split_ifs <;> omega
  · obtain ⟨a, b, c⟩ := locD X0 u w K _ hZg hZf hi (l := residueBits K - 1) (by omega)
    refine ⟨?_, rfl⟩
    have := mem_outputIDs a (o := 1) (by rw [b]; simp [digY])
    rw [c] at this
    convert this using 1
    simp only [cY]; split_ifs <;> omega
theorem ZF_valid (X0 : Functional) (u w : List ℕ) (K : ℕ) (hX0 : X0.Valid) (hu : u.length = w.length)
    (hlt : ∀ v ∈ u, v < X0.dim) : (ZF X0 u w K).Valid := by
  rw [ZF_eq]
  exact fixAll_valid (ZG_valid X0 u w K hX0 hu hlt) _ (fun ub hub => (fixAllY_out X0 u w K ub hub).1)
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem two_K_le (K : ℕ) (hK : 1 ≤ K) : 2 * K ≤ 2 ^ residueBits K := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 * K - 1)
  unfold residueBits; omega
noncomputable def Rv {n : ℕ} (x : Fin n → ℝ) (D0 L i : ℕ) : ℝ :=
  ((List.range L).map fun l => (2 : ℝ)^l * coord x (rhoY D0 L i l)).sum
section sem
variable (X0 : Functional) (u w : List ℕ) (K : ℕ) (Z : Functional)
  (hZg : Z.gates = gatesY X0 u w K) (hZf : Z.free = X0.free) (hZv : Z.Valid)
  {x : Fin Z.dim → ℝ} (hx : x ∈ functionalPoly Z)
include hZg hZf hZv hx
theorem const_vals : coord x X0.dim = 0 ∧ coord x (X0.dim + 2) = 1 := by
  obtain ⟨hl, h1, h2, h3, h4⟩ := loc_const X0 u w K Z hZg hZf
  have a := const_sem Z hZv hx (by omega) h1
  have b := const_sem Z hZv hx hl h3
  rw [h2] at a; rw [h4] at b
  exact ⟨by simpa using a, by simpa using b⟩
theorem sem_add {i : ℕ} (hi : i < w.length) (hK : 1 ≤ K) :
    Rv x X0.dim (residueBits K) i + ((w[i]! % K : ℕ) : ℝ) * coord x u[i]! =
      ((List.range (residueBits K)).map fun l =>
        (2 : ℝ)^l * coord x (Bk X0.dim (residueBits K) i + 10 * l)).sum +
      2 ^ residueBits K * coord x (cY X0.dim (Bk X0.dim (residueBits K) i) (residueBits K)) := by
  have hL := L_pos K
  have h := arith_tel Z hZv hx (JJ X0 (residueBits K) i) (Bk X0.dim (residueBits K) i) X0.dim u[i]! (w[i]! % K)
    (rhoY X0.dim (residueBits K) i) false (residueBits K)
    (by have := (locA X0 u w K Z hZg hZf hi (l := residueBits K - 1) (by omega)).1; omega)
    (fun l hl => (locA X0 u w K Z hZg hZf hi hl).2.1) (fun l hl => (locA X0 u w K Z hZg hZf hi hl).2.2)
  have hmod : w[i]! % K % 2 ^ residueBits K = w[i]! % K :=
    Nat.mod_eq_of_lt (by have := Nat.mod_lt w[i]! (show 0 < K by omega); have := two_K_le K hK; omega)
  rw [hmod, (const_vals X0 u w K Z hZg hZf hZv hx).1] at h
  simp only [Bool.false_eq_true, if_false, add_zero] at h
  exact h
theorem sem_sub {i : ℕ} (hi : i < w.length) (hK : 1 ≤ K) :
    ((List.range (residueBits K)).map fun l =>
        (2 : ℝ)^l * coord x (Bk X0.dim (residueBits K) i + 10 * l)).sum -
      (K : ℝ) * coord x (Bk X0.dim (residueBits K) i + 20 * residueBits K) =
    Rv x X0.dim (residueBits K) (i+1) -
      2 ^ residueBits K * coord x (cY X0.dim (Bk X0.dim (residueBits K) i + 20 * residueBits K + 3)
        (residueBits K)) := by
  have hL := L_pos K
  have h := arith_tel Z hZv hx (JJ X0 (residueBits K) i + (2 * residueBits K + 1))
    (Bk X0.dim (residueBits K) i + 20 * residueBits K + 3) X0.dim
    (Bk X0.dim (residueBits K) i + 20 * residueBits K) K
    (fun l => Bk X0.dim (residueBits K) i + 10 * l) true (residueBits K)
    (by have := (locD X0 u w K Z hZg hZf hi (l := residueBits K - 1) (by omega)).1; omega)
    (fun l hl => by rw [Nat.add_assoc]; exact (locD X0 u w K Z hZg hZf hi hl).2.1)
    (fun l hl => by rw [Nat.add_assoc]; exact (locD X0 u w K Z hZg hZf hi hl).2.2)
  have hmod : K % 2 ^ residueBits K = K := Nat.mod_eq_of_lt (by have := two_K_le K hK; omega)
  rw [hmod, (const_vals X0 u w K Z hZg hZf hZv hx).1] at h
  simp only [if_true, sub_zero] at h
  rw [h]
  unfold Rv
  simp [rhoY]
theorem sem_cmp {i : ℕ} (hi : i < w.length) (hK : 1 ≤ K) :
    ((List.range (residueBits K)).map fun l =>
        (2 : ℝ)^l * coord x (Bk X0.dim (residueBits K) i + 10 * l)).sum - (K : ℝ) =
    ((List.range (residueBits K)).map fun l =>
        (2 : ℝ)^l * coord x (Bk X0.dim (residueBits K) i + 10 * residueBits K + 10 * l)).sum -
      2 ^ residueBits K * coord x (cY X0.dim (Bk X0.dim (residueBits K) i + 10 * residueBits K)
        (residueBits K)) := by
  have hL := L_pos K
  have h := arith_tel Z hZv hx (JJ X0 (residueBits K) i + residueBits K)
    (Bk X0.dim (residueBits K) i + 10 * residueBits K) X0.dim (X0.dim + 2) K
    (fun l => Bk X0.dim (residueBits K) i + 10 * l) true (residueBits K)
    (by have := (locB X0 u w K Z hZg hZf hi (l := residueBits K - 1) (by omega)).1; omega)
    (fun l hl => by rw [Nat.add_assoc]; exact (locB X0 u w K Z hZg hZf hi hl).2.1)
    (fun l hl => by rw [Nat.add_assoc]; exact (locB X0 u w K Z hZg hZf hi hl).2.2)
  have hmod : K % 2 ^ residueBits K = K := Nat.mod_eq_of_lt (by have := two_K_le K hK; omega)
  obtain ⟨c0, c1⟩ := const_vals X0 u w K Z hZg hZf hZv hx
  rw [hmod, c0, c1] at h
  simp only [if_true, sub_zero, mul_one] at h
  exact h
theorem sem_q {i : ℕ} (hi : i < w.length) :
    coord x (Bk X0.dim (residueBits K) i + 20 * residueBits K) =
      1 - coord x (cY X0.dim (Bk X0.dim (residueBits K) i + 10 * residueBits K) (residueBits K)) := by
  obtain ⟨a, b, c⟩ := locC X0 u w K Z hZg hZf hi
  have := q_sem Z hZv hx a b
  rwa [c] at this
end sem
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem evalLinear_append {n : ℕ} (A B : IntLinear) (y : Fin n → ℝ) :
    evalLinear (A ++ B) y = evalLinear A y + evalLinear B y := by
  simp [evalLinear]
section ident
variable (X0 : Functional) (u w : List ℕ) (K : ℕ) (hX0 : X0.Valid) (hu : u.length = w.length)
  (hlt : ∀ v ∈ u, v < X0.dim) (hK : 1 ≤ K)
  {x : Fin (ZF X0 u w K).dim → ℝ} (hx : x ∈ functionalPoly (ZF X0 u w K))
include hX0 hu hlt hK hx
theorem fix_vals {i : ℕ} (hi : i < w.length) :
    coord x (cY X0.dim (Bk X0.dim (residueBits K) i) (residueBits K)) = 0 ∧
    coord x (cY X0.dim (Bk X0.dim (residueBits K) i + 20 * residueBits K + 3) (residueBits K)) = 0 := by
  have m1 : (cY X0.dim (Bk X0.dim (residueBits K) i) (residueBits K), false) ∈ (ZF X0 u w K).fixings := by
    simp only [ZF, fixAllY, List.mem_append, List.mem_flatMap, List.mem_range, fixY]
    exact Or.inr ⟨i, hi, by simp⟩
  have m2 : (cY X0.dim (Bk X0.dim (residueBits K) i + 20 * residueBits K + 3) (residueBits K), false) ∈
      (ZF X0 u w K).fixings := by
    simp only [ZF, fixAllY, List.mem_append, List.mem_flatMap, List.mem_range, fixY]
    exact Or.inr ⟨i, hi, by simp⟩
  exact ⟨by simpa using fix_sem _ hx m1, by simpa using fix_sem _ hx m2⟩
theorem block_ident {i : ℕ} (hi : i < w.length) :
    Rv x X0.dim (residueBits K) (i+1) = Rv x X0.dim (residueBits K) i +
      ((w[i]! % K : ℕ) : ℝ) * coord x u[i]! -
      (K : ℝ) * coord x (Bk X0.dim (residueBits K) i + 20 * residueBits K) := by
  have hv := ZF_valid X0 u w K hX0 hu hlt
  have a := sem_add X0 u w K (ZF X0 u w K) rfl rfl hv hx hi hK
  have b := sem_sub X0 u w K (ZF X0 u w K) rfl rfl hv hx hi hK
  obtain ⟨f1, f2⟩ := fix_vals X0 u w K hX0 hu hlt hK hx hi
  rw [f1] at a; rw [f2] at b
  linarith
theorem R0_zero : Rv x X0.dim (residueBits K) 0 = 0 := by
  have hv := ZF_valid X0 u w K hX0 hu hlt
  have c0 := (const_vals X0 u w K (ZF X0 u w K) rfl rfl hv hx).1
  unfold Rv
  simp [rhoY, c0]
theorem sum_ident {n : ℕ} (hn : n ≤ w.length) :
    ((List.range n).map (fun i => ((w[i]! : ℕ) : ℝ) * coord x u[i]!)).sum =
      (K : ℝ) * evalLinear ((List.range n).flatMap (quotY X0.dim (residueBits K) K w u)) x +
        Rv x X0.dim (residueBits K) n := by
  induction n with
  | zero => simp [evalLinear, R0_zero X0 u w K hX0 hu hlt hK hx]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.flatMap_append, evalLinear_append,
      ih (by omega), block_ident X0 u w K hX0 hu hlt hK hx (by omega)]
    have hdm : ((w[n]! : ℕ) : ℝ) = (K : ℝ) * ((w[n]! / K : ℕ) : ℝ) + ((w[n]! % K : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, quotY, evalLinear,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_singleton, List.sum_singleton]
    rw [hdm]
    simp only [Int.cast_natCast, Int.cast_one, one_mul]
    ring
end ident
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem geomY (h : ℕ) : ((List.range h).map fun l => (2 : ℝ)^l).sum = 2^h - 1 := by
  induction h with
  | zero => simp
  | succ h ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; ring
theorem bin_bounds (n : ℕ) (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    0 ≤ ((List.range n).map fun l => (2 : ℝ)^l * f l).sum ∧
    ((List.range n).map fun l => (2 : ℝ)^l * f l).sum ≤ 2^n - 1 := by
  refine ⟨List.sum_nonneg (fun z hz => ?_), ?_⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hz
    exact mul_nonneg (by positivity) (hf l).1
  · rw [← geomY n]
    apply List.sum_le_sum
    intro l _
    have := (hf l).2
    have h2 : (0 : ℝ) ≤ 2^l := by positivity
    nlinarith
section integ
variable (X0 : Functional) (u w : List ℕ) (K : ℕ) (Z : Functional)
  (hZg : Z.gates = gatesY X0 u w K) (hZf : Z.free = X0.free) (hZv : Z.Valid)
  {x : Fin Z.dim → ℝ} (hx : x ∈ functionalPoly Z) (h01 : ∀ v, coord x v = 0 ∨ coord x v = 1)
  (hK : 1 ≤ K)
include hZg hZf hZv hx h01 hK
theorem int_block {i : ℕ} (hi : i < w.length) (hR0 : 0 ≤ Rv x X0.dim (residueBits K) i)
    (hR1 : Rv x X0.dim (residueBits K) i < K) :
    coord x (cY X0.dim (Bk X0.dim (residueBits K) i) (residueBits K)) = 0 ∧
    coord x (cY X0.dim (Bk X0.dim (residueBits K) i + 20 * residueBits K + 3) (residueBits K)) = 0 ∧
    0 ≤ Rv x X0.dim (residueBits K) (i+1) ∧ Rv x X0.dim (residueBits K) (i+1) < K := by
  have hb : ∀ v, 0 ≤ coord x v ∧ coord x v ≤ 1 := fun v => by
    rcases h01 v with h | h <;> rw [h] <;> norm_num
  have a := sem_add X0 u w K Z hZg hZf hZv hx hi hK
  have b := sem_sub X0 u w K Z hZg hZf hZv hx hi hK
  have c := sem_cmp X0 u w K Z hZg hZf hZv hx hi hK
  have q := sem_q X0 u w K Z hZg hZf hZv hx hi
  set L := residueBits K
  have h2K : (2 * K : ℝ) ≤ 2 ^ L := by exact_mod_cast two_K_le K hK
  have hKpos : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set S := ((List.range L).map fun l => (2 : ℝ)^l * coord x (Bk X0.dim L i + 10 * l)).sum
  set T := ((List.range L).map fun l => (2 : ℝ)^l * coord x (Bk X0.dim L i + 10 * L + 10 * l)).sum
  have hS := bin_bounds L (fun l => coord x (Bk X0.dim L i + 10 * l)) (fun l => hb _)
  have hT := bin_bounds L (fun l => coord x (Bk X0.dim L i + 10 * L + 10 * l)) (fun l => hb _)
  have hR' := bin_bounds L (fun l => coord x (rhoY X0.dim L (i+1) l)) (fun l => hb _)
  change 0 ≤ Rv x X0.dim L (i+1) ∧ Rv x X0.dim L (i+1) ≤ 2^L - 1 at hR'
  have hwK : ((w[i]! % K : ℕ) : ℝ) + 1 ≤ K := by
    have := Nat.mod_lt w[i]! (show 0 < K by omega)
    exact_mod_cast this
  have hw0 : (0 : ℝ) ≤ ((w[i]! % K : ℕ) : ℝ) := by positivity
  set ca := coord x (cY X0.dim (Bk X0.dim L i) L)
  set cs := coord x (cY X0.dim (Bk X0.dim L i + 20 * L + 3) L)
  set be := coord x (cY X0.dim (Bk X0.dim L i + 10 * L) L)
  set uu := coord x u[i]!
  have hca : ca = 0 := by
    rcases h01 (cY X0.dim (Bk X0.dim L i) L) with h | h
    · exact h
    · exfalso
      have : ca = 1 := h
      rw [this] at a
      nlinarith [(hb u[i]!).1, (hb u[i]!).2, hS.1]
  rw [hca, mul_zero, add_zero] at a
  have hS2 : S < 2 * K := by nlinarith [(hb u[i]!).1, (hb u[i]!).2]
  refine ⟨hca, ?_⟩
  rcases h01 (cY X0.dim (Bk X0.dim L i + 10 * L) L) with hbe | hbe
  · 
    have hbe' : be = 0 := hbe
    rw [hbe'] at c q
    rw [q] at b
    have hSK : (K : ℝ) ≤ S := by linarith [hT.1]
    have hcs : cs = 0 := by
      rcases h01 (cY X0.dim (Bk X0.dim L i + 20 * L + 3) L) with h | h
      · exact h
      · exfalso; have : cs = 1 := h; rw [this] at b; linarith [hR'.2]
    rw [hcs] at b
    refine ⟨hcs, by linarith, by linarith⟩
  · have hbe' : be = 1 := hbe
    rw [hbe'] at c q
    rw [q] at b
    have hSK : S < K := by linarith [hT.2]
    have hcs : cs = 0 := by
      rcases h01 (cY X0.dim (Bk X0.dim L i + 20 * L + 3) L) with h | h
      · exact h
      · exfalso; have : cs = 1 := h; rw [this] at b; linarith [hR'.2]
    rw [hcs] at b
    refine ⟨hcs, by linarith, by linarith⟩
end integ
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem valid_prefix {X Y : Functional} (hY : Y.Valid) (h : Ext X Y)
    (hfix : ∀ ub ∈ X.fixings, ub.1 ∈ X.outputIDs) : X.Valid := by
  refine ⟨?_, ?_, ?_, hfix⟩
  · rw [← h.2.1, ← h.1]; exact hY.1
  · rw [← h.2.1]; exact hY.2.1
  · intro j hj
    have := hY.2.2.1 j (lt_of_lt_of_le hj h.len_le)
    rw [h.gate_eq hj, h.base_eq hj.le] at this; exact this
theorem exists_bits (n : ℕ) (b : ℕ → Bool) : ∃ v < 2 ^ n, ∀ l < n, Nat.testBit v l = b l := by
  induction n with
  | zero => exact ⟨0, by simp, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨v, hv, hb⟩ := ih
    by_cases hbn : b n
    · refine ⟨2 ^ n + v, by rw [pow_succ]; omega, fun l hl => ?_⟩
      rcases Nat.lt_or_ge l n with h | h
      · rw [Nat.testBit_two_pow_add_gt h, hb l h]
      · have : l = n := by omega
        subst this
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hv, hbn]; rfl
    · refine ⟨v, by rw [pow_succ]; omega, fun l hl => ?_⟩
      rcases Nat.lt_or_ge l n with h | h
      · exact hb l h
      · have : l = n := by omega
        subst this
        rw [Nat.testBit_lt_two_pow hv]; simpa using hbn
theorem lv_res (n : ℕ) (f : ℕ → ℝ) (l : Literal) :
    literalValue (res n f) l = if l.var < n then (if l.pos then f l.var else 1 - f l.var) else 0 := by
  unfold literalValue res; split_ifs <;> rfl
theorem sum_ite_eq_range (n k : ℕ) (hk : k < n) (s : Finset ℕ) (hs : s = Finset.range n) :
    ∑ v ∈ s, (if v = k then (1 : ℝ) else 0) = 1 := by
  rw [hs, Finset.sum_ite_eq' (Finset.range n) k (fun _ => (1 : ℝ))]; simp [hk]
theorem eval_one (X : Functional) (g : Gate) (hX : X.Valid)
    (hY : ({X with gates := X.gates ++ [g]} : Functional).Valid) (y : ℕ → ℝ) (hy : InP X y)
    (h01 : ∀ v < X.dim, y v = 0 ∨ y v = 1) :
    ∃ y', InP ({X with gates := X.gates ++ [g]} : Functional) y' ∧
      (∀ v < ({X with gates := X.gates ++ [g]} : Functional).dim, y' v = 0 ∨ y' v = 1) ∧
      ∀ v < X.dim, y' v = y v := by
  set Y : Functional := {X with gates := X.gates ++ [g]} with hYdef
  have hE : Ext X Y := ⟨rfl, rfl, by simp [Y], by simp [Y]⟩
  set n := X.gates.length with hn
  have hYn : n < Y.gates.length := by simp [Y, n]
  have hgn : Y.gates[n]! = g := by
    simp only [Y]; rw [show n = X.gates.length + 0 from rfl, gR]; rfl
  have hbn : Y.base n = X.dim := by
    unfold Functional.base Functional.dim; simp only [Y]; rw [List.take_left']; rfl
  have hYd : Y.dim = X.dim + (g.outputs + 2 ^ g.inputs.length) := by
    simp [Y, Functional.dim, Gate.size, Nat.add_assoc]
  obtain ⟨hlen3, hinlt, htab, hrow⟩ := hY.2.2.1 n hYn
  simp only [hgn, hbn] at hlen3 hinlt htab hrow
  obtain ⟨vs, hvs, hvb⟩ := exists_bits g.inputs.length (fun l => decide (y (g.inputs[l]!) = 1))
  let y' : ℕ → ℝ := fun v =>
    if v < X.dim then y v
    else if v < X.dim + g.outputs then (if (g.table[vs]!).getD (v - X.dim) false then 1 else 0)
    else if v - X.dim - g.outputs = vs then 1 else 0
  have y'lo : ∀ v < X.dim, y' v = y v := fun v hv => by simp [y', hv]
  have y'out : ∀ o < g.outputs, y' (X.dim + o) = if (g.table[vs]!).getD o false then 1 else 0 :=
    fun o ho => by simp [y', show X.dim + o < X.dim + g.outputs by omega]
  have y'aux : ∀ v, y' (X.dim + g.outputs + v) = if v = vs then 1 else 0 := fun v => by
    simp only [y', show ¬ (X.dim + g.outputs + v < X.dim) by omega,
      show ¬ (X.dim + g.outputs + v < X.dim + g.outputs) by omega, if_false]
    congr 1; simp; omega
  have h01' : ∀ v, y' v = 0 ∨ y' v = 1 := fun v => by
    by_cases h1 : v < X.dim
    · rw [y'lo v h1]
      exact h01 v h1
    · simp only [y', h1, if_false]
      split_ifs <;> simp
  refine ⟨y', ⟨fun i => ?_, fun T hT => ?_⟩, fun v _ => h01' v, y'lo⟩
  · simp only [res]; rcases h01' i with h | h <;> rw [h] <;> norm_num
  · change ∑ l ∈ T, @literalValue Y.dim (res Y.dim y') l = 1
    have hT' := hT
    rw [functionalExact_clauses] at hT'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hT'
    have hlvT : ∀ T ∈ (functionalExact X).clauses,
        ∑ l ∈ T, literalValue (res Y.dim y') l = ∑ l ∈ T, literalValue (res X.dim y) l := by
      intro T hT
      apply Finset.sum_congr rfl
      intro l hl
      have hv := clauses_vars hX T hT l hl
      rw [lv_res, lv_res, if_pos hv, if_pos (by rw [hYd]; omega), y'lo _ hv]
    have hold : T ∈ (functionalExact X).clauses → ∑ l ∈ T, literalValue (res Y.dim y') l = 1 := by
      intro hTX
      rw [hlvT T hTX]; exact hy.2 T hTX
    rcases hT' with (⟨I, hI, rfl⟩ | ⟨j, hj, hTj⟩) | ⟨ub, hub, rfl⟩
    · apply hold; rw [functionalExact_clauses]; simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨I, hI, rfl⟩)
    · have hjl : j < n + 1 := by simpa [Y, n] using hj
      rcases Nat.lt_or_ge j n with hjn | hjn
      · apply hold; rw [functionalExact_clauses]
        simp only [List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inr ⟨j, hjn, by rw [← hE.gateRows_eq hjn]; exact hTj⟩)
      have hjn' : j = n := by omega
      subst hjn'
      have hcoord : ∀ v < Y.dim, coord (res Y.dim y') v = y' v := fun v hv => coord_res y' hv
      simp only [gateRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hTj
      rcases hTj with (rfl | ⟨l, hl, rfl⟩) | ⟨o, ho, rfl⟩
      · rw [auxRow, sum_posLits, toFinset_listRange, hgn, hbn]
        rw [Finset.sum_congr rfl (fun v hv => by
          rw [hcoord _ (by rw [hYd]; have := Finset.mem_range.1 hv; omega), y'aux v])]
        exact sum_ite_eq_range _ _ hvs _ rfl
      · rw [hgn] at hl
        have hin : g.inputs[l]! < X.dim := hinlt _ (by
          rw [getElem!_pos g.inputs l hl]; exact List.getElem_mem hl)
        rw [inRow, hgn, hbn, sum_negPosLits _ _ _ (by rw [hYd]; omega), hcoord _ (by rw [hYd]; omega),
          y'lo _ hin]
        simp only [List.toFinset_filter, toFinset_listRange]
        rw [Finset.sum_congr rfl (fun v hv => by
          rw [hcoord _ (by rw [hYd]; have := Finset.mem_range.1 (Finset.mem_filter.1 hv).1; omega),
            y'aux v]), Finset.sum_ite_eq']
        have hb := hvb l hl
        rcases h01 _ hin with h | h
        · rw [h] at hb ⊢; simp at hb; simp [hb]
        · rw [h] at hb ⊢; simp at hb; simp [hb, hvs]
      · rw [hgn] at ho
        rw [outRow, hgn, hbn, sum_negPosLits _ _ _ (by rw [hYd]; omega), hcoord _ (by rw [hYd]; omega),
          y'out o ho]
        simp only [List.toFinset_filter, toFinset_listRange]
        rw [Finset.sum_congr rfl (fun v hv => by
          rw [hcoord _ (by rw [hYd]; have := Finset.mem_range.1 (Finset.mem_filter.1 hv).1; omega),
            y'aux v]), Finset.sum_ite_eq']
        by_cases ht : (g.table[vs]!).getD o false = true
        · rw [if_pos ht, if_pos (Finset.mem_filter.2 ⟨Finset.mem_range.2 hvs, ht⟩)]; ring
        · rw [if_neg ht, if_neg (show vs ∉ (Finset.range (2 ^ g.inputs.length)).filter
            (fun x => g.table[x]!.getD o false = true) from fun h => ht (Finset.mem_filter.1 h).2)]; ring
    · apply hold; rw [functionalExact_clauses]; simp only [List.mem_append, List.mem_map]
      exact Or.inr ⟨ub, hub, rfl⟩
theorem eval_list (X : Functional) (hX : X.Valid) (G : List Gate)
    (hY : ({X with gates := X.gates ++ G} : Functional).Valid) (y : ℕ → ℝ) (hy : InP X y)
    (h01 : ∀ v < X.dim, y v = 0 ∨ y v = 1) :
    ∃ y', InP ({X with gates := X.gates ++ G} : Functional) y' ∧
      (∀ v < ({X with gates := X.gates ++ G} : Functional).dim, y' v = 0 ∨ y' v = 1) ∧
      ∀ v < X.dim, y' v = y v := by
  induction G using List.reverseRecOn with
  | nil => exact ⟨y, by simpa using hy, by simpa using h01, fun _ _ => rfl⟩
  | append_singleton G g ih =>
    set Y' : Functional := {X with gates := X.gates ++ G}
    have hEX : Ext X Y' := ⟨rfl, rfl, by simp [Y'], by simp [Y']⟩
    have hE' : Ext Y' ({X with gates := X.gates ++ (G ++ [g])} : Functional) :=
      ⟨rfl, rfl, by simp only [Y']; rw [← List.append_assoc, List.take_left']; rfl,
        by simp [Y']⟩
    have hY' : Y'.Valid := valid_prefix hY hE' (fun ub hub => outputIDs_ext hEX (hX.2.2.2 ub hub))
    obtain ⟨y1, hy1, h1, hag1⟩ := ih hY'
    have hYeq : ({X with gates := X.gates ++ (G ++ [g])} : Functional) = {Y' with gates := Y'.gates ++ [g]} := by
      simp [Y']
    rw [hYeq] at hY ⊢
    obtain ⟨y2, hy2, h2, hag2⟩ := eval_one Y' g hY' hY y1 hy1 h1
    refine ⟨y2, hy2, h2, fun v hv => ?_⟩
    rw [hag2 v (lt_of_lt_of_le hv hEX.dim_le), hag1 v hv]
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem int_all (X0 : Functional) (u w : List ℕ) (K : ℕ) (Z : Functional)
    (hZg : Z.gates = gatesY X0 u w K) (hZf : Z.free = X0.free) (hZv : Z.Valid)
    {x : Fin Z.dim → ℝ} (hx : x ∈ functionalPoly Z) (h01 : ∀ v, coord x v = 0 ∨ coord x v = 1)
    (hK : 1 ≤ K) : ∀ n ≤ w.length, 0 ≤ Rv x X0.dim (residueBits K) n ∧ Rv x X0.dim (residueBits K) n < K ∧
      ∀ i < n, coord x (cY X0.dim (Bk X0.dim (residueBits K) i) (residueBits K)) = 0 ∧
        coord x (cY X0.dim (Bk X0.dim (residueBits K) i + 20 * residueBits K + 3) (residueBits K)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    have c0 := (const_vals X0 u w K Z hZg hZf hZv hx).1
    have : Rv x X0.dim (residueBits K) 0 = 0 := by unfold Rv; simp [rhoY, c0]
    rw [this]
    exact ⟨le_rfl, by exact_mod_cast hK, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hn
    obtain ⟨h0, h1, hc⟩ := ih (by omega)
    obtain ⟨a, b, c, d⟩ := int_block X0 u w K Z hZg hZf hZv hx h01 hK (by omega) h0 h1
    refine ⟨c, d, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i n with h | h
    · exact hc i h
    · have : i = n := by omega
      subst this; exact ⟨a, b⟩
noncomputable def bitN (b : ℕ → Bool) (L : ℕ) : ℕ :=
  ((List.range L).map fun l => 2 ^ l * (if b l then 1 else 0)).sum
theorem bitN_prop (b : ℕ → Bool) (L : ℕ) : bitN b L < 2 ^ L ∧ ∀ j < L, Nat.testBit (bitN b L) j = b j := by
  induction L with
  | zero => simp [bitN]
  | succ L ih =>
    obtain ⟨hlt, hb⟩ := ih
    have hs : bitN b (L+1) = bitN b L + 2 ^ L * (if b L then 1 else 0) := by
      simp [bitN, List.range_succ]
    by_cases hbL : b L
    · rw [hs, if_pos hbL, mul_one, add_comm]
      refine ⟨by rw [pow_succ]; omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j L with h | h
      · rw [Nat.testBit_two_pow_add_gt h, hb j h]
      · have : j = L := by omega
        subst this; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hbL]; rfl
    · rw [hs, if_neg hbL, mul_zero, add_zero]
      refine ⟨by rw [pow_succ]; omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j L with h | h
      · exact hb j h
      · have : j = L := by omega
        subst this; rw [Nat.testBit_lt_two_pow hlt]; simpa using hbL
theorem bitN_cast (f : ℕ → ℝ) (L : ℕ) (h01 : ∀ l, f l = 0 ∨ f l = 1) :
    ((bitN (fun l => decide (f l = 1)) L : ℕ) : ℝ) = ((List.range L).map fun l => (2 : ℝ)^l * f l).sum := by
  unfold bitN
  push_cast
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  rcases h01 l with h | h <;> simp [h]
theorem res_coordQ {n : ℕ} (x : Fin n → ℝ) : res n (coord x) = x := by
  funext i; simp [res, coord, i.2]
theorem coord01 {n : ℕ} {x : Fin n → ℝ} (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hi : IsIntegralVector x) :
    ∀ v, coord x v = 0 ∨ coord x v = 1 := by
  intro v
  unfold coord
  split_ifs with h
  · obtain ⟨z, hz⟩ := hi ⟨v, h⟩
    exact int01 ⟨z, hz⟩ (hb _).1 (hb _).2
  · left; rfl
theorem evalLinear_int {n : ℕ} (c : IntLinear) {x : Fin n → ℝ} (h01 : ∀ v, coord x v = 0 ∨ coord x v = 1) :
    ∃ z : ℤ, evalLinear c x = z := by
  unfold evalLinear
  induction c with
  | nil => exact ⟨0, by simp⟩
  | cons a c ih =>
    obtain ⟨z, hz⟩ := ih
    rcases h01 a.1 with h | h
    · exact ⟨z, by simp [h, hz]⟩
    · exact ⟨a.2 + z, by simp [h, hz]⟩
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem P_shape (X0 : Functional) (u w : List ℕ) (K : ℕ) :
    ∀ g ∈ (ZF X0 u w K).gates.drop X0.gates.length, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2 := by
  intro g hg
  simp only [ZF, gatesY, List.drop_left'] at hg
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at hg
  rcases hg with (rfl | rfl) | ⟨i, -, hgi⟩
  · simp [constGate]
  · simp [constGate]
  · simp only [blockY, arithY, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hgi
    rcases hgi with ((⟨l, -, rfl⟩ | ⟨l, -, rfl⟩) | rfl) | ⟨l, -, rfl⟩ <;> simp [digY, qGate]
theorem P_len (X0 : Functional) (u w : List ℕ) (K : ℕ) (hk : 1 ≤ w.length) :
    (ZF X0 u w K).gates.length ≤ X0.gates.length + 6 * w.length * residueBits K := by
  have hL := L_pos K
  have : (ZF X0 u w K).gates.length = X0.gates.length + 2 + w.length * (3 * residueBits K + 1) :=
    gatesY_length X0 u w K
  rw [this]
  nlinarith
theorem P_out (X0 : Functional) (u w : List ℕ) (K : ℕ) (hk : 1 ≤ w.length) :
    ∀ rho ∈ (List.range (residueBits K)).map (rhoY X0.dim (residueBits K) w.length),
      rho ∈ (ZF X0 u w K).outputIDs := by
  intro rho hr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
  have hl := List.mem_range.1 hl
  obtain ⟨a, b, c⟩ := locD X0 u w K (ZF X0 u w K) rfl rfl (i := w.length - 1) (by omega) hl
  have := mem_outputIDs a (o := 0) (by rw [b]; simp [digY])
  rw [c] at this
  convert this using 1
  simp only [rhoY, show w.length ≠ 0 by omega, if_false]; omega
theorem digits_get (D0 L k : ℕ) {l : ℕ} (hl : l < L) :
    ((List.range L).map (rhoY D0 L k))[l]! = rhoY D0 L k l := by
  rw [getElem!_pos _ l (by simpa using hl)]; simp
theorem P_ident (X0 : Functional) (u w : List ℕ) (K : ℕ) (hX0 : X0.Valid) (hu : u.length = w.length)
    (hlt : ∀ v ∈ u, v < X0.dim) (hK : 1 ≤ K) :
    ∀ x ∈ functionalPoly (ZF X0 u w K),
      ((List.range w.length).map (fun i => ((w[i]! : ℕ) : ℝ) * coord x u[i]!)).sum =
        (K : ℝ) * evalLinear ((List.range w.length).flatMap (quotY X0.dim (residueBits K) K w u)) x +
          ((List.range (residueBits K)).map (fun l => (2 : ℝ)^l *
            coord x ((List.range (residueBits K)).map (rhoY X0.dim (residueBits K) w.length))[l]!)).sum := by
  intro x hx
  rw [sum_ident X0 u w K hX0 hu hlt hK hx le_rfl]
  congr 1
  unfold Rv
  congr 1
  apply List.map_congr_left
  intro l hl
  rw [digits_get _ _ _ (List.mem_range.1 hl)]
theorem coord_ext {n m : ℕ} {x : Fin n → ℝ} {x0 : Fin m → ℝ} (he : Extends x x0) {v : ℕ} (hv : v < m) :
    coord x0 v = coord x v := by
  obtain ⟨h, hx⟩ := he ⟨v, hv⟩
  rw [coord_lt x0 hv, coord_lt x h, hx]
theorem P_dig (X0 : Functional) (u w : List ℕ) (K : ℕ) (hX0 : X0.Valid) (hu : u.length = w.length)
    (hlt : ∀ v ∈ u, v < X0.dim) (hK : 1 ≤ K) (x0 : Fin X0.dim → ℝ)
    (x : Fin (ZF X0 u w K).dim → ℝ) (hx : x ∈ functionalPoly (ZF X0 u w K)) (hint : IsIntegralVector x)
    (he : Extends x x0) :
    ∀ l < residueBits K, coord x ((List.range (residueBits K)).map (rhoY X0.dim (residueBits K) w.length))[l]! =
      if Nat.testBit (⌊((List.range w.length).map (fun i =>
          ((w[i]! : ℕ) : ℝ)*coord x0 u[i]!)).sum⌋ % (K : ℤ)).toNat l then 1 else 0 := by
  intro l hl
  have hv := ZF_valid X0 u w K hX0 hu hlt
  have h01 := coord01 (n := (ZF X0 u w K).dim) hx.1 hint
  obtain ⟨hR0, hR1, -⟩ := int_all X0 u w K (ZF X0 u w K) rfl rfl hv hx h01 hK w.length le_rfl
  have hid := sum_ident X0 u w K hX0 hu hlt hK hx le_rfl
  obtain ⟨Ez, hEz⟩ := evalLinear_int ((List.range w.length).flatMap (quotY X0.dim (residueBits K) K w u)) h01
  set b : ℕ → Bool := fun l => decide (coord x (rhoY X0.dim (residueBits K) w.length l) = 1)
  have hN := bitN_cast (fun l => coord x (rhoY X0.dim (residueBits K) w.length l)) (residueBits K)
    (fun l => h01 _)
  change ((bitN b (residueBits K) : ℕ) : ℝ) = Rv x X0.dim (residueBits K) w.length at hN
  have hsum : ((List.range w.length).map (fun i => ((w[i]! : ℕ) : ℝ)*coord x0 u[i]!)).sum =
      ((List.range w.length).map (fun i => ((w[i]! : ℕ) : ℝ)*coord x u[i]!)).sum := by
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.1 hi
    rw [coord_ext he (hlt _ (by rw [getElem!_pos u i (by omega)]; exact List.getElem_mem _))]
  have hNK : bitN b (residueBits K) < K := by
    have : ((bitN b (residueBits K) : ℕ) : ℝ) < K := by rw [hN]; exact hR1
    exact_mod_cast this
  have hfl : ⌊((List.range w.length).map (fun i => ((w[i]! : ℕ) : ℝ)*coord x0 u[i]!)).sum⌋ =
      (K : ℤ) * Ez + (bitN b (residueBits K) : ℤ) := by
    rw [hsum, hid]; erw [hEz]; rw [← hN]
    rw [show (K : ℝ) * (Ez : ℝ) + ((bitN b (residueBits K) : ℕ) : ℝ) =
      (((K : ℤ) * Ez + (bitN b (residueBits K) : ℤ) : ℤ) : ℝ) by push_cast; ring]
    exact Int.floor_intCast _
  have hmod : ((K : ℤ) * Ez + (bitN b (residueBits K) : ℤ)) % (K : ℤ) = (bitN b (residueBits K) : ℤ) := by
    rw [Int.add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hNK)
  rw [hfl, hmod, Int.toNat_natCast, (bitN_prop b (residueBits K)).2 l hl, digits_get _ _ _ hl]
  simp only [b, decide_eq_true_eq]
  rcases h01 (rhoY X0.dim (residueBits K) w.length l) with h | h <;> rw [h] <;> norm_num
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem coord_res01 (n : ℕ) (y : ℕ → ℝ) (h : ∀ v < n, y v = 0 ∨ y v = 1) :
    ∀ v, coord (res n y) v = 0 ∨ coord (res n y) v = 1 := by
  intro v
  by_cases hv : v < n
  · rw [coord_res y hv]; exact h v hv
  · left; simp [coord, hv]
theorem P_eu (X0 : Functional) (u w : List ℕ) (K : ℕ) (hX0 : X0.Valid) (hu : u.length = w.length)
    (hlt : ∀ v ∈ u, v < X0.dim) (hK : 1 ≤ K) (x0 : Fin X0.dim → ℝ) (hx0 : x0 ∈ functionalPoly X0)
    (hi0 : IsIntegralVector x0) :
    ∃! x : Fin (ZF X0 u w K).dim → ℝ, x ∈ functionalPoly (ZF X0 u w K) ∧ IsIntegralVector x ∧ Extends x x0 := by
  have hvF := ZF_valid X0 u w K hX0 hu hlt
  have hvG := ZG_valid X0 u w K hX0 hu hlt
  have hEG := ext_ZG X0 u w K
  have hEF := ext_ZG_ZF X0 u w K
  have hy : InP X0 (coord x0) := by unfold InP; rw [res_coordQ]; exact hx0
  have h0 := coord01 (n := X0.dim) hx0.1 hi0
  obtain ⟨y', hy', h01', hag⟩ := eval_list X0 hX0
    ([constGate false, constGate true] ++ (List.range w.length).flatMap (blockY X0.dim (residueBits K) K w u))
    hvG (coord x0) hy (fun v _ => h0 v)
  change InP (ZG X0 u w K) y' at hy'
  change ∀ v < (ZG X0 u w K).dim, y' v = 0 ∨ y' v = 1 at h01'
  have hxG : res (ZG X0 u w K).dim y' ∈ functionalPoly (ZG X0 u w K) := hy'
  obtain ⟨-, -, hc⟩ := int_all X0 u w K (ZG X0 u w K) rfl rfl hvG hxG
    (coord_res01 _ _ h01') hK w.length le_rfl
  have hfix : ∀ ub ∈ fixAllY X0 w K, y' ub.1 = if ub.2 then 1 else 0 := by
    intro ub hub
    have hlt' := outputIDs_lt _ (fixAllY_out X0 u w K ub hub).1
    rw [(fixAllY_out X0 u w K ub hub).2, ← coord_res y' hlt']
    simp only [fixAllY, List.mem_flatMap, List.mem_range, fixY, List.mem_cons, List.not_mem_nil,
      or_false] at hub
    obtain ⟨i, hi, h⟩ := hub
    rcases h with rfl | rfl
    · exact (hc i hi).1
    · exact (hc i hi).2
  have hyF : InP (ZF X0 u w K) y' := by
    rw [ZF_eq, inP_fixAll _ _ (fun ub hub => outputIDs_lt _ (fixAllY_out X0 u w K ub hub).1)]
    exact ⟨hy', hfix⟩
  have hdimFG : (ZF X0 u w K).dim = (ZG X0 u w K).dim := rfl
  have hD : X0.dim ≤ (ZF X0 u w K).dim := (hEG.trans hEF).dim_le
  refine ⟨res (ZF X0 u w K).dim y', ⟨hyF, ?_, ?_⟩, ?_⟩
  · intro i
    rcases h01' i (by rw [← hdimFG]; exact i.2) with h | h
    · exact ⟨0, by simp [res, h]⟩
    · exact ⟨1, by simp [res, h]⟩
  · intro i
    refine ⟨lt_of_lt_of_le i.2 hD, ?_⟩
    simp only [res]
    rw [hag i i.2, coord_lt x0 i.2]
  · rintro x ⟨hx, hix, hex⟩
    have hl := (lemma19 _ hvF).2 (res (ZF X0 u w K).dim y') hyF (fun i => by
      have hiF : i.val < (ZF X0 u w K).dim := lt_of_lt_of_le i.2 (Nat.le_add_right _ _)
      rcases h01' i.val (by rw [← hdimFG]; exact hiF) with h | h
      · exact ⟨0, by rw [coord_res y' hiF, h]; simp⟩
      · exact ⟨1, by rw [coord_res y' hiF, h]; simp⟩)
    refine hl.2 x hx (fun i => ?_)
    have hiX : i.val < X0.dim := lt_of_lt_of_le i.2 (by
      show X0.free ≤ X0.dim; exact Nat.le_add_right _ _)
    rw [← coord_ext hex hiX, coord_res y' (lt_of_lt_of_le hiX hD), hag _ hiX]
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem lemma20 :
    ∀ (X0 : Functional) (u weights : List ℕ) (K : ℕ),
      X0.Valid → 1 ≤ weights.length → u.length = weights.length →
      (∀ v ∈ u, v < X0.dim) → 1 ≤ K →
      let z := extendResidue X0 u weights K
      let L := residueBits K
      z.model.Valid ∧ z.model.free = X0.free ∧ z.model.choices = X0.choices ∧
      z.model.gates.take X0.gates.length = X0.gates ∧
      z.model.fixings.take X0.fixings.length = X0.fixings ∧
      z.model.gates.length ≤ X0.gates.length + 6 * weights.length * L ∧
      (∀ g ∈ z.model.gates.drop X0.gates.length, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2) ∧
      z.digits.length = L ∧ (∀ rho ∈ z.digits, rho ∈ z.model.outputIDs) ∧
      (∀ x ∈ functionalPoly z.model,
        ((List.range weights.length).map (fun i => ((weights[i]! : ℕ) : ℝ)*coord x u[i]!)).sum =
          (K : ℝ)*evalLinear z.quotient x +
            ((List.range L).map (fun l => (2 : ℝ)^l * coord x z.digits[l]!)).sum) ∧
      (∀ x0 ∈ functionalPoly X0, IsIntegralVector x0 →
        (∃! x : Fin z.model.dim → ℝ,
          x ∈ functionalPoly z.model ∧ IsIntegralVector x ∧ Extends x x0) ∧
        ∀ x ∈ functionalPoly z.model, IsIntegralVector x → Extends x x0 →
          ∀ l < L, coord x z.digits[l]! =
            if Nat.testBit
                (⌊((List.range weights.length).map (fun i =>
                  ((weights[i]! : ℕ) : ℝ)*coord x0 u[i]!)).sum⌋ % (K : ℤ)).toNat l
            then 1 else 0) := by
  intro X0 u w K hX0 hk hu hlt hK
  show (extendResidue X0 u w K).model.Valid ∧ _
  rw [digits_struct X0 u w K hk, quot_struct X0 u w K hu, model_ZF X0 u w K hu]
  refine ⟨ZF_valid X0 u w K hX0 hu hlt, rfl, rfl, by simp [ZF, gatesY], by simp [ZF],
    P_len X0 u w K hk, P_shape X0 u w K, by simp, P_out X0 u w K hk, P_ident X0 u w K hX0 hu hlt hK,
    fun x0 hx0 hi0 => ⟨P_eu X0 u w K hX0 hu hlt hK x0 hx0 hi0,
      fun x hx hix hex => P_dig X0 u w K hX0 hu hlt hK x0 x hx hix hex⟩⟩
end ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem solution :
    ∀ (X0 : Functional) (u weights : List ℕ) (K : ℕ),
      X0.Valid → 1 ≤ weights.length → u.length = weights.length →
      (∀ v ∈ u, v < X0.dim) → 1 ≤ K →
      let z := extendResidue X0 u weights K
      let L := residueBits K
      z.model.Valid ∧ z.model.free = X0.free ∧ z.model.choices = X0.choices ∧
      z.model.gates.take X0.gates.length = X0.gates ∧
      z.model.fixings.take X0.fixings.length = X0.fixings ∧
      z.model.gates.length ≤ X0.gates.length + 6 * weights.length * L ∧
      (∀ g ∈ z.model.gates.drop X0.gates.length, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2) ∧
      z.digits.length = L ∧ (∀ rho ∈ z.digits, rho ∈ z.model.outputIDs) ∧
      (∀ x ∈ functionalPoly z.model,
        ((List.range weights.length).map (fun i => ((weights[i]! : ℕ) : ℝ)*coord x u[i]!)).sum =
          (K : ℝ)*evalLinear z.quotient x +
            ((List.range L).map (fun l => (2 : ℝ)^l * coord x z.digits[l]!)).sum) ∧
      (∀ x0 ∈ functionalPoly X0, IsIntegralVector x0 →
        (∃! x : Fin z.model.dim → ℝ,
          x ∈ functionalPoly z.model ∧ IsIntegralVector x ∧ Extends x x0) ∧
        ∀ x ∈ functionalPoly z.model, IsIntegralVector x → Extends x x0 →
          ∀ l < L, coord x z.digits[l]! =
            if Nat.testBit
                (⌊((List.range weights.length).map (fun i =>
                  ((weights[i]! : ℕ) : ℝ)*coord x0 u[i]!)).sum⌋ % (K : ℤ)).toNat l
            then 1 else 0) :=
  ChvatalOneHard398.SAT.L21.lemma20
