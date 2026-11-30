-- Prove2me | solution 1 for ChvatalOneHard398.SAT.lemma_21_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:07:30.498171+00:00
-- url     : https://prove2.me/submissions/e294aa2c-a555-4872-9a51-01bbf8e209bc

import Mathlib
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding
import Theorems.hex_4d.hex_4a.Thm_ChvatalOneHard398_SAT_lemma_20_core
import Theorems.hex_56.hex_72.Thm_ChvatalOneHard398_SAT_extendResidue_extra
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
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
def IntOn (n : ℕ) (y : ℕ → ℝ) : Prop := ∀ v < n, ∃ z : ℤ, y v = z
noncomputable def evalL (c : IntLinear) (y : ℕ → ℝ) : ℝ := (c.map fun uz => (uz.2 : ℝ) * y uz.1).sum
noncomputable def Wsum (u w : List ℕ) (y : ℕ → ℝ) : ℝ :=
  ((List.range w.length).map fun t => ((w[t]! : ℕ) : ℝ) * y u[t]!).sum
noncomputable def encR (u w : List ℕ) (K : ℕ) (y : ℕ → ℝ) : ℕ := (⌊Wsum u w y⌋ % (K : ℤ)).toNat
theorem res_coord {n : ℕ} (x : Fin n → ℝ) : res n (coord x) = x := by
  funext i; simp [res, coord, i.2]
theorem inP_iff (X : Functional) (x : Fin X.dim → ℝ) : InP X (coord x) ↔ x ∈ functionalPoly X := by
  unfold InP; rw [res_coord]
theorem intOn_iff {n : ℕ} (x : Fin n → ℝ) : IntOn n (coord x) ↔ IsIntegralVector x := by
  constructor
  · intro h i; obtain ⟨z, hz⟩ := h i i.2; exact ⟨z, by rw [← hz, coord_lt x i.2]⟩
  · intro h v hv; obtain ⟨z, hz⟩ := h ⟨v, hv⟩; exact ⟨z, by rw [coord_lt x hv, hz]⟩
theorem res_res {m n : ℕ} (y : ℕ → ℝ) (h : m ≤ n) : res m (coord (res n y)) = res m y := by
  funext i; simp [res, coord, lt_of_lt_of_le i.2 h]
theorem inP_mono {X Y : Functional} (hX : X.Valid) (h : Ext X Y) {y : ℕ → ℝ} (hy : InP Y y) :
    InP X y := by
  unfold InP at hy ⊢
  have := mem_restrict hX h hy
  rwa [res_res y h.dim_le] at this
theorem intOn_mono {m n : ℕ} (h : m ≤ n) {y : ℕ → ℝ} (hy : IntOn n y) : IntOn m y :=
  fun v hv => hy v (lt_of_lt_of_le hv h)
theorem intOn_res {n : ℕ} (y : ℕ → ℝ) (hy : IntOn n y) : IsIntegralVector (res n y) := by
  intro i; obtain ⟨z, hz⟩ := hy i i.2; exact ⟨z, by simp [res, hz]⟩
theorem bounds_of_inP {X : Functional} {y : ℕ → ℝ} (hy : InP X y) {v : ℕ} (hv : v < X.dim) :
    0 ≤ y v ∧ y v ≤ 1 := by
  have := coord_nonneg (n := X.dim) hy.1 v
  rwa [coord_res y hv] at this
theorem zero_one_of {X : Functional} {y : ℕ → ℝ} (hy : InP X y) (hi : IntOn X.dim y) {v : ℕ}
    (hv : v < X.dim) : y v = 0 ∨ y v = 1 :=
  int01 (hi v hv) (bounds_of_inP hy hv).1 (bounds_of_inP hy hv).2
theorem Wsum_congr (u w : List ℕ) {y y' : ℕ → ℝ} (h : ∀ v ∈ u, y' v = y v) (hu : u.length = w.length) :
    Wsum u w y' = Wsum u w y := by
  unfold Wsum
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  rw [h _ (by rw [getElem!_pos u t (by omega)]; exact List.getElem_mem _)]
theorem encR_congr (u w : List ℕ) (K : ℕ) {y y' : ℕ → ℝ} (h : ∀ v ∈ u, y' v = y v)
    (hu : u.length = w.length) : encR u w K y' = encR u w K y := by
  unfold encR; rw [Wsum_congr u w h hu]
theorem evalL_coord (c : IntLinear) {n : ℕ} (y : ℕ → ℝ) (hc : ∀ uz ∈ c, uz.1 < n) :
    evalLinear c (res n y) = evalL c y := by
  unfold evalLinear evalL
  congr 1
  apply List.map_congr_left
  intro uz huz
  rw [coord_res y (hc uz huz)]
theorem evalLinear_eq (c : IntLinear) {n : ℕ} (x : Fin n → ℝ) : evalLinear c x = evalL c (coord x) := rfl
section L20
variable {X0 : Functional} {u w : List ℕ} {K : ℕ}
structure H20 (X0 : Functional) (u w : List ℕ) (K : ℕ) : Prop where
  valid : X0.Valid
  hw : 1 ≤ w.length
  hu : u.length = w.length
  hlt : ∀ v ∈ u, v < X0.dim
  hK : 1 ≤ K
theorem L20_struct (h : H20 X0 u w K) :
    (extendResidue X0 u w K).model.Valid ∧ Ext X0 (extendResidue X0 u w K).model ∧
    (extendResidue X0 u w K).digits.length = residueBits K ∧
    (∀ v ∈ (extendResidue X0 u w K).digits, v ∈ (extendResidue X0 u w K).model.outputIDs) ∧
    (∀ uz ∈ (extendResidue X0 u w K).quotient, uz.1 < (extendResidue X0 u w K).model.dim) ∧
    (extendResidue X0 u w K).model.gates.length ≤ X0.gates.length + 6 * w.length * residueBits K ∧
    (∀ g ∈ (extendResidue X0 u w K).model.gates.drop X0.gates.length,
      g.inputs.length ≤ 3 ∧ g.outputs ≤ 2) ∧
    (extendResidue X0 u w K).model.fixings.length = X0.fixings.length + 2 * w.length ∧
    (extendResidue X0 u w K).model.gates.length = X0.gates.length + 2 + w.length * (3 * residueBits K + 1) := by
  have H := lemma_20_core X0 u w K h.valid h.hw h.hu h.hlt h.hK
  have E := extendResidue_extra X0 u w K h.hu h.hlt
  simp only at H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := H
  exact ⟨h1, ⟨h2, h3, h4, h5⟩, h8, h9, E.1, h6, h7, E.2.1, E.2.2⟩
theorem digit_lt (h : H20 X0 u w K) {l : ℕ} (hl : l < residueBits K) :
    (extendResidue X0 u w K).digits[l]! < (extendResidue X0 u w K).model.dim := by
  obtain ⟨-, -, h3, h4, -⟩ := L20_struct h
  apply outputIDs_lt
  apply h4
  rw [getElem!_pos _ l (by omega)]; exact List.getElem_mem _
theorem L20_a (h : H20 X0 u w K) {y : ℕ → ℝ} (hy : InP (extendResidue X0 u w K).model y) :
    Wsum u w y = (K : ℝ) * evalL (extendResidue X0 u w K).quotient y +
      ((List.range (residueBits K)).map fun l => (2 : ℝ)^l * y (extendResidue X0 u w K).digits[l]!).sum := by
  have H := lemma_20_core X0 u w K h.valid h.hw h.hu h.hlt h.hK
  simp only at H
  obtain ⟨-, -, -, -, -, -, -, -, -, ha, -⟩ := H
  obtain ⟨-, hE, -, -, hq, -⟩ := L20_struct h
  have := ha _ hy
  rw [evalL_coord _ y hq] at this
  have e1 : ((List.range w.length).map (fun i => ((w[i]! : ℕ) : ℝ) *
      coord (res (extendResidue X0 u w K).model.dim y) u[i]!)).sum = Wsum u w y := by
    unfold Wsum; congr 1; apply List.map_congr_left; intro t ht
    rw [List.mem_range] at ht
    have : u[t]! ∈ u := by rw [getElem!_pos u t (by rw [h.hu]; exact ht)]; exact List.getElem_mem _
    rw [coord_res y (lt_of_lt_of_le (h.hlt _ this) hE.dim_le)]
  have e2 : ((List.range (residueBits K)).map (fun l => (2 : ℝ)^l *
      coord (res (extendResidue X0 u w K).model.dim y) (extendResidue X0 u w K).digits[l]!)).sum =
      ((List.range (residueBits K)).map fun l => (2 : ℝ)^l * y (extendResidue X0 u w K).digits[l]!).sum := by
    congr 1; apply List.map_congr_left; intro l hl
    rw [List.mem_range] at hl
    rw [coord_res y (digit_lt h hl)]
  rw [← e1, this, e2]
theorem L20_b1 (h : H20 X0 u w K) {y : ℕ → ℝ} (hy : InP X0 y) (hi : IntOn X0.dim y) :
    ∃ y', InP (extendResidue X0 u w K).model y' ∧ IntOn (extendResidue X0 u w K).model.dim y' ∧
      ∀ v < X0.dim, y' v = y v := by
  have H := lemma_20_core X0 u w K h.valid h.hw h.hu h.hlt h.hK
  simp only at H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hb⟩ := H
  obtain ⟨⟨x, ⟨hx, hxi, hxe⟩, -⟩, -⟩ := hb (res X0.dim y) hy (intOn_res y hi)
  refine ⟨coord x, (inP_iff _ x).2 hx, (intOn_iff x).2 hxi, fun v hv => ?_⟩
  obtain ⟨hv', e⟩ := hxe ⟨v, hv⟩
  rw [coord_lt x hv', e]; simp [res]
theorem L20_b2 (h : H20 X0 u w K) {y : ℕ → ℝ} (hy : InP (extendResidue X0 u w K).model y)
    (hi : IntOn (extendResidue X0 u w K).model.dim y) :
    ∀ l < residueBits K, y (extendResidue X0 u w K).digits[l]! =
      if Nat.testBit (encR u w K y) l then 1 else 0 := by
  have H := lemma_20_core X0 u w K h.valid h.hw h.hu h.hlt h.hK
  simp only at H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hb⟩ := H
  obtain ⟨-, hE, -⟩ := L20_struct h
  have := (hb (res X0.dim y) (inP_mono h.valid hE hy) (intOn_res y (intOn_mono hE.dim_le hi))).2
    (res _ y) hy (intOn_res y hi) (by
      intro i; exact ⟨lt_of_lt_of_le i.2 hE.dim_le, by simp [res]⟩)
  intro l hl
  have hl2 := this l hl
  rw [coord_res y (digit_lt h hl)] at hl2
  rw [hl2]
  congr 3
  unfold encR
  congr 3
  unfold Wsum; congr 1; apply List.map_congr_left; intro t ht
  rw [List.mem_range] at ht
  have : u[t]! ∈ u := by rw [getElem!_pos u t (by rw [h.hu]; exact ht)]; exact List.getElem_mem _
  rw [coord_res y (h.hlt _ this)]
end L20
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem map_getElem!_range (p : List ℕ) : (List.range p.length).map (fun j => p[j]!) = p := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact getElem!_pos p n (by simpa using h1)
theorem sum_map_getElem! (p : List ℕ) : ((List.range p.length).map (fun j => p[j]!)).sum = p.sum := by
  rw [map_getElem!_range]
theorem freeInputs_length (a : Params) (i : ℕ) : (a.freeInputs i).length = a.p.sum := by
  simp only [Params.freeInputs, List.length_flatMap, List.length_map, List.length_range]
  exact sum_map_getElem! a.p
theorem freeWeights_length (a : Params) : a.freeWeights.length = a.p.sum := by
  simp only [Params.freeWeights, List.length_flatMap, List.length_map, List.length_range]
  exact sum_map_getElem! a.p
theorem take_sum_add_le (p : List ℕ) {j : ℕ} (hj : j < p.length) :
    (p.take j).sum + p[j]! ≤ p.sum := by
  have h1 : (p.take (j+1)).sum = (p.take j).sum + p[j]! := by
    rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hj, getElem!_pos p j hj]; simp
  have h2 := List.sum_take_add_sum_drop p (j+1)
  omega
theorem freeID_lt (a : Params) {i j v : ℕ} (hi : i < a.m) (hj : j < a.p.length) (hv : v < a.p[j]!) :
    a.freeID i j v < a.m * a.p.sum := by
  unfold Params.freeID
  have := take_sum_add_le a.p hj
  have : (i + 1) * a.p.sum ≤ a.m * a.p.sum := Nat.mul_le_mul_right _ hi
  nlinarith
theorem mem_freeInputs (a : Params) (i : ℕ) {v : ℕ} :
    v ∈ a.freeInputs i ↔ ∃ j < a.p.length, ∃ w < a.p[j]!, a.freeID i j w = v := by
  simp [Params.freeInputs]
theorem freeInputs_lt (a : Params) {i : ℕ} (hi : i < a.m) {v : ℕ} (hv : v ∈ a.freeInputs i) :
    v < a.m * a.p.sum := by
  obtain ⟨j, hj, w, hw, rfl⟩ := (mem_freeInputs a i).1 hv
  exact freeID_lt a hi hj hw
theorem prod_pos (a : Params) (ha : a.Valid) : 1 ≤ a.prod := by
  unfold Params.prod
  have : ∀ q ∈ a.p, 1 ≤ q := fun q hq => le_trans (by norm_num) (ha.2.2.2.2.1 q hq)
  exact Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (fun h0 => by have := this 0 h0; omega))
theorem p_ne_nil (a : Params) (ha : a.Valid) : a.p ≠ [] := by
  intro h
  have h1 := ha.2.2.2.2.2.2.1
  have h2 := ha.2.2.1
  simp [Params.prod, h] at h1
  have : 2 ≤ 2 ^ a.h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a.h := Nat.pow_le_pow_right (by norm_num) h2
  omega
theorem psum_pos (a : Params) (ha : a.Valid) : 1 ≤ a.p.sum := by
  obtain ⟨q, t, e⟩ := List.exists_cons_of_ne_nil (p_ne_nil a ha)
  have := ha.2.2.2.2.1 q (by rw [e]; simp)
  rw [e, List.sum_cons]; omega
theorem two_pow_residueBits (K : ℕ) (hK : 1 ≤ K) : 2 * K ≤ 2 ^ residueBits K := by
  unfold residueBits
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 * K - 1)
  omega
theorem lt_two_pow_residueBits (K : ℕ) (hK : 1 ≤ K) : K < 2 ^ residueBits K := by
  have := two_pow_residueBits K hK; omega
theorem h_lt_bits (a : Params) (ha : a.Valid) : a.h < residueBits a.prod := by
  have h1 := ha.2.2.2.2.2.2.1
  have h2 := lt_two_pow_residueBits a.prod (prod_pos a ha)
  have : 2 ^ a.h < 2 ^ residueBits a.prod := lt_of_le_of_lt h1 h2
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
theorem residueBits_le (K : ℕ) (hK : 1 ≤ K) : residueBits K ≤ Nat.log 2 K + 2 := by
  unfold residueBits
  have : Nat.log 2 (2 * K - 1) ≤ Nat.log 2 (2 * K) := Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 (2 * K) = Nat.log 2 K + 1 := by
    rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
  omega
theorem encR_lt (u w : List ℕ) (K : ℕ) (hK : 1 ≤ K) (y : ℕ → ℝ) : encR u w K y < K := by
  unfold encR
  have h1 := Int.emod_lt_of_pos ⌊Wsum u w y⌋ (by exact_mod_cast hK : (0 : ℤ) < K)
  have h2 := Int.emod_nonneg ⌊Wsum u w y⌋ (by exact_mod_cast (by omega : K ≠ 0) : (K : ℤ) ≠ 0)
  omega
theorem bitsum (N L : ℕ) :
    ((List.range L).map fun l => (2 : ℝ)^l * (if Nat.testBit N l then 1 else 0)).sum = ((N % 2^L : ℕ) : ℝ) := by
  induction L with
  | zero => simp [Nat.mod_one]
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.mod_pow_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ L) with h | h <;> simp [h]
theorem bits_high_zero {N L h : ℕ} (hN : N < 2 ^ L) (hz : ∀ l, h ≤ l → l < L → Nat.testBit N l = false) :
    N < 2 ^ h := by
  apply Nat.lt_pow_two_of_testBit
  intro l hl
  by_cases hlL : l < L
  · exact hz l hl hlL
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num) (by omega)))
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem off_mono (p : List ℕ) {j j' : ℕ} (h : j ≤ j') : (p.take j).sum ≤ (p.take j').sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.sum_append]; omega
theorem off_succ (p : List ℕ) {j : ℕ} (hj : j < p.length) : (p.take (j+1)).sum = (p.take j).sum + p[j]! := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hj, getElem!_pos p j hj]; simp
theorem off_inj (p : List ℕ) {j j' v v' : ℕ} (hj : j < p.length) (hj' : j' < p.length)
    (hv : v < p[j]!) (hv' : v' < p[j']!) (h : (p.take j).sum + v = (p.take j').sum + v') :
    j = j' ∧ v = v' := by
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · have := off_mono p (Nat.succ_le_of_lt hlt); rw [off_succ p hj] at this; omega
  · omega
  · have := off_mono p (Nat.succ_le_of_lt hgt); rw [off_succ p hj'] at this; omega
theorem freeID_inj (a : Params) {i i' j j' v v' : ℕ} (hj : j < a.p.length)
    (hj' : j' < a.p.length) (hv : v < a.p[j]!) (hv' : v' < a.p[j']!)
    (h : a.freeID i j v = a.freeID i' j' v') : i = i' ∧ j = j' ∧ v = v' := by
  unfold Params.freeID at h
  have h1 := take_sum_add_le a.p hj
  have h2 := take_sum_add_le a.p hj'
  have hS : 0 < a.p.sum := by omega
  have e1 : (a.freeID i j v) / a.p.sum = i := by
    unfold Params.freeID
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt (by omega)]; simp
  have e2 : (a.freeID i' j' v') / a.p.sum = i' := by
    unfold Params.freeID
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt (by omega)]; simp
  unfold Params.freeID at e1 e2
  rw [h] at e1
  have hii : i = i' := e1.symm.trans e2
  subst hii
  have := off_inj a.p hj hj' hv hv' (by omega)
  exact ⟨rfl, this⟩
theorem mem_choice (a : Params) (i j u : ℕ) :
    u ∈ ((List.range a.p[j]!).map (a.freeID i j)).toFinset ↔ ∃ v < a.p[j]!, a.freeID i j v = u := by
  simp
theorem base0_valid (a : Params) : (base0 a).Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I hI u hu
    simp only [base0, choicesOf, List.mem_flatMap, List.mem_range, List.mem_map] at hI
    obtain ⟨i, hi, j, hj, rfl⟩ := hI
    obtain ⟨v, hv, rfl⟩ := (mem_choice a i j u).1 hu
    exact freeID_lt a hi hj hv
  · simp only [base0, choicesOf]
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_range).imp_of_mem ?_
      intro j j' hj hj' hlt
      rw [Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨v, hv, rfl⟩ := (mem_choice a i j u).1 h1
      obtain ⟨v', hv', e⟩ := (mem_choice a i j' _).1 h2
      have := freeID_inj a (List.mem_range.1 hj') (List.mem_range.1 hj) hv' hv e
      omega
    · refine (List.pairwise_lt_range).imp_of_mem ?_
      intro i i' _ _ hlt I hI J hJ
      simp only [List.mem_map, List.mem_range] at hI hJ
      obtain ⟨j, hj, rfl⟩ := hI
      obtain ⟨j', hj', rfl⟩ := hJ
      rw [Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨v, hv, rfl⟩ := (mem_choice a i j u).1 h1
      obtain ⟨v', hv', e⟩ := (mem_choice a i' j' _).1 h2
      have := freeID_inj a hj' hj hv' hv e
      omega
  · intro j hj; simp [base0] at hj
  · intro ub hub; simp [base0] at hub
theorem base0_dim (a : Params) : (base0 a).dim = a.m * a.p.sum := by simp [base0, Functional.dim]
theorem base0_free (a : Params) : (base0 a).free = a.m * a.p.sum := rfl
theorem choice_row (a : Params) {X : Functional} (_hX : X.Valid) (hE : Ext (base0 a) X) {y : ℕ → ℝ}
    (hy : InP X y) {i j : ℕ} (hi : i < a.m) (hj : j < a.p.length) :
    ((List.range a.p[j]!).map fun v => y (a.freeID i j v)).sum = 1 := by
  have hT : ((List.range a.p[j]!).map (a.freeID i j)).toFinset.image (fun u => (⟨u,true⟩ : Literal)) ∈
      (functionalExact X).clauses := by
    rw [functionalExact_clauses]
    simp only [List.mem_append, List.mem_map]
    refine Or.inl (Or.inl ⟨_, ?_, rfl⟩)
    rw [hE.2.1]
    simp only [base0, choicesOf, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, hi, j, hj, rfl⟩
  have := hy.2 _ hT
  rw [Finset.sum_image (by intro x _ y _ h; simpa using h)] at this
  have hd : (base0 a).dim ≤ X.dim := hE.dim_le
  rw [base0_dim] at hd
  rw [List.sum_toFinset _ (List.Nodup.map_on (by
      intro v hv v' hv' e
      exact (freeID_inj a hj hj (List.mem_range.1 hv) (List.mem_range.1 hv') e).2.2)
      List.nodup_range)] at this
  rw [← this, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v hv
  simp only [Function.comp_apply]
  change y (a.freeID i j v) = @literalValue X.dim (res X.dim y) ⟨a.freeID i j v, true⟩
  rw [literalValue_pos, coord_res y (lt_of_lt_of_le (freeID_lt a hi hj (List.mem_range.1 hv)) hd)]
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
noncomputable def cR (R : List (List ℕ)) (h : ℕ) (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((List.range h).map fun l => (2 : ℝ)^l * y ((R[i]!).getD l 0)).sum
def Inv2 (a : Params) (n : ℕ) : Prop :=
  (st2 a n).1.Valid ∧ Ext (base0 a) (st2 a n).1 ∧ (st2 a n).2.1.length = n ∧ (st2 a n).2.2.length = n ∧
  (∀ i < n, ((st2 a n).2.1[i]!).length = residueBits a.prod ∧
    (∀ v ∈ (st2 a n).2.1[i]!, v < (st2 a n).1.dim)) ∧
  (∀ y, InP (st2 a n).1 y → ∀ i < n,
     cR (st2 a n).2.1 a.h y i = Wsum (a.freeInputs i) a.freeWeights y - a.prod * evalL (st2 a n).2.2[i]! y) ∧
  (∀ y, InP (st2 a n).1 y → IntOn (st2 a n).1.dim y → ∀ i < n,
     encR (a.freeInputs i) a.freeWeights a.prod y < 2 ^ a.h ∧
     ∀ l < residueBits a.prod, y ((st2 a n).2.1[i]!)[l]! =
       if Nat.testBit (encR (a.freeInputs i) a.freeWeights a.prod y) l then 1 else 0) ∧
  (∀ y, InP (base0 a) y → IntOn (base0 a).dim y →
     (∀ i < n, encR (a.freeInputs i) a.freeWeights a.prod y < 2 ^ a.h) →
     ∃ y', InP (st2 a n).1 y' ∧ IntOn (st2 a n).1.dim y' ∧ ∀ v < (base0 a).dim, y' v = y v) ∧
  (st2 a n).1.gates.length ≤ n * (6 * a.p.sum * residueBits a.prod) ∧
  (∀ g ∈ (st2 a n).1.gates, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2) ∧
  (st2 a n).1.fixings.length ≤ (st2 a n).1.gates.length
theorem inv2_zero (a : Params) : Inv2 a 0 := by
  refine ⟨base0_valid a, Ext.refl _, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
    fun y _ i hi => absurd hi (Nat.not_lt_zero _), fun y _ _ i hi => absurd hi (Nat.not_lt_zero _),
    fun y hy hi _ => ⟨y, hy, hi, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  · simp [st2, base0]
  · simp [st2, base0]
  · simp [st2, base0]
theorem getElem!_append_left' {α : Type} [Inhabited α] (R S : List α) {i : ℕ} (hi : i < R.length) :
    (R ++ S)[i]! = R[i]! := by
  rw [getElem!_pos (R ++ S) i (by simp; omega), getElem!_pos R i hi, List.getElem_append_left]
theorem getElem!_append_single {α : Type} [Inhabited α] (R : List α) (d : α) :
    (R ++ [d])[R.length]! = d := by
  rw [getElem!_pos (R ++ [d]) R.length (by simp)]; simp
theorem st2_succ (a : Params) (n : ℕ) : st2 a (n+1) = st2Step a (st2 a n) n := by
  simp only [st2, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem getD_eq_getElem! (d : List ℕ) {l : ℕ} (hl : l < d.length) : d.getD l 0 = d[l]! := by
  rw [List.getD_eq_getElem _ _ hl, getElem!_pos d l hl]
theorem split_sum (f : ℕ → ℝ) {h L : ℕ} (hhL : h ≤ L) (hz : ∀ l, h ≤ l → l < L → f l = 0) :
    ((List.range L).map f).sum = ((List.range h).map f).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hhL
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  have : ((List.range d).map (f ∘ fun x => h + x)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz'
    simp only [List.mem_map, List.mem_range, Function.comp_apply] at hz'
    obtain ⟨l, hl, rfl⟩ := hz'
    exact hz _ (by omega) (by omega)
  rw [this, add_zero]
theorem inv2_succ (a : Params) (ha : a.Valid) {n : ℕ} (hn : n < a.m) (I : Inv2 a n) : Inv2 a (n+1) := by
  obtain ⟨Iv, Ie, IRl, IQl, ID, IA, IB1, IB2, IG, IS, IF⟩ := I
  set Z := (st2 a n).1 with hZ
  set R := (st2 a n).2.1 with hR
  set Q := (st2 a n).2.2 with hQ
  have hS := psum_pos a ha
  have hP := prod_pos a ha
  have hhL := h_lt_bits a ha
  have H : H20 Z (a.freeInputs n) a.freeWeights a.prod :=
    ⟨Iv, by rw [freeWeights_length]; exact hS, by rw [freeInputs_length, freeWeights_length],
     fun v hv => lt_of_lt_of_le (freeInputs_lt a hn hv) (by rw [← base0_dim]; exact Ie.dim_le), hP⟩
  obtain ⟨Ev, EE, Edl, Edo, Eq, Egl, Egs, Efl, Egl'⟩ := L20_struct H
  set E := extendResidue Z (a.freeInputs n) a.freeWeights a.prod with hEdef
  set L := residueBits a.prod with hL
  set F := (E.digits.drop a.h).map (fun u => (u, false)) with hF
  have hFo : ∀ ub ∈ F, ub.1 ∈ E.model.outputIDs := by
    intro ub hub
    simp only [hF, List.mem_map] at hub
    obtain ⟨v, hv, rfl⟩ := hub
    exact Edo v (List.mem_of_mem_drop hv)
  have hFlt : ∀ ub ∈ F, ub.1 < E.model.dim := fun ub hub => outputIDs_lt _ (hFo ub hub)
  have hFmem : ∀ l, a.h ≤ l → l < L → (E.digits[l]!, false) ∈ F := by
    intro l h1 h2
    simp only [hF, List.mem_map, Prod.mk.injEq, and_true]
    refine ⟨E.digits[l]!, ?_, rfl⟩
    rw [getElem!_pos _ l (by omega)]
    have : E.digits[l] = (E.digits.drop a.h)[l - a.h]'(by simp; omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [this]; exact List.getElem_mem _
  have e1 : st2 a (n+1) = (fixAll E.model F, R ++ [E.digits], Q ++ [E.quotient]) := by
    rw [st2_succ]; rfl
  have hZ'v : (fixAll E.model F).Valid := fixAll_valid Ev F hFo
  have hEZ' : Ext E.model (fixAll E.model F) := Ext.fixAll _ _
  have hdimZ' : (fixAll E.model F).dim = E.model.dim := fixAll_dim _ _
  have hZE : Z.dim ≤ E.model.dim := EE.dim_le
  have inZ' : ∀ y, InP (fixAll E.model F) y → InP E.model y ∧ ∀ l, a.h ≤ l → l < L → y E.digits[l]! = 0 := by
    intro y hy
    rw [inP_fixAll _ _ hFlt] at hy
    exact ⟨hy.1, fun l h1 h2 => by simpa using hy.2 _ (hFmem l h1 h2)⟩
  have hRn : (R ++ [E.digits])[n]! = E.digits := by rw [← IRl]; exact getElem!_append_single _ _
  have hQn : (Q ++ [E.quotient])[n]! = E.quotient := by rw [← IQl]; exact getElem!_append_single _ _
  rw [Inv2, e1]
  dsimp only
  refine ⟨hZ'v, Ie.trans (EE.trans hEZ'), by simp [IRl], by simp [IQl], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [getElem!_append_left' _ _ (by omega)]
      exact ⟨(ID i hi).1, fun v hv => by rw [hdimZ']; exact lt_of_lt_of_le ((ID i hi).2 v hv) hZE⟩
    · rw [hRn]
      exact ⟨Edl, fun v hv => by rw [hdimZ']; exact outputIDs_lt _ (Edo v hv)⟩
  · 
    intro y hy i hi
    obtain ⟨hyE, hy0⟩ := inZ' y hy
    have hyZ : InP Z y := inP_mono Iv EE hyE
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have := IA y hyZ i hi
      unfold cR at this ⊢
      rw [getElem!_append_left' _ _ (by omega), getElem!_append_left' _ _ (by omega)]
      exact this
    · unfold cR
      rw [hRn, hQn]
      have ha' := L20_a H hyE
      rw [split_sum _ hhL.le (fun l h1 h2 => by rw [hy0 l h1 h2, mul_zero])] at ha'
      rw [ha']
      have : ((List.range a.h).map fun l => (2 : ℝ)^l * y (E.digits.getD l 0)) =
          ((List.range a.h).map fun l => (2 : ℝ)^l * y E.digits[l]!) := by
        apply List.map_congr_left; intro l hl
        rw [getD_eq_getElem! _ (by rw [Edl]; exact lt_trans (List.mem_range.1 hl) hhL)]
      rw [this]; ring
  · 
    intro y hy hint i hi
    obtain ⟨hyE, hy0⟩ := inZ' y hy
    have hintE : IntOn E.model.dim y := by rw [← hdimZ']; exact hint
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have := IB1 y (inP_mono Iv EE hyE) (intOn_mono hZE hintE) i hi
      rw [getElem!_append_left' _ _ (by omega)]
      exact this
    · rw [hRn]
      have hb := L20_b2 H hyE hintE
      refine ⟨?_, hb⟩
      apply bits_high_zero (lt_of_lt_of_le (encR_lt _ _ _ hP y)
        (le_of_lt (lt_two_pow_residueBits _ hP)))
      intro l h1 h2
      have := hb l h2
      rw [hy0 l h1 h2] at this
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      rw [hc] at this; norm_num at this
  · 
    intro y hy hint henc
    obtain ⟨y1, hy1, hi1, ha1⟩ := IB2 y hy hint (fun i hi => henc i (by omega))
    obtain ⟨y2, hy2, hi2, ha2⟩ := L20_b1 H hy1 hi1
    have hagree : ∀ v < (base0 a).dim, y2 v = y v := fun v hv =>
      (ha2 v (lt_of_lt_of_le hv Ie.dim_le)).trans (ha1 v hv)
    refine ⟨y2, ?_, by rw [hdimZ']; exact hi2, hagree⟩
    rw [inP_fixAll _ _ hFlt]
    refine ⟨hy2, fun ub hub => ?_⟩
    simp only [hF, List.mem_map] at hub
    obtain ⟨v, hv, rfl⟩ := hub
    simp only [Bool.false_eq_true, if_false]
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hv
    rw [List.getElem_drop]
    have hlL : a.h + l < L := by rw [List.length_drop] at hl; rw [← Edl]; omega
    have hb : y2 E.digits[a.h + l]! = if Nat.testBit (encR (a.freeInputs n) a.freeWeights a.prod y2) (a.h + l)
        then 1 else 0 := L20_b2 H hy2 hi2 (a.h + l) hlL
    rw [getElem!_pos E.digits _ (by omega)] at hb
    rw [hb]
    have hency : encR (a.freeInputs n) a.freeWeights a.prod y2 =
        encR (a.freeInputs n) a.freeWeights a.prod y := by
      apply encR_congr _ _ _ _ (by rw [freeInputs_length, freeWeights_length])
      intro v hv
      exact hagree v (by rw [base0_dim]; exact freeInputs_lt a hn hv)
    rw [hency, Nat.testBit_lt_two_pow (lt_of_lt_of_le (henc n (by omega))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp
  · 
    rw [fixAll_gates]
    have : 6 * a.freeWeights.length * L = 6 * a.p.sum * L := by rw [freeWeights_length]
    rw [this] at Egl
    nlinarith
  · 
    intro g hg
    rw [fixAll_gates] at hg
    rw [← List.take_append_drop Z.gates.length E.model.gates, EE.2.2.1] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact IS g hg
    · exact Egs g hg
  · 
    rw [fixAll_fixings, fixAll_gates, List.length_append, Efl, Egl', freeWeights_length]
    have hFl : F.length ≤ L := by simp [hF, Edl]
    have : L ≤ 3 * L * a.p.sum := by nlinarith
    nlinarith
theorem inv2_all (a : Params) (ha : a.Valid) : ∀ n ≤ a.m, Inv2 a n := by
  intro n
  induction n with
  | zero => intro _; exact inv2_zero a
  | succ n ih => intro hn; exact inv2_succ a ha (by omega) (ih (by omega))
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp); intro i h1 h2; simp
theorem wsum_pairs (Q : List (ℕ × ℕ)) (y : ℕ → ℝ) :
    Wsum (Q.map Prod.snd) (Q.map Prod.fst) y = (Q.map fun q => ((q.1 : ℕ) : ℝ) * y q.2).sum := by
  unfold Wsum
  congr 1
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range, List.length_map] at h1 ⊢
  rw [getElem!_pos _ t (by simpa using h1), getElem!_pos _ t (by simpa using h1)]
  simp
theorem sum_flatMap_map {α β : Type} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map fun i => ((f i).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]
def Q3 (a : Params) (r : Fin a.r) : List (ℕ × ℕ) :=
  (List.finRange a.m).flatMap fun i => (List.range a.h).map fun l =>
    ((((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat, ((residueStageTwo a).rho[i.val]!).getD l 0)
theorem insOf_eq (a : Params) (r : Fin a.r) : insOf a = (Q3 a r).map Prod.snd := by
  unfold insOf Q3
  rw [← map_val_finRange a.m, List.flatMap_map, List.map_flatMap]
  congr 1; funext i; simp [Function.comp_def]
theorem wtsOf_eq (a : Params) (r : Fin a.r) : wtsOf a r = (Q3 a r).map Prod.fst := by
  unfold wtsOf Q3
  rw [List.map_flatMap]
  congr 1; funext i; simp [Function.comp_def]
theorem Wsum3 (a : Params) (r : Fin a.r) (y : ℕ → ℝ) :
    Wsum (insOf a) (wtsOf a r) y = ∑ i : Fin a.m, ((List.range a.h).map fun l =>
      (((((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat : ℕ) : ℝ) * y (((residueStageTwo a).rho[i.val]!).getD l 0)).sum := by
  rw [insOf_eq a r, wtsOf_eq a r, wsum_pairs, Q3, sum_flatMap_map, Fin.sum_univ_def]
  simp [Function.comp_def]
theorem insOf_length (a : Params) : (insOf a).length = a.m * a.h := by
  simp [insOf, List.length_flatMap, mul_comm]
theorem wtsOf_length (a : Params) (r : Fin a.r) : (wtsOf a r).length = a.m * a.h := by
  simp [wtsOf, List.length_flatMap, mul_comm]
theorem mem_insOf (a : Params) {v : ℕ} (hv : v ∈ insOf a) :
    ∃ i < a.m, ∃ l < a.h, ((residueStageTwo a).rho[i]!).getD l 0 = v := by
  simpa [insOf] using hv
theorem cR_eq_sum (R : List (List ℕ)) (h : ℕ) (y : ℕ → ℝ) (i : ℕ) :
    cR R h y i = ((List.range h).map fun l => (2 : ℝ)^l * y ((R[i]!).getD l 0)).sum := rfl
theorem cR_int (a : Params) (ha : a.Valid) {y : ℕ → ℝ} (hy : InP (st2 a a.m).1 y)
    (hi : IntOn (st2 a a.m).1.dim y) {i : ℕ} (him : i < a.m) :
    cR (st2 a a.m).2.1 a.h y i = (encR (a.freeInputs i) a.freeWeights a.prod y : ℝ) ∧
    ∀ l < a.h, y (((st2 a a.m).2.1[i]!).getD l 0) =
      if Nat.testBit (encR (a.freeInputs i) a.freeWeights a.prod y) l then 1 else 0 := by
  obtain ⟨-, -, -, -, ID, -, IB1, -⟩ := inv2_all a ha a.m le_rfl
  obtain ⟨henc, hbits⟩ := IB1 y hy hi i him
  have hhL := h_lt_bits a ha
  have hb : ∀ l < a.h, y (((st2 a a.m).2.1[i]!).getD l 0) =
      if Nat.testBit (encR (a.freeInputs i) a.freeWeights a.prod y) l then 1 else 0 := by
    intro l hl
    rw [getD_eq_getElem! _ (by rw [(ID i him).1]; omega)]
    exact hbits l (by omega)
  refine ⟨?_, hb⟩
  unfold cR
  rw [List.map_congr_left (fun l hl => by rw [hb l (List.mem_range.1 hl)]), bitsum,
    Nat.mod_eq_of_lt henc]
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem eq_of_bits {x y L : ℕ} (hx : x < 2 ^ L) (hy : y < 2 ^ L)
    (h : ∀ l < L, Nat.testBit x l = Nat.testBit y l) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases hl : l < L
  · exact h l hl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]
theorem bitsumZ (N L : ℕ) :
    ((List.range L).map fun l => (2 : ℤ)^l * (if Nat.testBit N l then 1 else 0)).sum = ((N % 2^L : ℕ) : ℤ) := by
  induction L with
  | zero => simp [Nat.mod_one]
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.mod_pow_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ L) with h | h <;> simp [h]
theorem listsum_modEq (L : ℕ) (D : ℤ) (f g : ℕ → ℤ) (h : ∀ l, f l ≡ g l [ZMOD D]) :
    ((List.range L).map f).sum ≡ ((List.range L).map g).sum [ZMOD D] := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact ih.add (h L)
theorem listsum_mul_left (L : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    ((List.range L).map fun l => c * f l).sum = c * ((List.range L).map f).sum := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
    simp; ring
theorem weights_mod (a : Params) (r : Fin a.r) (e : Fin a.m → ℕ) (he : ∀ i, e i < 2 ^ a.h) :
    (∑ i : Fin a.m, ((List.range a.h).map fun l =>
        (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)) * (if Nat.testBit (e i) l then 1 else 0)).sum) ≡
      ∑ i : Fin a.m, a.H r i * (e i : ℤ) [ZMOD (a.D : ℤ)] := by
  apply Int.ModEq.sum
  intro i _
  have hb : (e i : ℤ) = ((List.range a.h).map fun l => (2 : ℤ)^l * (if Nat.testBit (e i) l then 1 else 0)).sum := by
    rw [bitsumZ, Nat.mod_eq_of_lt (he i)]
  rw [hb, ← listsum_mul_left]
  apply listsum_modEq
  intro l
  rw [← mul_assoc, mul_comm (a.H r i)]
  exact (Int.mod_modEq _ _).mul_right _
theorem rho_eq (a : Params) : (residueStageTwo a).rho = (st2 a a.m).2.1 := by rw [stageTwo_eq]
theorem model2_eq (a : Params) : (residueStageTwo a).model = (st2 a a.m).1 := by rw [stageTwo_eq]
noncomputable def encI (a : Params) (y : ℕ → ℝ) (i : Fin a.m) : ℕ :=
  encR (a.freeInputs i) a.freeWeights a.prod y
theorem wcast (a : Params) (ha : a.Valid) (r : Fin a.r) (i : Fin a.m) (l : ℕ) :
    (((((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat : ℕ) : ℝ) = ((((2 : ℤ)^l * a.H r i) % (a.D : ℤ) : ℤ) : ℝ) := by
  have hD : (a.D : ℤ) ≠ 0 := by
    have := ha.2.2.2.1; omega
  rw [show ((((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat : ℝ) =
      ((((((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat : ℤ)) : ℝ) by norm_cast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hD)]
theorem Wsum3_int (a : Params) (ha : a.Valid) (r : Fin a.r) {y : ℕ → ℝ} (hy : InP (st2 a a.m).1 y)
    (hi : IntOn (st2 a a.m).1.dim y) :
    Wsum (insOf a) (wtsOf a r) y = ((∑ i : Fin a.m, ((List.range a.h).map fun l =>
        (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)) * (if Nat.testBit (encI a y i) l then 1 else 0)).sum : ℤ) : ℝ) := by
  rw [Wsum3, rho_eq]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  rw [Function.comp_apply, wcast a ha, (cR_int a ha hy hi i.2).2 l (List.mem_range.1 hl)]
  unfold encI
  split_ifs <;> simp
theorem enc3 (a : Params) (ha : a.Valid) (r : Fin a.r) {y : ℕ → ℝ} (hy : InP (st2 a a.m).1 y)
    (hi : IntOn (st2 a a.m).1.dim y) :
    encR (insOf a) (wtsOf a r) a.D y = ((∑ i : Fin a.m, a.H r i * (encI a y i : ℤ)) % (a.D : ℤ)).toNat := by
  unfold encR
  rw [Wsum3_int a ha r hy hi, Int.floor_intCast]
  have := weights_mod a r (encI a y) (fun i => ((inv2_all a ha a.m le_rfl).2.2.2.2.2.2.1 y hy hi i i.2).1)
  rw [this]
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
def Y3 (a : Params) (n : ℕ) : Functional :=
  ((List.finRange a.r).take n).foldl (st3Step a) (residueStageTwo a).model
def Qq (a : Params) (r : Fin a.r) : IntLinear :=
  (List.finRange a.m).flatMap fun i => (List.range a.h).map fun l =>
    (((st2 a a.m).2.1[i.val]!).getD l 0, ((2 : ℤ)^l * a.H r i) / (a.D : ℤ))
theorem listsum_eq_finset (h : ℕ) (f : ℕ → ℝ) :
    ((List.range h).map f).sum = ∑ l ∈ Finset.range h, f l := by
  induction h with
  | zero => simp
  | succ h ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem evalL_append (A B : IntLinear) (y : ℕ → ℝ) : evalL (A ++ B) y = evalL A y + evalL B y := by
  simp [evalL]
theorem evalL_Qq (a : Params) (r : Fin a.r) (y : ℕ → ℝ) :
    evalL (Qq a r) y = ∑ i : Fin a.m, ∑ l ∈ Finset.range a.h,
      ((((2 : ℤ)^l * a.H r i) / (a.D : ℤ) : ℤ) : ℝ) * y (((st2 a a.m).2.1[i.val]!).getD l 0) := by
  unfold evalL Qq
  rw [sum_flatMap_map, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.map_map, listsum_eq_finset]
  rfl
theorem d_nonneg (a : Params) (ha : a.Valid) (r : Fin a.r) : 0 ≤ a.d r :=
  Int.emod_nonneg _ (by have := ha.2.2.2.1; omega)
theorem d_lt (a : Params) (ha : a.Valid) (r : Fin a.r) : a.d r < a.D :=
  Int.emod_lt_of_pos _ (by have := ha.2.2.2.1; omega)
theorem dvd_iff_mod (a : Params) (r : Fin a.r) (e : Fin a.m → ℕ) :
    (a.D : ℤ) ∣ ∑ j : Fin a.m, a.H r j * ((e j : ℤ) - a.t j) ↔
      (∑ j : Fin a.m, a.H r j * (e j : ℤ)) % (a.D : ℤ) = a.d r := by
  have : ∑ j : Fin a.m, a.H r j * ((e j : ℤ) - a.t j) =
      ∑ j : Fin a.m, a.H r j * (e j : ℤ) - ∑ j : Fin a.m, a.H r j * a.t j := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
  rw [this, Params.d, ← Int.modEq_iff_dvd]
  exact ⟨fun h => h.symm, fun h => h.symm⟩
theorem ite01_inj {b c : Bool} (h : ((if b then 1 else 0 : ℝ)) = if c then 1 else 0) : b = c := by
  cases b <;> cases c
  · rfl
  · norm_num at h
  · norm_num at h
  · rfl
def Inv3 (a : Params) (n : ℕ) : Prop :=
  (Y3 a n).Valid ∧ Ext (st2 a a.m).1 (Y3 a n) ∧
  (∃ ζ : Fin a.r → IntLinear, ∀ r : Fin a.r, r.val < n → ∀ y, InP (Y3 a n) y →
    ((∑ i : Fin a.m, (a.H r i : ℝ) * cR (st2 a a.m).2.1 a.h y i) - a.d r) / a.D = evalL (ζ r) y) ∧
  (∀ y, InP (Y3 a n) y → IntOn (Y3 a n).dim y → ∀ r : Fin a.r, r.val < n →
    (a.D : ℤ) ∣ ∑ j : Fin a.m, a.H r j * ((encI a y j : ℤ) - a.t j)) ∧
  (∀ y, InP (st2 a a.m).1 y → IntOn (st2 a a.m).1.dim y →
    (∀ r : Fin a.r, r.val < n → (a.D : ℤ) ∣ ∑ j : Fin a.m, a.H r j * ((encI a y j : ℤ) - a.t j)) →
    ∃ y', InP (Y3 a n) y' ∧ IntOn (Y3 a n).dim y' ∧ ∀ v < (st2 a a.m).1.dim, y' v = y v) ∧
  (Y3 a n).gates.length ≤ (st2 a a.m).1.gates.length + n * (6 * (a.m * a.h) * residueBits a.D) ∧
  (∀ g ∈ (Y3 a n).gates, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2) ∧
  (Y3 a n).fixings.length ≤ (Y3 a n).gates.length
theorem inv3_zero (a : Params) (ha : a.Valid) : Inv3 a 0 := by
  obtain ⟨Iv, -, -, -, -, -, -, -, -, IS, IF⟩ := inv2_all a ha a.m le_rfl
  have hY : Y3 a 0 = (st2 a a.m).1 := by simp [Y3, model2_eq]
  rw [Inv3, hY]
  exact ⟨Iv, Ext.refl _, ⟨fun _ => [], fun r hr => absurd hr (Nat.not_lt_zero _)⟩,
    fun _ _ _ r hr => absurd hr (Nat.not_lt_zero _), fun y hy hi _ => ⟨y, hy, hi, fun _ _ => rfl⟩,
    by simp, IS, IF⟩
theorem Y3_succ (a : Params) {n : ℕ} (hn : n < a.r) : Y3 a (n+1) = st3Step a (Y3 a n) ⟨n, hn⟩ := by
  simp only [Y3, List.take_add_one, List.foldl_append]
  rw [List.getElem?_eq_getElem (by simpa using hn)]
  simp
theorem encI_congr (a : Params) {y y' : ℕ → ℝ} (h : ∀ v < a.m * a.p.sum, y' v = y v) (i : Fin a.m) :
    encI a y' i = encI a y i := by
  unfold encI
  exact encR_congr _ _ _ (fun v hv => h v (freeInputs_lt a i.2 hv))
    (by rw [freeInputs_length, freeWeights_length])
theorem inv3_succ (a : Params) (ha : a.Valid) {n : ℕ} (hn : n < a.r) (I : Inv3 a n) : Inv3 a (n+1) := by
  obtain ⟨Iv, Ie, ⟨ζ, IZ⟩, IB1, IB2, IG, IS, IF⟩ := I
  obtain ⟨I2v, I2e, -, -, I2D, -, -, -, -, -, -⟩ := inv2_all a ha a.m le_rfl
  set r0 : Fin a.r := ⟨n, hn⟩ with hr0
  set Y := Y3 a n with hYdef
  have hD2 := ha.2.2.2.1
  have hm := ha.1
  have hh := ha.2.2.1
  have hhL := h_lt_bits a ha
  have H : H20 Y (insOf a) (wtsOf a r0) a.D := by
    refine ⟨Iv, by rw [wtsOf_length]; nlinarith, by rw [insOf_length, wtsOf_length], ?_, by omega⟩
    intro v hv
    obtain ⟨i, hi, l, hl, rfl⟩ := mem_insOf a hv
    rw [rho_eq]
    have hlen := (I2D i hi).1
    rw [getD_eq_getElem! _ (by omega)]
    refine lt_of_lt_of_le ((I2D i hi).2 _ ?_) Ie.dim_le
    rw [getElem!_pos _ l (by omega)]; exact List.getElem_mem _
  obtain ⟨Wv, WE, Wdl, Wdo, Wq, Wgl, Wgs, Wfl, Wgl'⟩ := L20_struct H
  set W := extendResidue Y (insOf a) (wtsOf a r0) a.D with hWdef
  set LD := residueBits a.D with hLD
  set dn := (a.d r0).toNat with hdn
  set G := (List.range W.digits.length).map (fun l => (W.digits[l]!, Nat.testBit dn l)) with hG
  have hGo : ∀ ub ∈ G, ub.1 ∈ W.model.outputIDs := by
    intro ub hub
    simp only [hG, List.mem_map, List.mem_range] at hub
    obtain ⟨l, hl, rfl⟩ := hub
    apply Wdo; rw [getElem!_pos _ l hl]; exact List.getElem_mem _
  have hGlt : ∀ ub ∈ G, ub.1 < W.model.dim := fun ub hub => outputIDs_lt _ (hGo ub hub)
  have hGmem : ∀ l < LD, (W.digits[l]!, Nat.testBit dn l) ∈ G := by
    intro l hl
    simp only [hG, List.mem_map, List.mem_range]
    exact ⟨l, by omega, rfl⟩
  have e1 : Y3 a (n+1) = fixAll W.model G := by rw [Y3_succ a hn]; rfl
  have hY'v : (fixAll W.model G).Valid := fixAll_valid Wv G hGo
  have hWY' : Ext W.model (fixAll W.model G) := Ext.fixAll _ _
  have hdimY' : (fixAll W.model G).dim = W.model.dim := fixAll_dim _ _
  have hYW : Y.dim ≤ W.model.dim := WE.dim_le
  have hdnD : dn < a.D := by
    have := d_lt a ha r0; have := d_nonneg a ha r0; omega
  have hdnL : dn < 2 ^ LD := lt_trans hdnD (lt_two_pow_residueBits _ (by omega))
  have hdncast : (dn : ℝ) = (a.d r0 : ℝ) := by
    rw [hdn]; exact_mod_cast Int.toNat_of_nonneg (d_nonneg a ha r0)
  have inY' : ∀ y, InP (fixAll W.model G) y → InP W.model y ∧
      ∀ l < LD, y W.digits[l]! = if Nat.testBit dn l then 1 else 0 := by
    intro y hy
    rw [inP_fixAll _ _ hGlt] at hy
    exact ⟨hy.1, fun l hl => hy.2 _ (hGmem l hl)⟩
  have hEZW : Ext (st2 a a.m).1 W.model := Ie.trans WE
  have resid : ∀ y, InP W.model y → IntOn W.model.dim y →
      encR (insOf a) (wtsOf a r0) a.D y =
        ((∑ i : Fin a.m, a.H r0 i * (encI a y i : ℤ)) % (a.D : ℤ)).toNat :=
    fun y hy hi => enc3 a ha r0 (inP_mono I2v hEZW hy) (intOn_mono hEZW.dim_le hi)
  rw [Inv3, e1]
  refine ⟨hY'v, Ie.trans (WE.trans hWY'), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    refine ⟨Function.update ζ r0 (W.quotient ++ Qq a r0), fun r hr y hy => ?_⟩
    obtain ⟨hyW, hyfix⟩ := inY' y hy
    by_cases hrr : r = r0
    · subst hrr
      rw [Function.update_self, evalL_append, evalL_Qq]
      have hA := L20_a H hyW
      rw [List.map_congr_left (fun l hl => by rw [hyfix l (List.mem_range.1 hl)]), bitsum,
        Nat.mod_eq_of_lt hdnL, hdncast] at hA
      have hHc : ∑ i : Fin a.m, (a.H r0 i : ℝ) * cR (st2 a a.m).2.1 a.h y i =
          Wsum (insOf a) (wtsOf a r0) y + a.D * ∑ i : Fin a.m, ∑ l ∈ Finset.range a.h,
            ((((2 : ℤ)^l * a.H r0 i) / (a.D : ℤ) : ℤ) : ℝ) * y (((st2 a a.m).2.1[i.val]!).getD l 0) := by
        rw [Wsum3, rho_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [cR_eq_sum, listsum_eq_finset, listsum_eq_finset, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        rw [wcast a ha]
        have key : ((2 : ℤ)^l * a.H r0 i) = ((2 : ℤ)^l * a.H r0 i) % (a.D : ℤ) +
            (a.D : ℤ) * (((2 : ℤ)^l * a.H r0 i) / (a.D : ℤ)) := by
          have := Int.mul_ediv_add_emod ((2 : ℤ)^l * a.H r0 i) (a.D : ℤ); linarith
        have key' : (2 : ℝ)^l * (a.H r0 i : ℝ) = ((((2 : ℤ)^l * a.H r0 i) % (a.D : ℤ) : ℤ) : ℝ) +
            (a.D : ℝ) * ((((2 : ℤ)^l * a.H r0 i) / (a.D : ℤ) : ℤ) : ℝ) := by
          have := congrArg (fun z : ℤ => (z : ℝ)) key
          push_cast at this ⊢
          linarith
        calc (a.H r0 i : ℝ) * ((2 : ℝ)^l * y (((st2 a a.m).2.1[i.val]!).getD l 0))
            = ((2 : ℝ)^l * (a.H r0 i : ℝ)) * y (((st2 a a.m).2.1[i.val]!).getD l 0) := by ring
          _ = _ := by rw [key']; ring
      rw [hHc, hA]
      have hDpos : (a.D : ℝ) ≠ 0 := by have : (0 : ℝ) < a.D := by exact_mod_cast (by omega : 0 < a.D)
                                       exact ne_of_gt this
      field_simp
      ring
    · rw [Function.update_of_ne hrr]
      have hr' : r.val < n := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
        · exact h
        · exact absurd (Fin.ext h) hrr
      exact IZ r hr' y (inP_mono Iv WE hyW)
  · 
    intro y hy hint r hr
    obtain ⟨hyW, hyfix⟩ := inY' y hy
    have hintW : IntOn W.model.dim y := by rw [← hdimY']; exact hint
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
    · exact IB1 y (inP_mono Iv WE hyW) (intOn_mono hYW hintW) r hr
    · have hrr : r = r0 := Fin.ext hr
      subst hrr
      rw [dvd_iff_mod]
      have hb := L20_b2 H hyW hintW
      have heq : encR (insOf a) (wtsOf a r0) a.D y = dn := by
        apply eq_of_bits (lt_trans (encR_lt _ _ _ (by omega) y) (lt_two_pow_residueBits _ (by omega))) hdnL
        intro l hl
        have h1 := hb l hl
        rw [hyfix l hl] at h1
        exact (ite01_inj h1).symm
      rw [resid y hyW hintW, hdn] at heq
      have h1 := Int.emod_nonneg (∑ i : Fin a.m, a.H r0 i * (encI a y i : ℤ)) (by omega : (a.D : ℤ) ≠ 0)
      have h2 := d_nonneg a ha r0
      omega
  · 
    intro y hy hint hcond
    obtain ⟨y1, hy1, hi1, ha1⟩ := IB2 y hy hint (fun r hr => hcond r (by omega))
    obtain ⟨y2, hy2, hi2, ha2⟩ := L20_b1 H hy1 hi1
    have hagree : ∀ v < (st2 a a.m).1.dim, y2 v = y v := fun v hv =>
      (ha2 v (lt_of_lt_of_le hv Ie.dim_le)).trans (ha1 v hv)
    refine ⟨y2, ?_, by rw [hdimY']; exact hi2, hagree⟩
    rw [inP_fixAll _ _ hGlt]
    refine ⟨hy2, fun ub hub => ?_⟩
    simp only [hG, List.mem_map, List.mem_range] at hub
    obtain ⟨l, hl, rfl⟩ := hub
    have hb : y2 W.digits[l]! = if Nat.testBit (encR (insOf a) (wtsOf a r0) a.D y2) l then 1 else 0 :=
      L20_b2 H hy2 hi2 l (by omega)
    rw [hb]
    have hfree : ∀ v < a.m * a.p.sum, y2 v = y v := fun v hv =>
      hagree v (lt_of_lt_of_le hv (by rw [← base0_dim]; exact I2e.dim_le))
    have hc := (dvd_iff_mod a r0 (encI a y)).1 (hcond r0 (by simp [hr0]))
    have heq : encR (insOf a) (wtsOf a r0) a.D y2 = dn := by
      rw [resid y2 hy2 hi2, hdn]
      simp only [encI_congr a hfree]
      rw [hc]
    rw [heq]
  · 
    rw [fixAll_gates]
    have : 6 * (wtsOf a r0).length * LD = 6 * (a.m * a.h) * LD := by rw [wtsOf_length]
    rw [this] at Wgl
    nlinarith
  · 
    intro g hg
    rw [fixAll_gates] at hg
    rw [← List.take_append_drop Y.gates.length W.model.gates, WE.2.2.1] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact IS g hg
    · exact Wgs g hg
  · 
    rw [fixAll_fixings, fixAll_gates, List.length_append, Wfl, Wgl', wtsOf_length]
    have hGl : G.length = LD := by simp [hG, Wdl]
    rw [hGl]
    have hM : 1 ≤ a.m * a.h := by nlinarith
    have hLDp : 1 ≤ LD := by rw [hLD]; unfold residueBits; omega
    have h1 : a.m * a.h ≤ a.m * a.h * LD := Nat.le_mul_of_pos_right _ hLDp
    have h2 : LD ≤ a.m * a.h * LD := Nat.le_mul_of_pos_left _ hM
    have h3 : (a.m * a.h) * (3 * LD + 1) = 3 * (a.m * a.h * LD) + a.m * a.h := by ring
    rw [h3]
    omega
theorem inv3_all (a : Params) (ha : a.Valid) : ∀ n ≤ a.r, Inv3 a n := by
  intro n
  induction n with
  | zero => intro _; exact inv3_zero a ha
  | succ n ih => intro hn; exact inv3_succ a ha (by omega) (ih (by omega))
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem p_split (p : List ℕ) {j : ℕ} (hj : j < p.length) :
    p = p.take j ++ p[j]! :: p.drop (j+1) := by
  rw [getElem!_pos p j hj]
  conv_lhs => rw [← List.take_append_drop j p]
  rw [List.drop_eq_getElem_cons hj]
theorem coprime_others (p : List ℕ) (hp : p.Pairwise Nat.Coprime) {j : ℕ} (hj : j < p.length) :
    Nat.Coprime p[j]! ((p.take j).prod * (p.drop (j+1)).prod) := by
  have hs := p_split p hj
  rw [hs] at hp
  rw [List.pairwise_append, List.pairwise_cons] at hp
  apply Nat.Coprime.mul_right
  · rw [Nat.coprime_list_prod_right_iff]
    intro n hn
    exact (hp.2.2 n hn p[j]! (by simp)).symm
  · rw [Nat.coprime_list_prod_right_iff]
    exact hp.2.1.1
theorem prod_split (p : List ℕ) {j : ℕ} (hj : j < p.length) :
    p.prod = p[j]! * ((p.take j).prod * (p.drop (j+1)).prod) := by
  conv_lhs => rw [p_split p hj]
  rw [List.prod_append, List.prod_cons]; ring
theorem prod_div (p : List ℕ) {j : ℕ} (hj : j < p.length) (hq : 0 < p[j]!) :
    p.prod / p[j]! = (p.take j).prod * (p.drop (j+1)).prod := by
  rw [prod_split p hj, Nat.mul_div_cancel_left _ hq]
theorem mem_dvd_prod (p : List ℕ) {k : ℕ} (hk : k < p.length) : p[k]! ∣ p.prod := by
  rw [getElem!_pos p k hk]; exact List.dvd_prod (List.getElem_mem hk)
theorem others_dvd (p : List ℕ) (_hp : p.Pairwise Nat.Coprime) {j k : ℕ} (hj : j < p.length)
    (hk : k < p.length) (hjk : k ≠ j) : p[k]! ∣ (p.take j).prod * (p.drop (j+1)).prod := by
  rcases lt_or_gt_of_ne hjk with h | h
  · apply Dvd.dvd.mul_right
    rw [getElem!_pos p k hk]
    apply List.dvd_prod
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp; omega, by simp⟩
  · apply Dvd.dvd.mul_left
    rw [getElem!_pos p k hk]
    apply List.dvd_prod
    rw [List.mem_iff_getElem]
    exact ⟨k - (j+1), by simp; omega, by simp; congr 1; omega⟩
theorem iota_mod (a : Params) (ha : a.Valid) {j k : ℕ} (hj : j < a.p.length) (hk : k < a.p.length) :
    a.iota j % a.p[k]! = if k = j then 1 else 0 := by
  have hp2 : ∀ q ∈ a.p, 2 ≤ q := ha.2.2.2.2.1
  have hq2 : 2 ≤ a.p[j]! := hp2 _ (by rw [getElem!_pos _ j hj]; exact List.getElem_mem _)
  have hk2 : 2 ≤ a.p[k]! := hp2 _ (by rw [getElem!_pos _ k hk]; exact List.getElem_mem _)
  have hco := coprime_others a.p ha.2.2.2.2.2.1 hj
  set q := a.p[j]! with hqdef
  set b := (a.p.take j).prod * (a.p.drop (j+1)).prod with hb
  have hP : a.prod = q * b := prod_split a.p hj
  have hbq : a.prod / q = b := by rw [Params.prod]; exact prod_div a.p hj (by omega)
  have hPpos : (0 : ℤ) < a.prod := by
    have := prod_pos a ha; exact_mod_cast (by omega : 0 < a.prod)
  have hBez : (Nat.gcd b q : ℤ) = b * Nat.gcdA b q + q * Nat.gcdB b q := Nat.gcd_eq_gcd_ab b q
  rw [Nat.Coprime.gcd_eq_one hco.symm] at hBez
  have hiota : (a.iota j : ℤ) = ((b : ℤ) * Nat.gcdA b q) % (a.prod : ℤ) := by
    unfold Params.iota
    simp only []
    rw [← hqdef, hbq]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hPpos))
  have hkP : (a.p[k]! : ℤ) ∣ (a.prod : ℤ) := by exact_mod_cast mem_dvd_prod a.p hk
  apply Int.natCast_inj.mp
  rw [Int.natCast_mod, hiota, Int.emod_emod_of_dvd _ hkP]
  push_cast
  split_ifs with hkj
  · subst hkj
    rw [← hqdef]
    have : (b : ℤ) * Nat.gcdA b q = 1 + q * (- Nat.gcdB b q) := by push_cast at hBez; linarith
    rw [this, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hq2)
  · have hd : (a.p[k]! : ℤ) ∣ b := by exact_mod_cast others_dvd a.p ha.2.2.2.2.2.1 hj hk hkj
    exact Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_right hd _)
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
def QF (a : Params) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range a.p.length).flatMap fun j => (List.range a.p[j]!).map fun v => (a.iota j * v, a.freeID i j v)
theorem Wsum_free (a : Params) (i : ℕ) (y : ℕ → ℝ) :
    Wsum (a.freeInputs i) a.freeWeights y = ((List.range a.p.length).map fun j =>
      ((List.range a.p[j]!).map fun v => ((a.iota j * v : ℕ) : ℝ) * y (a.freeID i j v)).sum).sum := by
  have h1 : a.freeInputs i = (QF a i).map Prod.snd := by
    unfold Params.freeInputs QF; rw [List.map_flatMap]; congr 1; funext j; simp [Function.comp_def]
  have h2 : a.freeWeights = (QF a i).map Prod.fst := by
    unfold Params.freeWeights QF; rw [List.map_flatMap]; congr 1; funext j; simp [Function.comp_def]
  rw [h1, h2, wsum_pairs, QF, sum_flatMap_map]
  simp [Function.comp_def]
theorem listsum_single (n k : ℕ) (hk : k < n) (f : ℕ → ℝ) :
    ((List.range n).map fun v => if v = k then f v else 0).sum = f k := by
  rw [listsum_eq_finset, Finset.sum_ite_eq' (Finset.range n) k f]
  simp [hk]
theorem listsum_singleN (n k : ℕ) (hk : k < n) (f : ℕ → ℕ) :
    ((List.range n).map fun v => if k = v then f v else 0).sum = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · rw [ih h, if_neg (by omega)]; simp
    · have : ((List.range k).map fun v => if k = v then f v else 0).sum = 0 := by
        apply List.sum_eq_zero; intro z hz
        simp only [List.mem_map, List.mem_range] at hz
        obtain ⟨v, hv, rfl⟩ := hz
        rw [if_neg (by omega)]
      rw [this]; simp
theorem listsum_modEqN (L : ℕ) (D : ℕ) (f g : ℕ → ℕ) (h : ∀ l < L, f l ≡ g l [MOD D]) :
    ((List.range L).map f).sum ≡ ((List.range L).map g).sum [MOD D] := by
  induction L with
  | zero => simp; rfl
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (ih (fun l hl => h l (by omega))).add (h L (by omega))
theorem Wsum_sel (a : Params) (i : ℕ) (y : ℕ → ℝ) (A : ℕ → ℕ)
    (hy : ∀ j < a.p.length, ∀ v < a.p[j]!, y (a.freeID i j v) = if v = A j then 1 else 0)
    (hA : ∀ j < a.p.length, A j < a.p[j]!) :
    Wsum (a.freeInputs i) a.freeWeights y = (((List.range a.p.length).map fun j => a.iota j * A j).sum : ℕ) := by
  rw [Wsum_free, Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.1 hj
  rw [List.map_congr_left (fun v hv => by rw [hy j hj' v (List.mem_range.1 hv)])]
  simp only [mul_ite, mul_one, mul_zero]
  rw [listsum_single _ _ (hA j hj')]
  simp
theorem enc_sel (a : Params) (ha : a.Valid) (i : ℕ) (y : ℕ → ℝ) (A : ℕ → ℕ)
    (hy : ∀ j < a.p.length, ∀ v < a.p[j]!, y (a.freeID i j v) = if v = A j then 1 else 0)
    (hA : ∀ j < a.p.length, A j < a.p[j]!) :
    encR (a.freeInputs i) a.freeWeights a.prod y =
      ((List.range a.p.length).map fun j => a.iota j * A j).sum % a.prod ∧
    ∀ k < a.p.length, encR (a.freeInputs i) a.freeWeights a.prod y % a.p[k]! = A k := by
  have hW := Wsum_sel a i y A hy hA
  have e : encR (a.freeInputs i) a.freeWeights a.prod y =
      ((List.range a.p.length).map fun j => a.iota j * A j).sum % a.prod := by
    unfold encR
    rw [hW]
    generalize ((List.range a.p.length).map fun j => a.iota j * A j).sum = N
    rw [Int.floor_natCast, ← Int.natCast_mod, Int.toNat_natCast]
  refine ⟨e, fun k hk => ?_⟩
  have hd : a.p[k]! ∣ a.prod := mem_dvd_prod a.p hk
  rw [e, Nat.mod_mod_of_dvd _ hd]
  have hk2 : 2 ≤ a.p[k]! := ha.2.2.2.2.1 _ (by rw [getElem!_pos _ k hk]; exact List.getElem_mem _)
  have hmod : ((List.range a.p.length).map fun j => a.iota j * A j).sum ≡
      ((List.range a.p.length).map fun j => if k = j then A j else 0).sum [MOD a.p[k]!] := by
    apply listsum_modEqN
    intro j hj
    have h1 : a.iota j ≡ (if k = j then 1 else 0) [MOD a.p[k]!] := by
      unfold Nat.ModEq; rw [iota_mod a ha hj hk]; split_ifs
      · exact (Nat.mod_eq_of_lt (by omega : 1 < a.p[k]!)).symm
      · exact (Nat.zero_mod _).symm
    have := h1.mul_right (A j)
    split_ifs at this ⊢ <;> simpa using this
  rw [hmod, listsum_singleN _ _ hk, Nat.mod_eq_of_lt (hA k hk)]
theorem free_cover (a : Params) (ha : a.Valid) {u : ℕ} (hu : u < a.m * a.p.sum) :
    ∃ i < a.m, ∃ j < a.p.length, ∃ v < a.p[j]!, a.freeID i j v = u := by
  have hS := psum_pos a ha
  have hrem : u % a.p.sum < a.p.sum := Nat.mod_lt _ (by omega)
  have hlen : 0 < a.p.length := List.length_pos_iff.2 (p_ne_nil a ha)
  have hex : ∃ j, u % a.p.sum < (a.p.take (j+1)).sum :=
    ⟨a.p.length, by rw [List.take_of_length_le (by omega)]; exact hrem⟩
  classical
  obtain ⟨j0, hj0, hmin⟩ : ∃ j0, u % a.p.sum < (a.p.take (j0+1)).sum ∧
      ∀ j < j0, ¬ u % a.p.sum < (a.p.take (j+1)).sum :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hj0lt : j0 < a.p.length := by
    by_contra hc
    apply hmin (a.p.length - 1) (by omega)
    rw [show a.p.length - 1 + 1 = a.p.length by omega, List.take_of_length_le le_rfl]
    exact hrem
  have hlow : (a.p.take j0).sum ≤ u % a.p.sum := by
    rcases Nat.eq_zero_or_pos j0 with h | h
    · rw [h]; simp
    · have := hmin (j0 - 1) (by omega)
      rw [show j0 - 1 + 1 = j0 by omega] at this
      omega
  rw [off_succ a.p hj0lt] at hj0
  refine ⟨u / a.p.sum, ?_, j0, hj0lt, u % a.p.sum - (a.p.take j0).sum, by omega, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hu)
  · unfold Params.freeID
    have := Nat.div_add_mod u a.p.sum
    rw [Nat.mul_comm] at this
    omega
theorem inP_base0 (a : Params) {y : ℕ → ℝ} (hb : ∀ v < a.m * a.p.sum, 0 ≤ y v ∧ y v ≤ 1)
    (hrow : ∀ i < a.m, ∀ j < a.p.length, ((List.range a.p[j]!).map fun v => y (a.freeID i j v)).sum = 1) :
    InP (base0 a) y := by
  refine ⟨fun i => ?_, fun T hT => ?_⟩
  · have := i.2
    simp only [res]
    exact hb i (by rw [← base0_dim]; exact this)
  · rw [functionalExact_clauses] at hT
    simp only [base0, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.flatMap_nil, List.range_zero, List.map_nil, List.not_mem_nil, or_false, choicesOf] at hT
    rcases hT with ⟨I, ⟨i, hi, j, hj, rfl⟩, rfl⟩ | ⟨_, hj, _⟩
    swap
    · exact absurd hj (by simp)
    rw [Finset.sum_image (by intro x _ y _ h; simpa using h)]
    rw [List.sum_toFinset _ (List.Nodup.map_on (by
        intro v hv v' hv' e
        exact (freeID_inj a hj hj (List.mem_range.1 hv) (List.mem_range.1 hv') e).2.2)
        List.nodup_range)]
    rw [← hrow i hi j hj, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp_apply]
    change @literalValue (base0 a).dim (res (base0 a).dim y) ⟨a.freeID i j v, true⟩ = _
    rw [literalValue_pos, coord_res y (by rw [base0_dim]; exact freeID_lt a hi hj (List.mem_range.1 hv))]
end ChvatalOneHard398.SAT.L21
namespace ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem foldl_max_ge (L : List ℕ) (init : ℕ) : init ≤ L.foldl max init ∧ ∀ q ∈ L, q ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => simp
  | cons b L ih =>
    obtain ⟨h1, h2⟩ := ih (max init b)
    refine ⟨le_trans (le_max_left _ _) h1, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact le_trans (le_max_right _ _) h1
    · exact h2 q hq
theorem le_pmax (a : Params) {q : ℕ} (hq : q ∈ a.p) : q ≤ a.pmax := (foldl_max_ge a.p 0).2 q hq
theorem clauses_shape {X : Functional} (hX : X.Valid)
    (hg : ∀ g ∈ X.gates, g.inputs.length ≤ 3) (B : ℕ)
    (hc : ∀ I ∈ X.choices, I.Nonempty ∧ I.card ≤ B) :
    (functionalExact X).WellFormed ∧ ∀ T ∈ (functionalExact X).clauses, T.card ≤ max 9 B := by
  have hvars := clauses_vars hX
  have key : ∀ T ∈ (functionalExact X).clauses, T.Nonempty ∧ T.card ≤ max 9 B := by
    intro T hT
    have hT' := hT
    rw [functionalExact_clauses] at hT'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hT'
    rcases hT' with (⟨I, hI, rfl⟩ | ⟨j, hj, hTj⟩) | ⟨ub, hub, rfl⟩
    · obtain ⟨hne, hcard⟩ := hc I hI
      exact ⟨hne.image _, le_trans Finset.card_image_le (le_trans hcard (le_max_right _ _))⟩
    · have hk : X.gates[j]!.inputs.length ≤ 3 := hg _ (by
        rw [getElem!_pos X.gates j hj]; exact List.getElem_mem hj)
      have h8 : 2 ^ X.gates[j]!.inputs.length ≤ 8 := by
        calc 2 ^ X.gates[j]!.inputs.length ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk
          _ = 8 := by norm_num
      simp only [gateRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range, List.mem_singleton] at hTj
      rcases hTj with (rfl | ⟨l, hl, rfl⟩) | ⟨o, ho, rfl⟩
      · refine ⟨?_, ?_⟩
        · simp only [auxRow, List.toFinset_nonempty_iff, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
          exact (Nat.two_pow_pos _).ne'
        · refine le_trans (List.toFinset_card_le _) ?_
          simp only [List.length_map, List.length_range]; omega
      · refine ⟨⟨_, List.mem_toFinset.2 List.mem_cons_self⟩, le_trans (List.toFinset_card_le _) ?_⟩
        simp only [List.length_cons, List.length_map]
        have := List.length_filter_le (fun v => Nat.testBit v l) (List.range (2 ^ X.gates[j]!.inputs.length))
        simp only [List.length_range] at this
        omega
      · refine ⟨⟨_, List.mem_toFinset.2 List.mem_cons_self⟩, le_trans (List.toFinset_card_le _) ?_⟩
        simp only [List.length_cons, List.length_map]
        have := List.length_filter_le (fun v => (X.gates[j]!.table[v]!).getD o false)
          (List.range (2 ^ X.gates[j]!.inputs.length))
        simp only [List.length_range] at this
        omega
    · exact ⟨Finset.singleton_nonempty _, by simp⟩
  exact ⟨fun T hT => ⟨(key T hT).1, hvars T hT⟩, fun T hT => (key T hT).2⟩
theorem geom_sum (h : ℕ) : ((List.range h).map fun l => (2 : ℝ)^l).sum = 2^h - 1 := by
  induction h with
  | zero => simp
  | succ h ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; ring
theorem select01 (n : ℕ) (f : ℕ → ℝ) (h01 : ∀ v < n, f v = 0 ∨ f v = 1)
    (hs : ((List.range n).map f).sum = 1) : ∃ k < n, ∀ v < n, f v = if v = k then 1 else 0 := by
  rw [listsum_eq_finset] at hs
  have hnn : ∀ v ∈ Finset.range n, 0 ≤ f v := fun v hv => by
    rcases h01 v (Finset.mem_range.1 hv) with h | h <;> rw [h] <;> norm_num
  obtain ⟨k, hk, hfk⟩ : ∃ k < n, f k = 1 := by
    by_contra hc
    push Not at hc
    have : ∑ v ∈ Finset.range n, f v = 0 := Finset.sum_eq_zero (fun v hv => by
      rcases h01 v (Finset.mem_range.1 hv) with h | h
      · exact h
      · exact absurd h (hc v (Finset.mem_range.1 hv)))
    linarith
  refine ⟨k, hk, fun v hv => ?_⟩
  split_ifs with hvk
  · rw [hvk, hfk]
  · rcases h01 v hv with h | h
    · exact h
    · exfalso
      have : f v + f k ≤ ∑ v ∈ Finset.range n, f v := by
        rw [← Finset.sum_pair hvk]
        exact Finset.sum_le_sum_of_subset_of_nonneg (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [hv, hk]) (fun z hz _ => hnn z hz)
      linarith
theorem crt_list (L : List ℕ) (hL : L.Pairwise Nat.Coprime) (x y : ℕ)
    (h : ∀ q ∈ L, x ≡ y [MOD q]) : x ≡ y [MOD L.prod] := by
  induction L with
  | nil => simp [Nat.ModEq, Nat.mod_one]
  | cons q L ih =>
    rw [List.pairwise_cons] at hL
    rw [List.prod_cons]
    have hc : Nat.Coprime q L.prod := Nat.coprime_list_prod_right_iff.2 hL.1
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).1
      ⟨h q List.mem_cons_self, ih hL.2 (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))⟩
theorem eq_of_mods (a : Params) (ha : a.Valid) {x y : ℕ} (hx : x < a.prod) (hy : y < a.prod)
    (h : ∀ k < a.p.length, x % a.p[k]! = y % a.p[k]!) : x = y := by
  refine Nat.ModEq.eq_of_lt_of_lt (crt_list a.p ha.2.2.2.2.2.1 x y (fun q hq => ?_)) hx hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  have := h k hk
  rw [getElem!_pos a.p k hk] at this
  exact this
theorem sel_eq (a : Params) (ha : a.Valid) {y : ℕ → ℝ} (hy : InP (base0 a) y)
    (hi : IntOn (base0 a).dim y) {i : ℕ} (him : i < a.m) :
    ∀ j < a.p.length, ∀ v < a.p[j]!, y (a.freeID i j v) =
      if v = encR (a.freeInputs i) a.freeWeights a.prod y % a.p[j]! then 1 else 0 := by
  have hex : ∀ j, ∃ k, j < a.p.length → k < a.p[j]! ∧
      ∀ v < a.p[j]!, y (a.freeID i j v) = if v = k then 1 else 0 := by
    intro j
    by_cases hj : j < a.p.length
    · have h01 : ∀ v < a.p[j]!, y (a.freeID i j v) = 0 ∨ y (a.freeID i j v) = 1 := fun v hv =>
        zero_one_of hy hi (by rw [base0_dim]; exact freeID_lt a him hj hv)
      obtain ⟨k, hk, hk2⟩ := select01 (a.p[j]!) (fun v => y (a.freeID i j v)) h01
        (choice_row a (base0_valid a) (Ext.refl _) hy him hj)
      exact ⟨k, fun _ => ⟨hk, hk2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose A hA using hex
  have hs := (enc_sel a ha i y A (fun j hj => (hA j hj).2) (fun j hj => (hA j hj).1)).2
  intro j hj v hv
  rw [(hA j hj).2 v hv, hs j hj]
theorem model_eq (a : Params) : (residueSystem a).model = Y3 a a.r := by
  rw [system_eq]; unfold Y3; rw [List.take_of_length_le (by simp)]
theorem rhoS_eq (a : Params) : (residueSystem a).rho = (st2 a a.m).2.1 := by
  rw [system_eq]; exact rho_eq a
theorem kappaS_eq (a : Params) : (residueSystem a).kappa = (st2 a a.m).2.2 := by
  rw [system_eq, stageTwo_eq]
theorem inPZ (a : Params) {x : Fin (residueSystem a).model.dim → ℝ}
    (hx : x ∈ functionalPoly (residueSystem a).model) : InP (Y3 a a.r) (coord x) := by
  have := (inP_iff _ x).2 hx
  generalize coord x = y at this ⊢
  rwa [model_eq] at this
theorem intZ (a : Params) {x : Fin (residueSystem a).model.dim → ℝ}
    (hx : CombOpt.ChvatalRank.IsIntegralVector x) : IntOn (Y3 a a.r).dim (coord x) := by
  have := (intOn_iff x).2 hx
  generalize coord x = y at this ⊢
  rwa [model_eq] at this
theorem coord_bounds {n : ℕ} {x : Fin n → ℝ} {S : Set (Fin n → ℝ)} (hS : ∀ z ∈ S, ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hx : x ∈ S) (u : ℕ) : 0 ≤ coord x u ∧ coord x u ≤ 1 := coord_nonneg (hS x hx) u
theorem residueC_eq (a : Params) (x : Fin (residueSystem a).model.dim → ℝ) (i : Fin a.m) :
    residueC a x i = cR (st2 a a.m).2.1 a.h (coord x) i := by
  unfold residueC cR; rw [rhoS_eq]
theorem residueV_eq (a : Params) (x : Fin (residueSystem a).model.dim → ℝ) (i : Fin a.m) :
    residueV a x i = Wsum (a.freeInputs i) a.freeWeights (coord x) := by
  rw [Wsum_free]; rfl
theorem cR_bounds (R : List (List ℕ)) (h : ℕ) {y : ℕ → ℝ} (hy : ∀ u, 0 ≤ y u ∧ y u ≤ 1) (i : ℕ) :
    0 ≤ cR R h y i ∧ cR R h y i ≤ 2^h - 1 := by
  unfold cR
  refine ⟨List.sum_nonneg (fun z hz => ?_), ?_⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hz
    exact mul_nonneg (by positivity) (hy _).1
  · rw [← geom_sum h]
    apply List.sum_le_sum
    intro l _
    have := (hy ((R[i]!).getD l 0)).2
    have h2 : (0 : ℝ) ≤ 2^l := by positivity
    nlinarith
theorem part12 (a : Params) (ha : a.Valid) :
      (∀ x ∈ residuePoly a, ∀ i,
        residueC a x i = residueV a x i - (a.prod : ℝ)*evalLinear ((residueSystem a).kappa[i.val]!) x ∧
        0 ≤ residueC a x i ∧ residueC a x i ≤ (2 : ℝ)^a.h-1) ∧
      (∃ zeta : Fin a.r → IntLinear, ∀ x ∈ residuePoly a, ∀ r,
        ((∑ i, (a.H r i : ℝ)*residueC a x i) - a.d r)/(a.D : ℝ) = evalLinear (zeta r) x) := by
  obtain ⟨I2v, I2e, -, -, -, IA, -⟩ := inv2_all a ha a.m le_rfl
  obtain ⟨-, I3e, ⟨ζ, IZ⟩, -⟩ := inv3_all a ha a.r le_rfl
  refine ⟨fun x hx i => ?_, ⟨ζ, fun x hx r => ?_⟩⟩
  · have hZ := inPZ a hx
    have h2 : InP (st2 a a.m).1 (coord x) := inP_mono I2v I3e hZ
    rw [residueC_eq, residueV_eq, evalLinear_eq, kappaS_eq]
    refine ⟨IA _ h2 i i.2, cR_bounds _ _ (fun u => coord_bounds (fun z hz => hz.1) hx u) _⟩
  · have hZ := inPZ a hx
    simp only [residueC_eq]
    rw [IZ r r.2 _ hZ, evalLinear_eq]
theorem part567 (a : Params) (ha : a.Valid) :
      (functionalExact (residueSystem a).model).WellFormed ∧
      (∀ T ∈ (functionalExact (residueSystem a).model).clauses, T.card ≤ max 9 a.pmax) ∧
      (residueSystem a).model.gates.length ≤ gateBound a := by
  obtain ⟨I2v, I2e, -, -, -, -, -, -, I2G, -⟩ := inv2_all a ha a.m le_rfl
  obtain ⟨I3v, I3e, -, -, -, I3G, I3S, -⟩ := inv3_all a ha a.r le_rfl
  rw [model_eq]
  have hch : (Y3 a a.r).choices = choicesOf a := (I2e.trans I3e).2.1
  have hc : ∀ I ∈ (Y3 a a.r).choices, I.Nonempty ∧ I.card ≤ a.pmax := by
    rw [hch]
    intro I hI
    simp only [choicesOf, List.mem_flatMap, List.mem_range, List.mem_map] at hI
    obtain ⟨i, hi, j, hj, rfl⟩ := hI
    have hq : a.p[j]! ∈ a.p := by rw [getElem!_pos a.p j hj]; exact List.getElem_mem hj
    have h2 := ha.2.2.2.2.1 _ hq
    refine ⟨⟨a.freeID i j 0, (mem_choice a i j _).2 ⟨0, by omega, rfl⟩⟩, ?_⟩
    refine le_trans (List.toFinset_card_le _) ?_
    simp only [List.length_map, List.length_range]
    exact le_pmax a hq
  obtain ⟨hW, hC⟩ := clauses_shape I3v (fun g hg => (I3S g hg).1) a.pmax hc
  refine ⟨hW, hC, ?_⟩
  have hb1 := residueBits_le a.prod (prod_pos a ha)
  have hb2 := residueBits_le a.D (by have := ha.2.2.2.1; omega)
  unfold gateBound
  have e1 : a.m * (6 * a.p.sum * residueBits a.prod) ≤ 6 * a.m * a.p.sum * (Nat.log 2 a.prod + 2) := by
    calc a.m * (6 * a.p.sum * residueBits a.prod) = 6 * a.m * a.p.sum * residueBits a.prod := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb1
  have e2 : a.r * (6 * (a.m * a.h) * residueBits a.D) ≤ 6 * a.r * a.m * a.h * (Nat.log 2 a.D + 2) := by
    calc a.r * (6 * (a.m * a.h) * residueBits a.D) = 6 * a.r * a.m * a.h * residueBits a.D := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb2
  omega
theorem free_le_dim (X : Functional) : X.free ≤ X.dim := Nat.le_add_right _ _
theorem M_free (a : Params) (ha : a.Valid) : (residueSystem a).model.free = a.m * a.p.sum := by
  obtain ⟨-, I2e, -⟩ := inv2_all a ha a.m le_rfl
  obtain ⟨-, I3e, -⟩ := inv3_all a ha a.r le_rfl
  rw [model_eq]; exact (I2e.trans I3e).1
theorem M_valid (a : Params) (ha : a.Valid) : (residueSystem a).model.Valid := by
  obtain ⟨I3v, -⟩ := inv3_all a ha a.r le_rfl
  rw [model_eq]; exact I3v
theorem cand_mem (a : Params) (ha : a.Valid) {x : Fin (residueSystem a).model.dim → ℝ}
    (hx : x ∈ residuePoly a) (hint : CombOpt.ChvatalRank.IsIntegralVector x) :
    (fun i => (encI a (coord x) i : ℤ) - a.t i) ∈ congruenceKernel a.D a.H ∧
      ∀ i, 0 ≤ (encI a (coord x) i : ℤ) ∧ (encI a (coord x) i : ℤ) ≤ (2 : ℤ)^a.h - 1 := by
  obtain ⟨I2v, -, -, -, -, -, IB1, -⟩ := inv2_all a ha a.m le_rfl
  obtain ⟨-, I3e, -, I3B1, -⟩ := inv3_all a ha a.r le_rfl
  have hZ := inPZ a hx
  have hI := intZ a hint
  refine ⟨fun r => I3B1 _ hZ hI r r.2, fun i => ⟨by positivity, ?_⟩⟩
  have := (IB1 _ (inP_mono I2v I3e hZ) (intOn_mono I3e.dim_le hI) i i.2).1
  have h2 : ((encI a (coord x) i : ℕ) : ℤ) < (2 : ℤ)^a.h := by
    unfold encI; exact_mod_cast this
  omega
noncomputable def fmap (a : Params) (ha : a.Valid) :
    integralPoints (residuePoly a) → residueCandidates a := fun x =>
  ⟨fun i => (encI a (coord x.1) i : ℤ), cand_mem a ha x.2.1 x.2.2⟩
theorem fmap_inj (a : Params) (ha : a.Valid) : Function.Injective (fmap a ha) := by
  obtain ⟨I2v, I2e, -⟩ := inv2_all a ha a.m le_rfl
  obtain ⟨-, I3e, -⟩ := inv3_all a ha a.r le_rfl
  have hE := I2e.trans I3e
  intro x x' hxx
  have he : ∀ i : Fin a.m, encI a (coord x.1) i = encI a (coord x'.1) i := fun i => by
    have := congrFun (congrArg Subtype.val hxx) i
    simp only [fmap] at this
    exact_mod_cast this
  have sel := fun (z : integralPoints (residuePoly a)) (i : ℕ) =>
    @sel_eq a ha _ (inP_mono (base0_valid a) hE (inPZ a z.2.1)) (intOn_mono hE.dim_le (intZ a z.2.2)) i
  have hf : ∀ u < a.m * a.p.sum, coord x'.1 u = coord x.1 u := by
    intro u hu
    obtain ⟨i, hi, j, hj, v, hv, rfl⟩ := free_cover a ha hu
    rw [sel x i hi j hj v hv, sel x' i hi j hj v hv]
    have := he ⟨i, hi⟩
    unfold encI at this
    rw [this]
  apply Subtype.ext
  have hl := (lemma19 _ (M_valid a ha)).2 x.1 x.2.1 (fun i => by
    have := x.2.2 ⟨i.val, lt_of_lt_of_le i.2 (free_le_dim _)⟩
    obtain ⟨z, hz⟩ := this
    exact ⟨z, by rw [coord_lt _ (lt_of_lt_of_le i.2 (free_le_dim _)), hz]⟩)
  exact (hl.2 x'.1 x'.2.1 (fun i => hf i.val (by rw [← M_free a ha]; exact i.2))).symm
theorem fmap_surj (a : Params) (ha : a.Valid) : Function.Surjective (fmap a ha) := by
  classical
  obtain ⟨I2v, I2e, -, -, -, -, -, IB2, -⟩ := inv2_all a ha a.m le_rfl
  obtain ⟨-, I3e, -, -, I3B2, -⟩ := inv3_all a ha a.r le_rfl
  rintro ⟨c, hcK, hcB⟩
  have hp0 : ∀ j < a.p.length, 0 < a.p[j]! := fun j hj => by
    have hq : a.p[j]! ∈ a.p := by rw [getElem!_pos a.p j hj]; exact List.getElem_mem hj
    have := ha.2.2.2.2.1 _ hq; omega
  let y0 : ℕ → ℝ := fun u =>
    if ∃ i : Fin a.m, ∃ j < a.p.length, a.freeID i j ((c i).toNat % a.p[j]!) = u then 1 else 0
  have hy0 : ∀ i : Fin a.m, ∀ j < a.p.length, ∀ v < a.p[j]!,
      y0 (a.freeID i j v) = if v = (c i).toNat % a.p[j]! then 1 else 0 := by
    intro i j hj v hv
    by_cases hvk : v = (c i).toNat % a.p[j]!
    · rw [if_pos hvk]; exact if_pos ⟨i, j, hj, by rw [hvk]⟩
    · rw [if_neg hvk]
      refine if_neg ?_
      rintro ⟨i', j', hj', h⟩
      obtain ⟨h1, h2, h3⟩ := freeID_inj a hj' hj (Nat.mod_lt _ (hp0 j' hj')) hv h
      subst h2
      have : i' = i := Fin.ext h1
      subst this
      exact hvk h3.symm
  have hy01 : ∀ u, y0 u = 0 ∨ y0 u = 1 := fun u => by
    by_cases h : ∃ i : Fin a.m, ∃ j < a.p.length, a.freeID i j ((c i).toNat % a.p[j]!) = u
    · right; exact if_pos h
    · left; exact if_neg h
  have hb : ∀ u, 0 ≤ y0 u ∧ y0 u ≤ 1 := fun u => by rcases hy01 u with h | h <;> rw [h] <;> norm_num
  have hint0 : ∀ n, IntOn n y0 := fun n u _ => by
    rcases hy01 u with h | h
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨1, by rw [h]; simp⟩
  have hrow : ∀ i < a.m, ∀ j < a.p.length, ((List.range a.p[j]!).map fun v => y0 (a.freeID i j v)).sum = 1 := by
    intro i hi j hj
    rw [List.map_congr_left (fun v hv => hy0 ⟨i, hi⟩ j hj v (List.mem_range.1 hv))]
    exact listsum_single _ _ (Nat.mod_lt _ (hp0 j hj)) (fun _ => 1)
  have hB0 : InP (base0 a) y0 := inP_base0 a (fun v _ => hb v) hrow
  have hprod := ha.2.2.2.2.2.2.1
  have hc_lt : ∀ i : Fin a.m, (c i).toNat < 2 ^ a.h := fun i => by
    have := hcB i
    have h2 : (2 : ℤ)^a.h = ((2 ^ a.h : ℕ) : ℤ) := by push_cast; rfl
    omega
  have henc : ∀ i : Fin a.m, encI a y0 i = (c i).toNat := fun i => by
    have hs := (enc_sel a ha i y0 (fun j => (c i).toNat % a.p[j]!) (fun j hj v hv => hy0 i j hj v hv)
      (fun j hj => Nat.mod_lt _ (hp0 j hj))).2
    unfold encI
    exact eq_of_mods a ha (encR_lt _ _ _ (prod_pos a ha) _) (by have := hc_lt i; omega)
      (fun k hk => by rw [hs k hk])
  obtain ⟨y1, hy1, hi1, hag1⟩ := IB2 y0 hB0 (hint0 _) (fun i hi => by
    have := henc ⟨i, hi⟩; unfold encI at this; rw [this]; exact hc_lt _)
  have henc1 : ∀ i : Fin a.m, encI a y1 i = (c i).toNat := fun i => by
    rw [encI_congr a (fun v hv => hag1 v (by rw [base0_dim]; exact hv)), henc]
  obtain ⟨y2, hy2, hi2, hag2⟩ := I3B2 y1 hy1 hi1 (fun r _ => by
    have := hcK r
    simp only [henc1]
    convert this using 3 with j
    rw [Int.toNat_of_nonneg (hcB j).1])
  have hm2 : a.m * a.p.sum ≤ (st2 a a.m).1.dim := by
    rw [← base0_dim]; exact I2e.dim_le
  have henc2 : ∀ i : Fin a.m, encI a y2 i = (c i).toNat := fun i => by
    rw [encI_congr a (fun v hv => hag2 v (lt_of_lt_of_le hv hm2)), henc1]
  have hMem : res (residueSystem a).model.dim y2 ∈ residuePoly a := by
    have : InP (residueSystem a).model y2 := by rw [model_eq]; exact hy2
    exact this
  have hInt : CombOpt.ChvatalRank.IsIntegralVector (res (residueSystem a).model.dim y2) := by
    apply intOn_res; rw [model_eq]; exact hi2
  refine ⟨⟨_, hMem, hInt⟩, Subtype.ext (funext fun i => ?_)⟩
  simp only [fmap]
  have hle : a.m * a.p.sum ≤ (residueSystem a).model.dim := by
    rw [← M_free a ha]; exact free_le_dim _
  rw [encI_congr a (fun v hv => coord_res y2 (lt_of_lt_of_le hv hle)), henc2,
    Int.toNat_of_nonneg (hcB i).1]
theorem lemma21 (a : Params) (ha : a.Valid) :
      (∀ x ∈ residuePoly a, ∀ i,
        residueC a x i = residueV a x i - (a.prod : ℝ)*evalLinear ((residueSystem a).kappa[i.val]!) x ∧
        0 ≤ residueC a x i ∧ residueC a x i ≤ (2 : ℝ)^a.h-1) ∧
      (∃ zeta : Fin a.r → IntLinear, ∀ x ∈ residuePoly a, ∀ r,
        ((∑ i, (a.H r i : ℝ)*residueC a x i) - a.d r)/(a.D : ℝ) = evalLinear (zeta r) x) ∧
      Nonempty (integralPoints (residuePoly a) ≃ residueCandidates a) ∧
      residuePoly a = exactOne (functionalExact (residueSystem a).model) ∧
      (functionalExact (residueSystem a).model).WellFormed ∧
      (∀ T ∈ (functionalExact (residueSystem a).model).clauses, T.card ≤ max 9 a.pmax) ∧
      (residueSystem a).model.gates.length ≤ gateBound a := by
  obtain ⟨h1, h2⟩ := part12 a ha
  exact ⟨h1, h2, ⟨Equiv.ofBijective _ ⟨fmap_inj a ha, fmap_surj a ha⟩⟩, rfl, part567 a ha⟩
end ChvatalOneHard398.SAT.L21
open ChvatalOneHard398.SAT
open scoped BigOperators
theorem solution (a : Params) (ha : a.Valid) :
      (∀ x ∈ residuePoly a, ∀ i,
        residueC a x i = residueV a x i - (a.prod : ℝ)*evalLinear ((residueSystem a).kappa[i.val]!) x ∧
        0 ≤ residueC a x i ∧ residueC a x i ≤ (2 : ℝ)^a.h-1) ∧
      (∃ zeta : Fin a.r → IntLinear, ∀ x ∈ residuePoly a, ∀ r,
        ((∑ i, (a.H r i : ℝ)*residueC a x i) - a.d r)/(a.D : ℝ) = evalLinear (zeta r) x) ∧
      Nonempty (integralPoints (residuePoly a) ≃ residueCandidates a) ∧
      residuePoly a = exactOne (functionalExact (residueSystem a).model) ∧
      (functionalExact (residueSystem a).model).WellFormed ∧
      (∀ T ∈ (functionalExact (residueSystem a).model).clauses, T.card ≤ max 9 a.pmax) ∧
      (residueSystem a).model.gates.length ≤ gateBound a :=
  ChvatalOneHard398.SAT.L21.lemma21 a ha
