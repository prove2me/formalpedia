-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.parallel_circuit_product_entries
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T18:59:36.85012+00:00
-- url     : https://prove2.me/submissions/31c2be20-f1fa-496d-bd2c-8168f00dcaf7

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

open QAlgorithms QuantumLTF.Membership Matrix
set_option autoImplicit false
open Thm49Primitives
set_option maxHeartbeats 850000
private def pack {n r L : ℕ} (e : Fin n × Fin r ≃ Fin L) :
    (Fin n → Qubits r) ≃ Qubits L where
  toFun x k := x (e.symm k).1 (e.symm k).2
  invFun x i j := x (e (i,j))
  left_inv x := by funext i j; simp
  right_inv x := by
    funext j
    exact congrArg x (e.apply_symm_apply j)

private def wire {n r L : ℕ} (e : Fin n × Fin r ≃ Fin L) (i : Fin n) : Fin r ↪ Fin L where
  toFun j := e (i,j)
  inj' := fun _ _ h => congrArg Prod.snd (e.injective h)

@[simp] private lemma pack_wire {n r L : ℕ} (e : Fin n × Fin r ≃ Fin L) (i : Fin n)
    (x : Fin n → Qubits r) (j : Fin r) : pack e x (wire e i j) = x i j := by
  change x (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 = _
  rw [e.symm_apply_apply]

private lemma map_unitary {r L : ℕ} (e : Fin r ↪ Fin L) (U : Circuit gates12 r) :
    Circuit.unitary (U.map (Thm49Primitives.GateApp.mapWires e)) = embedOp U.unitary e := by
  induction U with
  | nil => simp [Circuit.unitary, embedOp_one]
  | cons g c ih =>
    simp only [List.map_cons, circuit_unitary_cons]
    rw [ih, embedOp_mul, embedOp_embedOp]
    rfl

private lemma block_entry {n r L : ℕ} (e : Fin n × Fin r ≃ Fin L) (i : Fin n)
    (U : Circuit gates12 r) (x y : Fin n → Qubits r) :
    embedOp U.unitary (wire e i) (pack e x) (pack e y) =
      if ∀ j, j ≠ i → x j = y j then U.unitary (x i) (y i) else 0 := by
  classical
  have hr (k : Fin L) : k ∈ Set.range (wire e i) ↔ (e.symm k).1 = i := by
    constructor
    · rintro ⟨j,rfl⟩
      change (e.symm (e (i,j))).1 = i
      simp
    · intro hk
      refine ⟨(e.symm k).2,?_⟩
      change e (i,(e.symm k).2) = k
      rw [← hk]
      exact e.apply_symm_apply k
  have hoff : (∀ k, k ∉ Set.range (wire e i) → pack e x k = pack e y k) ↔
      ∀ j, j ≠ i → x j = y j := by
    constructor
    · intro h j hj
      funext t
      have hh := h (e (j,t)) (fun he => hj (by simpa using (hr _).mp he))
      simpa only [pack, Equiv.coe_fn_mk, Equiv.symm_apply_apply] using hh
    · intro h k hk
      exact congrFun (h (e.symm k).1 (fun hi => hk ((hr _).mpr hi))) (e.symm k).2
  by_cases h : ∀ j, j ≠ i → x j = y j
  · simp only [embedOp, Matrix.of_apply, if_pos h, if_pos (hoff.mpr h)]
    have hx : pack e x ∘ wire e i = x i := funext (pack_wire e i x)
    have hy : pack e y ∘ wire e i = y i := funext (pack_wire e i y)
    rw [hx,hy]
  · simp only [embedOp, Matrix.of_apply, if_neg h, if_neg (fun h' => h (hoff.mp h'))]

theorem solution
    (n r L : ℕ) (e : Fin n × Fin r ≃ Fin L) (U : Circuit gates12 r) :
    ∃ V : Circuit gates12 L, V.size = n*U.size ∧
      ∀ x y : Fin n → Qubits r,
        V.unitary (fun k => x (e.symm k).1 (e.symm k).2)
          (fun k => y (e.symm k).1 (e.symm k).2) =
          ∏ i : Fin n, U.unitary (x i) (y i) := by
  classical
  have hall (s : Finset (Fin n)) :
      ∃ V : Circuit gates12 L, V.size = s.card*U.size ∧
        ∀ x y : Fin n → Qubits r,
          V.unitary (pack e x) (pack e y) =
            if ∀ j, j ∉ s → x j = y j then ∏ i ∈ s, U.unitary (x i) (y i) else 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨[],by simp [Circuit.size],?_⟩
      intro x y
      have he : pack e x = pack e y ↔ ∀ j, j ∉ (∅ : Finset (Fin n)) → x j = y j := by
        constructor
        · intro h j _
          exact congrFun ((pack e).injective h) j
        · intro h
          exact congrArg (pack e) (funext fun j => h j (by simp))
      change (1 : Matrix (Qubits L) (Qubits L) ℂ) (pack e x) (pack e y) = _
      rw [Matrix.one_apply]
      by_cases h : pack e x = pack e y
      · simp only [if_pos h, if_pos (he.mp h), Finset.prod_empty]
      · simp only [if_neg h, if_neg (fun h' => h (he.mpr h'))]
    | @insert i s hi ih =>
      obtain ⟨C,hC,hentry⟩ := ih
      let B : Circuit gates12 L := U.map (Thm49Primitives.GateApp.mapWires (wire e i))
      refine ⟨C ++ B,?_,?_⟩
      · have hb : B.size = U.size := by simp [B, Circuit.size]
        have hab : Circuit.size (C ++ B) = C.size + B.size := by simp [Circuit.size]
        rw [hab,hb,hC,Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul]
      · intro x y
        rw [circuit_unitary_append, Matrix.mul_apply]
        rw [← Equiv.sum_comp (pack e) (fun k => B.unitary (pack e x) k * C.unitary k (pack e y))]
        let mid : Fin n → Qubits r := fun j => if j = i then y j else x j
        have hB (z : Fin n → Qubits r) : B.unitary (pack e x) (pack e z) =
            if ∀ j, j ≠ i → x j = z j then U.unitary (x i) (z i) else 0 := by
          exact (congrFun (congrFun (map_unitary (wire e i) U) (pack e x)) (pack e z)).trans
            (block_entry e i U x z)
        have hsupport (z : Fin n → Qubits r) (hz : z ≠ mid) :
            B.unitary (pack e x) (pack e z) * C.unitary (pack e z) (pack e y) = 0 := by
          by_cases h1 : ∀ j, j ≠ i → x j = z j
          · by_cases h2 : ∀ j, j ∉ s → z j = y j
            · exfalso
              apply hz
              funext j
              by_cases hj : j = i
              · subst j
                simpa [mid] using h2 i hi
              · simpa [mid,hj] using (h1 j hj).symm
            · rw [hentry,if_neg h2,mul_zero]
          · rw [hB,if_neg h1,zero_mul]
        rw [Finset.sum_eq_single mid]
        · have hbmid : ∀ j, j ≠ i → x j = mid j := fun j hj => by simp [mid,hj]
          have hc : (∀ j, j ∉ s → mid j = y j) ↔ ∀ j, j ∉ insert i s → x j = y j := by
            constructor
            · intro h j hj
              have hh : j ≠ i ∧ j ∉ s := by simpa only [Finset.mem_insert, not_or] using hj
              simpa [mid,hh.1] using h j hh.2
            · intro h j hj
              by_cases hji : j = i
              · simp [mid,hji]
              · simpa [mid,hji] using h j (by simpa only [Finset.mem_insert, not_or] using And.intro hji hj)
          rw [hB,if_pos hbmid,hentry,Finset.prod_insert hi]
          have hprod :
              (∏ j ∈ s, U.unitary (mid j) (y j)) = ∏ j ∈ s, U.unitary (x j) (y j) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hh : j ≠ i := fun ht => hi (ht ▸ hj)
            simp [mid,hh]
          by_cases hh : ∀ j, j ∉ insert i s → x j = y j
          · simp only [if_pos hh, if_pos (hc.mpr hh), mid, if_pos rfl]
            rw [hprod]
          · rw [if_neg hh,if_neg (fun h => hh (hc.mp h)),mul_zero]
        · exact fun z _ hz => hsupport z hz
        · intro h
          exact (h (Finset.mem_univ _)).elim
  obtain ⟨V,hV,hentry⟩ := hall Finset.univ
  refine ⟨V,by simpa using hV,?_⟩
  intro x y
  change V.unitary (pack e x) (pack e y) = _
  simpa using hentry x y
