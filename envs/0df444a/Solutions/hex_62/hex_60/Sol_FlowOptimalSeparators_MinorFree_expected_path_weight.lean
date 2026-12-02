-- Prove2me | solution 1 for FlowOptimalSeparators.MinorFree.expected_path_weight
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:29:50.983996+00:00
-- url     : https://prove2.me/submissions/fe4a467b-4cd8-49ec-9028-d36ad1418d18

import Definitions.hex_26.hex_20.Def_FlowOptimalSeparators_MinorFree_Connectors

set_option autoImplicit false

open FlowOptimalSeparators.MinorFree

namespace A179PathWeight

theorem child_mem_tail {n : ℕ} (C : ConnectorData n) (r : Fin n)
    (hr : C.parent r = none) (k : ℕ) (a : Fin n)
    (hroot : r ∈ ancestorPath C k a) {v u : Fin n}
    (hv : v ∈ ancestorPath C k a) (hvu : C.parent v = some u) :
    u ∈ (ancestorPath C k a).tail := by
  induction k generalizing a with
  | zero => simp [ancestorPath] at hroot
  | succ k ih =>
    cases hpa : C.parent a with
    | none =>
      have hva : v = a := by simpa [ancestorPath, hpa] using hv
      subst v
      simp [hpa] at hvu
    | some b =>
      have hra : r ≠ a := by
        intro e
        subst a
        simp [hr] at hpa
      have hroot' : r ∈ ancestorPath C k b := by
        simpa [ancestorPath, hpa, hra] using hroot
      have hv' : v = a ∨ v ∈ ancestorPath C k b := by
        simpa [ancestorPath, hpa] using hv
      simp only [ancestorPath, hpa, List.tail_cons]
      rcases hv' with rfl | hv'
      · have hub : u = b := by simpa [hpa] using hvu.symm
        subst u
        cases k with
        | zero => simp [ancestorPath] at hroot'
        | succ k => simp [ancestorPath]
      · exact List.mem_of_mem_tail (ih b hroot' hv')

theorem path_nodup {n : ℕ} (C : ConnectorData n) (r : Fin n)
    (hr : C.parent r = none) (k : ℕ) (a : Fin n)
    (hroot : r ∈ ancestorPath C k a) : (ancestorPath C k a).Nodup := by
  induction k generalizing a with
  | zero => simp [ancestorPath]
  | succ k ih =>
    cases hpa : C.parent a with
    | none => simp [ancestorPath, hpa]
    | some b =>
      have hra : r ≠ a := by
        intro e
        subst a
        simp [hr] at hpa
      have hroot' : r ∈ ancestorPath C k b := by
        simpa [ancestorPath, hpa, hra] using hroot
      have htail := ih b hroot'
      have hnot : a ∉ ancestorPath C k b := by
        intro ha
        have hback := child_mem_tail C r hr k b hroot' ha hpa
        cases k with
        | zero => simp [ancestorPath] at ha
        | succ k =>
          simp only [ancestorPath, List.nodup_cons] at htail
          exact htail.1 (by simpa only [ancestorPath, List.tail_cons] using hback)
      simpa [ancestorPath, hpa] using List.nodup_cons.mpr ⟨hnot, htail⟩

theorem weight_as_sum {n : ℕ} (w : Fin n → ℝ) (P : List (Fin n))
    (hP : P.Nodup) :
    vertexWeight w P = ∑ v : Fin n, if v ∈ P then w v else 0 := by
  classical
  unfold vertexWeight
  rw [← List.sum_toFinset w hP]
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp

end A179PathWeight

theorem solution {n : ℕ} (G : Graph n) (C : WideConnector G)
    (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) :
    pathExpectation C w = ∑ v, w v * load C v ∧
    (∑ v, w v * load C v) ≤ treeRadius C w := by
  classical
  rcases C.property with ⟨hrootmem, hrootparent, houtside, hparents,
    hrootpath, hterm, hcard⟩
  have hpath (b : Fin n) (hb : b ∈ C.val.terminals) :
      (ancestorPath C.val n b).Nodup :=
    A179PathWeight.path_nodup C.val C.val.root hrootparent n b (hrootpath b (hterm hb))
  have hsum : (∑ b ∈ C.val.terminals, vertexWeight w (ancestorPath C.val n b)) =
      ∑ v, w v * ((C.val.terminals.filter
        (fun b => v ∈ ancestorPath C.val n b)).card : ℝ) := by
    calc
      _ = ∑ b ∈ C.val.terminals, ∑ v : Fin n,
          if v ∈ ancestorPath C.val n b then w v else 0 := by
        apply Finset.sum_congr rfl
        intro b hb
        exact A179PathWeight.weight_as_sum w _ (hpath b hb)
      _ = ∑ v : Fin n, ∑ b ∈ C.val.terminals,
          if v ∈ ancestorPath C.val n b then w v else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← Finset.sum_filter]
        simp [mul_comm]
  have hid : pathExpectation C w = ∑ v, w v * load C v := by
    simp only [pathExpectation, load, hsum, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  refine ⟨hid, ?_⟩
  rw [← hid]
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le C.val.root.val) C.val.root.isLt
  have hc : 0 < C.val.terminals.card := by rw [hcard]; omega
  have hbound : BddAbove ((fun v => vertexWeight w (ancestorPath C.val n v)) ''
      (C.val.vertices : Set (Fin n))) := (C.val.vertices.finite_toSet.image _).bddAbove
  have hle (b : Fin n) (hb : b ∈ C.val.terminals) :
      vertexWeight w (ancestorPath C.val n b) ≤ treeRadius C w :=
    le_csSup hbound ⟨b, hterm hb, rfl⟩
  unfold pathExpectation
  apply (div_le_iff₀ (show (0 : ℝ) < C.val.terminals.card by exact_mod_cast hc)).mpr
  calc
    _ ≤ ∑ b ∈ C.val.terminals, treeRadius C w := Finset.sum_le_sum hle
    _ = _ := by simp [mul_comm]

#check solution
#print axioms solution
