-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.maxHeapInv_root
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:46:39.292995+00:00
-- url     : https://prove2.me/submissions/fb867f92-e151-4aab-83d8-0b7892f722c4

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- An ordered concatenation of two ranges keeps the first maximizing
vertex when a tree node uses the left summary on ties. -/
private theorem counterSummary_first_max (A B : List ℕ) (value : ℕ → ℝ)
    (a b : ℕ) (ha : a ∈ A) (hb : b ∈ B)
    (hA : ∀ v ∈ A, value v ≤ value a) (hB : ∀ v ∈ B, value v ≤ value b)
    (hfirstA : ∀ v ∈ A, value v = value a → a ≤ v)
    (hfirstB : ∀ v ∈ B, value v = value b → b ≤ v)
    (horder : ∀ u ∈ A, ∀ v ∈ B, u ≤ v) :
    let winner := if value b ≤ value a then a else b
    winner ∈ A ++ B ∧
      value winner = max (value a) (value b) ∧
      ∀ v ∈ A ++ B, value v ≤ value winner ∧ (value v = value winner → winner ≤ v) := by
  dsimp only
  by_cases h : value b ≤ value a
  · rw [if_pos h,max_eq_left h]
    refine ⟨List.mem_append_left _ ha,rfl,?_⟩
    intro v hv
    rcases List.mem_append.mp hv with h | h'
    · exact ⟨hA v h,hfirstA v h⟩
    · exact ⟨(hB v h').trans h,fun _ => horder a ha v h'⟩
  · have hlt : value a < value b := lt_of_not_ge h
    rw [if_neg h,max_eq_right hlt.le]
    refine ⟨List.mem_append_right _ hb,rfl,?_⟩
    intro v hv
    rcases List.mem_append.mp hv with h | h'
    · have hh := (hA v h).trans_lt hlt
      exact ⟨hh.le,fun he => (hh.ne he).elim⟩
    · exact ⟨hB v h',hfirstB v h'⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapNode_leaf {n width v : ℕ} (score : Fin n → ℝ) (hv : v < width) :
    heapNodeVal n width score (width + v) = (if h : v < n then score ⟨v, h⟩ else -1) ∧
    heapNodeWin n width score (width + v) = (if v < n then v else 0) := by
  have hnot0 : ¬ (width + v = 0 ∨ 2 * width ≤ width + v) := by omega
  have hle : width ≤ width + v := by omega
  constructor
  · rw [heapNodeVal, dif_neg hnot0, dif_pos hle, Nat.add_sub_cancel_left]
  · rw [heapNodeWin, dif_neg hnot0, dif_pos hle, Nat.add_sub_cancel_left]
    dsimp only; split_ifs <;> rfl

private theorem heapNode_internal {n width : ℕ} (score : Fin n → ℝ) {node : ℕ}
    (h1 : 1 ≤ node) (h2 : node < width) :
    heapNodeVal n width score node =
      max (heapNodeVal n width score (2 * node)) (heapNodeVal n width score (2 * node + 1)) ∧
    heapNodeWin n width score node =
      (if heapNodeVal n width score (2 * node + 1) ≤ heapNodeVal n width score (2 * node)
       then heapNodeWin n width score (2 * node)
       else heapNodeWin n width score (2 * node + 1)) := by
  have hnot0 : ¬ (node = 0 ∨ 2 * width ≤ node) := by omega
  have hnotl : ¬ width ≤ node := by omega
  constructor
  · rw [heapNodeVal]; simp [hnot0, hnotl]
  · rw [heapNodeWin]; simp [hnot0, hnotl]

private def subtreeVerts (n width node : ℕ) : List ℕ :=
  if h0 : node = 0 ∨ 2 * width ≤ node then []
  else if hl : width ≤ node then
    let v := node - width
    if v < n then [v] else []
  else
    subtreeVerts n width (2 * node) ++ subtreeVerts n width (2 * node + 1)
termination_by 2 * width - node
decreasing_by all_goals omega

private theorem subtreeVerts_range (n d h node : ℕ) (hh : h ≤ d)
    (hlo : 2 ^ (d - h) ≤ node) (hhi : node < 2 ^ (d - h + 1)) (v : ℕ) :
    v ∈ subtreeVerts n (2 ^ d) node ↔
      v < n ∧ node * 2 ^ h ≤ 2 ^ d + v ∧ 2 ^ d + v < (node + 1) * 2 ^ h := by
  induction h generalizing node with
  | zero =>
    rw [Nat.sub_zero] at hlo hhi
    have hnot0 : ¬ (node = 0 ∨ 2 * 2 ^ d ≤ node) := by
      have hp : 0 < 2 ^ d := Nat.two_pow_pos d
      rw [pow_succ'] at hhi; omega
    have hleaf : 2 ^ d ≤ node := hlo
    rw [subtreeVerts]; simp only [hnot0, hleaf, ↓reduceDIte]
    split_ifs with hvn
    · simp only [List.mem_singleton, Nat.pow_zero, Nat.mul_one]
      constructor
      · rintro rfl; refine ⟨hvn, by omega, by omega⟩
      · rintro ⟨_, h1, h2⟩; omega
    · simp only [List.not_mem_nil, false_iff, not_and, Nat.pow_zero, Nat.mul_one]
      intro hvn' h1 h2; exact hvn (by omega)
  | succ h ih =>
    have hnot0 : ¬ (node = 0 ∨ 2 * 2 ^ d ≤ node) := by
      have hpow : 2 ^ (d - (h + 1) + 1) ≤ 2 ^ d :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : 0 < 2 ^ (d - (h + 1)) := Nat.two_pow_pos _
      omega
    have hnotl : ¬ 2 ^ d ≤ node := by
      have hpow : 2 ^ (d - (h + 1) + 1) ≤ 2 ^ d :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [subtreeVerts]; simp only [hnot0, hnotl, ↓reduceDIte, List.mem_append]
    have hexp : d - h = d - (h + 1) + 1 := by omega
    have hloL : 2 ^ (d - h) ≤ 2 * node := by
      rw [hexp, pow_succ']; exact Nat.mul_le_mul_left 2 hlo
    have hhiL : 2 * node < 2 ^ (d - h + 1) := by
      rw [hexp, pow_succ']; omega
    have hloR : 2 ^ (d - h) ≤ 2 * node + 1 := by omega
    have hhiR : 2 * node + 1 < 2 ^ (d - h + 1) := by
      rw [hexp, pow_succ']; omega
    rw [ih (2 * node) (by omega) hloL hhiL, ih (2 * node + 1) (by omega) hloR hhiR]
    have hpow : (2 * node) * 2 ^ h = node * 2 ^ (h + 1) := by rw [pow_succ']; ring
    have hpow1 : (2 * node + 1) * 2 ^ h = node * 2 ^ (h + 1) + 2 ^ h := by rw [pow_succ']; ring
    have hpow2 : (2 * node + 1 + 1) * 2 ^ h = (node + 1) * 2 ^ (h + 1) := by rw [pow_succ']; ring
    have hpow3 : (node + 1) * 2 ^ (h + 1) = node * 2 ^ (h + 1) + 2 ^ h + 2 ^ h := by rw [pow_succ']; ring
    simp only [hpow, hpow1, hpow2]
    rw [hpow3]
    omega

private theorem heapNode_subtree_spec (n d h node : ℕ) (score : Fin n → ℝ)
    (hnonneg : ∀ v : Fin n, 0 ≤ score v) (hh : h ≤ d)
    (hlo : 2 ^ (d - h) ≤ node) (hhi : node < 2 ^ (d - h + 1)) :
    let xs := subtreeVerts n (2 ^ d) node
    if hne : xs = [] then heapNodeVal n (2 ^ d) score node = -1
    else
      heapNodeWin n (2 ^ d) score node ∈ xs ∧
      (∀ hwin : heapNodeWin n (2 ^ d) score node < n,
        heapNodeVal n (2 ^ d) score node = score ⟨heapNodeWin n (2 ^ d) score node, hwin⟩) ∧
      ∀ v ∈ xs, ∀ hv : v < n, score ⟨v, hv⟩ ≤ heapNodeVal n (2 ^ d) score node ∧
        (score ⟨v, hv⟩ = heapNodeVal n (2 ^ d) score node →
          heapNodeWin n (2 ^ d) score node ≤ v) := by
  induction h generalizing node with
  | zero =>
    rw [Nat.sub_zero] at hlo hhi
    have hnot0 : ¬ (node = 0 ∨ 2 * 2 ^ d ≤ node) := by
      have hp : 0 < 2 ^ d := Nat.two_pow_pos d
      rw [pow_succ'] at hhi; omega
    have hleaf : 2 ^ d ≤ node := hlo
    have hnode : node = 2 ^ d + (node - 2 ^ d) := by omega
    have hsub : node - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hhi; omega
    dsimp only
    rw [subtreeVerts]; simp only [hnot0, hleaf, ↓reduceDIte]
    by_cases hvn : node - 2 ^ d < n
    · simp only [hvn, ↓reduceIte]
      have hlw := heapNode_leaf score hsub
      rw [← hnode] at hlw
      rw [dif_neg (List.cons_ne_nil _ _), hlw.1, hlw.2, dif_pos hvn, if_pos hvn]
      refine ⟨List.mem_singleton.mpr rfl, fun _ => rfl, ?_⟩
      rintro v hmem hv; simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨le_rfl, fun _ => le_rfl⟩
    · simp only [hvn, ↓reduceIte]
      have hlw := heapNode_leaf score hsub
      rw [← hnode] at hlw
      rw [dif_pos trivial, hlw.1, dif_neg hvn]
  | succ h ih =>
    have hpos : 1 ≤ node := by have := Nat.two_pow_pos (d - (h + 1)); omega
    have hltw : node < 2 ^ d := by
      have hpow : 2 ^ (d - (h + 1) + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hexp : d - h = d - (h + 1) + 1 := by omega
    have hloL : 2 ^ (d - h) ≤ 2 * node := by rw [hexp, pow_succ']; exact Nat.mul_le_mul_left 2 hlo
    have hhiL : 2 * node < 2 ^ (d - h + 1) := by rw [hexp, pow_succ']; omega
    have hloR : 2 ^ (d - h) ≤ 2 * node + 1 := by omega
    have hhiR : 2 * node + 1 < 2 ^ (d - h + 1) := by rw [hexp, pow_succ']; omega
    have ihL := ih (2 * node) (by omega) hloL hhiL
    have ihR := ih (2 * node + 1) (by omega) hloR hhiR
    have hint := heapNode_internal score hpos hltw
    have hxs : subtreeVerts n (2 ^ d) node =
        subtreeVerts n (2 ^ d) (2 * node) ++ subtreeVerts n (2 ^ d) (2 * node + 1) := by
      have hnot0 : ¬ (node = 0 ∨ 2 * 2 ^ d ≤ node) := by omega
      have hnotl : ¬ 2 ^ d ≤ node := by omega
      rw [subtreeVerts]; simp [hnot0, hnotl]
    have horder : ∀ u ∈ subtreeVerts n (2 ^ d) (2 * node),
        ∀ v ∈ subtreeVerts n (2 ^ d) (2 * node + 1), u ≤ v := by
      intro u hu v hv
      rw [subtreeVerts_range n d h (2 * node) (by omega) hloL hhiL] at hu
      rw [subtreeVerts_range n d h (2 * node + 1) (by omega) hloR hhiR] at hv
      omega
    dsimp only at ihL ihR ⊢
    rw [hxs]
    by_cases hL : subtreeVerts n (2 ^ d) (2 * node) = []
    · by_cases hR : subtreeVerts n (2 ^ d) (2 * node + 1) = []
      · simp only [hL, hR, List.append_nil, ↓reduceDIte] at ihL ihR ⊢
        rw [hint.1, ihL, ihR, max_self]
      · rw [dif_pos hL] at ihL; rw [dif_neg hR] at ihR
        obtain ⟨hRmem, hRval, hRmax⟩ := ihR
        have hRlt : heapNodeWin n (2 ^ d) score (2 * node + 1) < n :=
          (subtreeVerts_range n d h (2 * node + 1) (by omega) hloR hhiR _).mp hRmem |>.1
        have hRnn : 0 ≤ heapNodeVal n (2 ^ d) score (2 * node + 1) := by
          rw [hRval hRlt]; exact hnonneg _
        have hnotle : ¬ heapNodeVal n (2 ^ d) score (2 * node + 1) ≤ heapNodeVal n (2 ^ d) score (2 * node) := by
          rw [ihL]; linarith
        have hne : subtreeVerts n (2 ^ d) (2 * node) ++ subtreeVerts n (2 ^ d) (2 * node + 1) ≠ [] := by
          simp [hL, hR]
        rw [dif_neg hne, hint.1, hint.2, if_neg hnotle, max_eq_right (le_of_lt (lt_of_not_ge hnotle))]
        refine ⟨List.mem_append_right _ hRmem, hRval, ?_⟩
        intro v hv hvlt
        rcases List.mem_append.mp hv with hvL | hvR
        · rw [hL] at hvL; cases hvL
        · exact hRmax v hvR hvlt
    · rw [dif_neg hL] at ihL
      obtain ⟨hLmem, hLval, hLmax⟩ := ihL
      have hLlt : heapNodeWin n (2 ^ d) score (2 * node) < n :=
        (subtreeVerts_range n d h (2 * node) (by omega) hloL hhiL _).mp hLmem |>.1
      have hLnn : 0 ≤ heapNodeVal n (2 ^ d) score (2 * node) := by
        rw [hLval hLlt]; exact hnonneg _
      have hne : subtreeVerts n (2 ^ d) (2 * node) ++ subtreeVerts n (2 ^ d) (2 * node + 1) ≠ [] := by
        simp [hL]
      rw [dif_neg hne]
      by_cases hR : subtreeVerts n (2 ^ d) (2 * node + 1) = []
      · rw [dif_pos hR] at ihR
        have hle : heapNodeVal n (2 ^ d) score (2 * node + 1) ≤ heapNodeVal n (2 ^ d) score (2 * node) := by
          rw [ihR]; linarith
        rw [hint.1, hint.2, if_pos hle, max_eq_left hle]
        refine ⟨List.mem_append_left _ hLmem, hLval, ?_⟩
        intro v hv hvlt
        rcases List.mem_append.mp hv with hvL | hvR
        · exact hLmax v hvL hvlt
        · rw [hR] at hvR; cases hvR
      · rw [dif_neg hR] at ihR
        obtain ⟨hRmem, hRval, hRmax⟩ := ihR
        have hRlt : heapNodeWin n (2 ^ d) score (2 * node + 1) < n :=
          (subtreeVerts_range n d h (2 * node + 1) (by omega) hloR hhiR _).mp hRmem |>.1
        let valExt : ℕ → ℝ := fun v => if hv : v < n then score ⟨v, hv⟩ else -1
        have hc := counterSummary_first_max
          (subtreeVerts n (2 ^ d) (2 * node)) (subtreeVerts n (2 ^ d) (2 * node + 1))
          valExt (heapNodeWin n (2 ^ d) score (2 * node)) (heapNodeWin n (2 ^ d) score (2 * node + 1))
          hLmem hRmem
          (fun v hv => by
            have hvlt := (subtreeVerts_range n d h (2 * node) (by omega) hloL hhiL _).mp hv |>.1
            simpa [valExt, hvlt, hLlt, hLval hLlt] using (hLmax v hv hvlt).1)
          (fun v hv => by
            have hvlt := (subtreeVerts_range n d h (2 * node + 1) (by omega) hloR hhiR _).mp hv |>.1
            simpa [valExt, hvlt, hRlt, hRval hRlt] using (hRmax v hv hvlt).1)
          (fun v hv heq => by
            have hvlt := (subtreeVerts_range n d h (2 * node) (by omega) hloL hhiL _).mp hv |>.1
            have heq' : score ⟨v, hvlt⟩ = heapNodeVal n (2 ^ d) score (2 * node) := by
              rw [hLval hLlt]; simpa [valExt, hvlt, hLlt] using heq
            exact (hLmax v hv hvlt).2 heq')
          (fun v hv heq => by
            have hvlt := (subtreeVerts_range n d h (2 * node + 1) (by omega) hloR hhiR _).mp hv |>.1
            have heq' : score ⟨v, hvlt⟩ = heapNodeVal n (2 ^ d) score (2 * node + 1) := by
              rw [hRval hRlt]; simpa [valExt, hvlt, hRlt] using heq
            exact (hRmax v hv hvlt).2 heq')
          horder
        dsimp only at hc
        have hvL : valExt (heapNodeWin n (2 ^ d) score (2 * node)) = heapNodeVal n (2 ^ d) score (2 * node) := by
          simp [valExt, hLlt, hLval hLlt]
        have hvR : valExt (heapNodeWin n (2 ^ d) score (2 * node + 1)) = heapNodeVal n (2 ^ d) score (2 * node + 1) := by
          simp [valExt, hRlt, hRval hRlt]
        rw [hvL, hvR] at hc
        rw [hint.1, hint.2]
        refine ⟨hc.1, fun hwin => ?_, fun v hv hvlt => ?_⟩
        · have heq := hc.2.1
          simpa [valExt, hwin] using heq.symm
        · have hmem := hc.2.2 v hv
          have hval : valExt v = score ⟨v, hvlt⟩ := by simp [valExt, hvlt]
          rw [hc.2.1, hval] at hmem
          exact hmem

theorem _root_.solution {n d base : ℕ} {score : Fin n → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hpos : 0 < n) (hle : n ≤ 2 ^ d) (hnonneg : ∀ v : Fin n, 0 ≤ score v)
    (hinv : MaxHeapInv n (2 ^ d) base score nm rm) :
    ∃ u : Fin n, rm (base + 1) = score u ∧ nm (base + 1) = u.val ∧
      (∀ v : Fin n, score v ≤ score u) ∧ (∀ v : Fin n, score v = score u → u ≤ v) := by
  have h1 : 1 < 2 * 2 ^ d := by have := Nat.two_pow_pos d; omega
  have hspec := heapNode_subtree_spec n d d 1 score hnonneg le_rfl (by simp) (by simp)
  have hmem0 : 0 ∈ subtreeVerts n (2 ^ d) 1 := by
    rw [subtreeVerts_range n d d 1 le_rfl (by simp) (by simp)]
    have := Nat.two_pow_pos d
    exact ⟨hpos, by omega, by omega⟩
  have hne : subtreeVerts n (2 ^ d) 1 ≠ [] := List.ne_nil_of_mem hmem0
  dsimp only at hspec
  rw [dif_neg hne] at hspec
  obtain ⟨hwinmem, hval, hmax⟩ := hspec
  have hwinlt : heapNodeWin n (2 ^ d) score 1 < n :=
    (subtreeVerts_range n d d 1 le_rfl (by simp) (by simp) _).mp hwinmem |>.1
  let u : Fin n := ⟨heapNodeWin n (2 ^ d) score 1, hwinlt⟩
  obtain ⟨hrm1, hnm1⟩ := hinv 1 h1
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rw [hrm1, hval hwinlt]
  · exact hnm1
  · intro v
    have hvmem : v.val ∈ subtreeVerts n (2 ^ d) 1 := by
      rw [subtreeVerts_range n d d 1 le_rfl (by simp) (by simp)]
      exact ⟨v.isLt, by omega, by omega⟩
    have := (hmax v.val hvmem v.isLt).1
    rwa [hval hwinlt] at this
  · intro v heq
    have hvmem : v.val ∈ subtreeVerts n (2 ^ d) 1 := by
      rw [subtreeVerts_range n d d 1 le_rfl (by simp) (by simp)]
      exact ⟨v.isLt, by omega, by omega⟩
    have heq' : score ⟨v.val, v.isLt⟩ = heapNodeVal n (2 ^ d) score 1 := by
      rw [hval hwinlt]; exact heq
    exact (hmax v.val hvmem v.isLt).2 heq'

end AdaptiveRefresh.Main.RAMImplementation

end


