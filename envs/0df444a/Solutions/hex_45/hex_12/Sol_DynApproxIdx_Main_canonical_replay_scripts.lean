-- Prove2me | solution 1 for DynApproxIdx.Main.canonical_replay_scripts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:51:58.598745+00:00
-- url     : https://prove2.me/submissions/5608a330-467b-4916-9b75-6aad4c770ea3

import Theorems.hex_18.hex_8c.Thm_DynApproxIdx_Main_snapshot_script_facts

open DynApproxIdx.Main

private theorem boundaries (k : ℕ) (σ : List Op) (i : ℕ) :
    let (u,v) := phaseStarts k σ i
    u ≤ v ∧ v ≤ u + phaseLength (prefixSize k σ u) ∧
      v ≤ i ∧ i < v + phaseLength (prefixSize k σ v) := by
  have pos (v : ℕ) : 0 < phaseLength (prefixSize k σ v) := by
    have H := Nat.one_le_two_pow (n := k)
    unfold phaseLength prefixSize
    omega
  induction i with
  | zero => simpa [phaseStarts] using pos 0
  | succ i ih =>
    obtain ⟨u,v,H⟩ : ∃ u v, phaseStarts k σ i = (u,v) := ⟨(phaseStarts k σ i).1,(phaseStarts k σ i).2,rfl⟩
    simp only [H] at ih
    rcases ih with ⟨hu,hv,hi,hlt⟩
    rw [phaseStarts,H]
    by_cases h : v + phaseLength (prefixSize k σ v) ≤ i+1
    · simp only [if_pos h]
      have hp := pos (i+1)
      exact ⟨by omega,by omega,le_rfl,by omega⟩
    · simp only [if_neg h]
      exact ⟨hu,hv,by omega,by omega⟩

private theorem max_test (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,and_assoc]

private theorem geometry {k u r : ℕ} {σ τ : List Op} (h : ScriptFacts k σ u r τ)
    (hu : u ≤ σ.length) :
    Nat.clog 2 (prefixSize k σ u + maxLen k τ + maxWord τ + 3) ≤ 2 * widthReq k σ := by
  have hm := (max_test _ _ _).mp (show maxLen k σ ≤ maxLen k σ from le_rfl)
  have hs : prefixSize k σ u ≤ maxLen k σ := max_le
    (hm.2 _ (List.mem_map.mpr ⟨u,List.mem_range.mpr (by omega),rfl⟩)) hm.1
  have hlen : maxLen k τ ≤ maxLen k σ := by
    apply (max_test _ _ _).mpr
    refine ⟨hm.1,?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨i,hi,rfl⟩
    exact h.lengthBound i (by have := List.mem_range.mp hi; omega)
  have hword : maxWord τ ≤ max (maxLen k σ) (maxWord σ) := by
    apply (max_test _ _ _).mpr
    refine ⟨Nat.zero_le _,?_⟩
    intro x hx
    obtain ⟨o,ho,hx⟩ := List.mem_flatMap.mp hx
    exact h.wordBound o ho x hx
  let N := maxLen k σ + maxWord σ + 3
  have hN : 3 ≤ N := by dsimp [N]; omega
  have hN' : N ≤ 2 ^ widthReq k σ := Nat.le_pow_clog (by decide : 1 < 2) N
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ 3 * N := by dsimp [N]; omega
    _ ≤ N * N := Nat.mul_le_mul_right N hN
    _ ≤ (2 ^ widthReq k σ) * (2 ^ widthReq k σ) := Nat.mul_le_mul hN' hN'
    _ = _ := by rw [two_mul,pow_add]

private theorem admissible {k u v b r i d w : ℕ} {σ : List Op}
    (hv : ValidSeq σ) (huv : u ≤ v) (hvq : v ≤ u + phaseLength (prefixSize k σ u))
    (hr : u+r ≤ σ.length) (hend : u+r ≤ v + phaseLength (prefixSize k σ v))
    (hai : u ≤ i) (hbi : i ≤ v + phaseLength (prefixSize k σ v))
    (hw : (2*d) * widthReq k σ ≤ w) (tag : ℕ) :
    ScriptAdmissible k σ d w i ⟨u,v,copyScript k σ u b r,tag⟩ := by
  have h := snapshot_script_facts k σ hv u b r hr
  refine ⟨⟨huv,hvq,h.valid,?_,?_,?_⟩,hai,hbi,?_⟩
  · have := h.count
    dsimp
    omega
  · intro l hl
    exact h.inserts l (lt_of_lt_of_le hl (min_le_left ..))
  · intro l hl hl'
    exact (h.sizes l hl hl').imp_right fun ⟨z,hz,hz',he⟩ => ⟨z,hz,hz'.trans hend,he⟩
  · have hg := Nat.mul_le_mul_left d (geometry h (by omega))
    dsimp
    exact hg.trans (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hw)

theorem solution (k : ℕ) (σ : List Op) (hv : ValidSeq σ) (d w j : ℕ)
    (hw : (2*d) * widthReq k σ ≤ w) (hj : j ≤ σ.length) :
    let A := liveScript k σ j
    let B := backgroundScript k σ j
    ScriptAdmissible k σ d w (j-1) A ∧ ScriptAdmissible k σ d w (j-1) B ∧
    ∀ i κ pat, j = i+1 → σ[i]? = some (.qry κ pat) →
      ∃ l, A.history[l]? = some (.qry κ pat) ∧ textAt A.history l = textAt σ i ∧
        l+1 = A.history.length := by
  obtain ⟨u,v,H⟩ : ∃ u v, phaseStarts k σ (j-1) = (u,v) := ⟨(phaseStarts k σ (j-1)).1,(phaseStarts k σ (j-1)).2,rfl⟩
  have hb := boundaries k σ (j-1)
  simp only [H] at hb
  obtain ⟨huv,hvq,hvj,hjv⟩ := hb
  simp only [liveScript,backgroundScript,H]
  refine ⟨admissible hv huv hvq (by omega) (by omega) (by omega) (by omega) hw _,
    admissible hv (le_refl v) (by omega) (by omega) (by omega) hvj (by omega) hw _,?_⟩
  intro i κ pat hji hget
  have hui : u ≤ i := by omega
  have hvi : v ≤ i := by omega
  let τ := copyScript k σ u v (i-u)
  have hstop : u+(i-u) = i := by omega
  have hlen : j-u = i-u+1 := by omega
  have he : copyScript k σ u v (j-u) = τ ++ [.qry κ pat] := by
    rw [hlen,copyScript,hstop,hget]
    simp [keepsOp,hvi,τ]
  have hstate := (snapshot_script_facts k σ hv u v (i-u) (by omega)).state
  rw [hstop] at hstate
  rw [he]
  refine ⟨τ.length,by simp,?_,by simp⟩
  simpa only [textAt,List.take_left,List.take_length,τ] using hstate
