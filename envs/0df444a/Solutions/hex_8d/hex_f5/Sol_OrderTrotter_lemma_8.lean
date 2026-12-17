-- Prove2me | solution 1 for OrderTrotter.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:48:25.269764+00:00
-- url     : https://prove2.me/submissions/10e7fa86-9e62-4d8e-b718-1fc28f71c15d

import Mathlib
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
import Definitions.hex_5c.hex_74.Def_OrderTrotter_Depth

set_option autoImplicit false

open OrderTrotter
namespace L8Aux

/-- Length of the maximal run of `true` edges ending at edge `k - 1`. -/
def up (c : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if c k then up c k + 1 else 0

lemma up_le (c : ℕ → Bool) : ∀ k, up c k ≤ k
  | 0 => le_rfl
  | k + 1 => by
    simp only [up]
    split_ifs
    · have := up_le c k; omega
    · omega

lemma up_run (c : ℕ → Bool) : ∀ k i, k - up c k ≤ i → i < k → c i = true
  | 0, i, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h1, h2 => by
    simp only [up] at h1
    split_ifs at h1 with hc
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      · exact up_run c k i (by omega) h
      · rw [h]; exact hc
    · omega

/-- Length of the maximal run of edges with `c' = true` starting at edge `k` (with fuel). -/
def downAux (c' : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, k => if c' k then downAux c' f (k + 1) + 1 else 0

lemma downAux_run (c' : ℕ → Bool) : ∀ f k i, k ≤ i → i < k + downAux c' f k → c' i = true
  | 0, k, i, _, h => by simp [downAux] at h; omega
  | f + 1, k, i, h1, h2 => by
    simp only [downAux] at h2
    split_ifs at h2 with hc
    · rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [← h]; exact hc
      · exact downAux_run c' f (k + 1) i (by omega) (by omega)
    · omega

lemma pos_ne {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : 1 ≤ k) (hk' : k + 1 ≤ n) :
    pos π k ≠ pos π (k + 1) := by
  unfold pos
  rw [dif_pos ⟨hk, by omega⟩, dif_pos ⟨by omega, hk'⟩]
  intro h
  have h' : π.symm ⟨k - 1, by omega⟩ = π.symm ⟨k + 1 - 1, by omega⟩ := Fin.ext (by omega)
  have := congrArg Fin.val (π.symm.injective h')
  simp at this
  omega

lemma mem_runs {n : ℕ} (c : ℕ → Bool) (j l : ℕ) (hj : 1 ≤ j) (hjl : j ≤ l) (hl : l + 1 ≤ n)
    (hc : ∀ i, j ≤ i → i ≤ l → c i = c j) :
    (j, l) ∈ (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
      (fun jl => jl.1 ≤ jl.2 ∧ ∀ i ∈ Finset.Icc jl.1 jl.2, c i = c jl.1) := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨hj, by omega⟩, ⟨by omega, by omega⟩⟩, hjl, fun i hi => hc i hi.1 hi.2⟩

end L8Aux

open L8Aux in
/-- Lemma 8 (arXiv:2610.03672v1, p. 15, Eq. (78)). For `n ≥ 1` and `π ∈ S_n`, the minimum
circuit depth of a single stage `∏_{j=1}^{n} e^{−iH_{π(j)}δ}` of the product formula `S^{(p)}_c`,
`c = c(π)`, is `1` plus the length of the longest all-0 or all-1 substring of `c`:
`depth(c) = 1 + max_{1≤j≤l≤n−1} {l − j + 1 : c_j = c_{j+1} = ⋯ = c_l}` (the maximum of the empty
set being `0`). -/
theorem solution (n : ℕ) (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    stageDepth π = 1 + longestRun n (pattern π) := by
  classical
  set c : ℕ → Bool := pattern π with hc_def
  set R := longestRun n c with hR
  -- characterization of the pattern
  have hpat : ∀ k, c k = true ↔ (1 ≤ k ∧ k + 1 ≤ n ∧ pos π k < pos π (k + 1)) := by
    intro k; simp [hc_def, pattern]
  -- the run lengths
  set c' : ℕ → Bool := fun i => decide (1 ≤ i ∧ i + 1 ≤ n) && !(c i) with hc'
  let down : ℕ → ℕ := fun k => downAux c' (n + 1 - k) k
  have hdown : ∀ k, k + 1 ≤ n → down k = if c' k then down (k + 1) + 1 else 0 := by
    intro k hk
    show downAux c' (n + 1 - k) k = if c' k then downAux c' (n + 1 - (k + 1)) (k + 1) + 1 else 0
    rw [show n + 1 - k = (n - k) + 1 by omega, show n + 1 - (k + 1) = n - k by omega]
    rfl
  have hRle : ∀ j l, 1 ≤ j → j ≤ l → l + 1 ≤ n → (∀ i, j ≤ i → i ≤ l → c i = c j) →
      l - j + 1 ≤ R := by
    intro j l hj hjl hl hcst
    have hmem := mem_runs (n := n) c j l hj hjl hl hcst
    exact Finset.le_sup (f := fun jl : ℕ × ℕ => jl.2 - jl.1 + 1) hmem
  have hup_le_R : ∀ k, up c k ≤ R := by
    intro k
    by_cases h0 : up c k = 0
    · omega
    · have hu := up_le c k
      have hrun := up_run c k
      have hj : c (k - up c k) = true := hrun _ le_rfl (by omega)
      have hl : c (k - 1) = true := hrun _ (by omega) (by omega)
      have hj' := (hpat _).mp hj
      have hl' := (hpat _).mp hl
      have := hRle (k - up c k) (k - 1) hj'.1 (by omega) (by omega) (fun i hi1 hi2 => by
        rw [hrun i hi1 (by omega), hj])
      omega
  have hdown_le_R : ∀ k, down k ≤ R := by
    intro k
    by_cases h0 : down k = 0
    · omega
    · have hrun := downAux_run c' (n + 1 - k) k
      have hk : c' k = true := hrun k le_rfl (by show k < k + down k; omega)
      have hl : c' (k + down k - 1) = true := hrun _ (by omega) (by show _ < k + down k; omega)
      simp only [hc', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk hl
      have := hRle k (k + down k - 1) hk.1.1 (by omega) (by omega) (fun i hi1 hi2 => by
        have hi := hrun i hi1 (by show i < k + down k; omega)
        simp only [hc', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi
        rw [hi.2, hk.2])
      omega
  -- the explicit layering
  let lay : ℕ → ℕ := fun k => 1 + max (up c k) (down k)
  have hlay : IsLayering π lay := by
    intro k hk hk'
    constructor
    · intro hlt
      have hck : c k = true := (hpat k).mpr ⟨hk, hk', hlt⟩
      have hc'k : c' k = false := by simp [hc', hck]
      have hd : down k = 0 := by rw [hdown k hk', hc'k]; rfl
      have hu : up c (k + 1) = up c k + 1 := by simp [up, hck]
      show 1 + max (up c k) (down k) < 1 + max (up c (k + 1)) (down (k + 1))
      rw [hd, hu]
      have := le_max_left (up c k + 1) (down (k + 1))
      have : max (up c k) 0 = up c k := max_eq_left (Nat.zero_le _)
      omega
    · intro hlt
      have hck : c k = false := by
        cases h : c k
        · rfl
        · have := ((hpat k).mp h).2.2; omega
      have hc'k : c' k = true := by simp [hc', hck, hk]; omega
      have hd : down k = down (k + 1) + 1 := by rw [hdown k hk', hc'k]; rfl
      have hu : up c (k + 1) = 0 := by simp [up, hck]
      show 1 + max (up c (k + 1)) (down (k + 1)) < 1 + max (up c k) (down k)
      rw [hd, hu]
      have := le_max_right (up c k) (down (k + 1) + 1)
      have : max 0 (down (k + 1)) = down (k + 1) := max_eq_right (Nat.zero_le _)
      omega
  have hbound : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ lay k ∧ lay k ≤ 1 + R := by
    intro k _ _
    refine ⟨by show 1 ≤ 1 + max (up c k) (down k); omega, ?_⟩
    show 1 + max (up c k) (down k) ≤ 1 + R
    have := hup_le_R k
    have := hdown_le_R k
    have : max (up c k) (down k) ≤ R := max_le (by assumption) (by assumption)
    omega
  have hmemS : (1 + R) ∈ {d : ℕ | ∃ lay : ℕ → ℕ, IsLayering π lay ∧
      ∀ k, 1 ≤ k → k ≤ n → 1 ≤ lay k ∧ lay k ≤ d} := ⟨lay, hlay, hbound⟩
  apply le_antisymm
  · exact Nat.sInf_le hmemS
  · apply le_csInf ⟨_, hmemS⟩
    rintro d ⟨L, hL, hLb⟩
    have hd1 : 1 ≤ d := le_trans (hLb 1 le_rfl hn).1 (hLb 1 le_rfl hn).2
    -- every run is shorter than d
    have hrun : ∀ jl ∈ (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
        (fun jl => jl.1 ≤ jl.2 ∧ ∀ i ∈ Finset.Icc jl.1 jl.2, c i = c jl.1),
        jl.2 - jl.1 + 1 ≤ d - 1 := by
      rintro ⟨j, l⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
      obtain ⟨⟨⟨hj1, hjn⟩, ⟨hl1, hln⟩⟩, hjl, hcst⟩ := hmem
      have hcst' : ∀ i, j ≤ i → i ≤ l → c i = c j := fun i h1 h2 => hcst i ⟨h1, h2⟩
      cases hcj : c j
      · -- decreasing run: L (l + 1 - t) ≥ L (l + 1) + t
        have key : ∀ t, t ≤ l - j + 1 → L (l + 1) + t ≤ L (l + 1 - t) := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t ih =>
            intro ht
            have ih' := ih (by omega)
            have hi : c (l - t) = false := by rw [hcst' (l - t) (by omega) (by omega), hcj]
            have hne := pos_ne π (l - t) (by omega) (by omega)
            have hnlt : ¬ pos π (l - t) < pos π (l - t + 1) := by
              intro hlt
              have := (hpat (l - t)).mpr ⟨by omega, by omega, hlt⟩
              rw [hi] at this; exact Bool.false_ne_true this
            have hgt : pos π (l - t + 1) < pos π (l - t) := by omega
            have hstep := (hL (l - t) (by omega) (by omega)).2 hgt
            rw [show l + 1 - (t + 1) = l - t by omega]
            rw [show l + 1 - t = l - t + 1 by omega] at ih'
            omega
        have h1 := key (l - j + 1) le_rfl
        rw [show l + 1 - (l - j + 1) = j by omega] at h1
        have h2 := (hLb (l + 1) (by omega) (by omega)).1
        have h3 := (hLb j hj1 (by omega)).2
        show l - j + 1 ≤ d - 1
        omega
      · -- increasing run: L (j + t) ≥ L j + t
        have key : ∀ t, t ≤ l - j + 1 → L j + t ≤ L (j + t) := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t ih =>
            intro ht
            have ih' := ih (by omega)
            have hi : c (j + t) = true := by rw [hcst' (j + t) (by omega) (by omega), hcj]
            have hlt := ((hpat (j + t)).mp hi).2.2
            have hstep := (hL (j + t) (by omega) (by omega)).1 hlt
            rw [show j + (t + 1) = j + t + 1 by omega]
            omega
        have h1 := key (l - j + 1) le_rfl
        rw [show j + (l - j + 1) = l + 1 by omega] at h1
        have h2 := (hLb j hj1 (by omega)).1
        have h3 := (hLb (l + 1) (by omega) (by omega)).2
        show l - j + 1 ≤ d - 1
        omega
    have hsup : R ≤ d - 1 := Finset.sup_le hrun
    omega
