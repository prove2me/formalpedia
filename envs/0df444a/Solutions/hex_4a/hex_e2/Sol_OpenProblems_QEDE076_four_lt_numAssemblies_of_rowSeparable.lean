-- Prove2me | solution 1 for OpenProblems.QEDE076.four_lt_numAssemblies_of_rowSeparable
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:32:27.973193+00:00
-- url     : https://prove2.me/submissions/67d25351-fedd-4e3d-a487-bdd6d124ec47

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076


open OpenProblems.QEDE076

namespace QEDE076Rot

variable {n k : ℕ}

/-- `Fits` is symmetric: a tab meets a blank of the same type. -/
theorem fits_symm {x y : Label k} (h : Fits x y) : Fits y x := by
  obtain ⟨t, b, hx, hy⟩ := h
  exact ⟨t, !b, hy, by simpa using hx⟩

/-- Clockwise quarter turn of the grid: the cell in row `i`, column `j`
goes to row `j`, column `n-1-i`. -/
def rotc (n : ℕ) : Cell n ≃ Cell n where
  toFun c := (c.2, c.1.rev)
  invFun c := (c.2.rev, c.1)
  left_inv := by rintro ⟨i, j⟩; simp
  right_inv := by rintro ⟨i, j⟩; simp

@[simp] theorem rotc_symm_apply (c : Cell n) : (rotc n).symm c = (c.2.rev, c.1) := rfl

/-- One clockwise quarter turn of a labelling of the grid. -/
def rot1 (L : Cell n → Fin 4 → Label k) : Cell n → Fin 4 → Label k :=
  fun c d => L ((rotc n).symm c) (d - 1)

/-- A quarter turn carries border sides to border sides. -/
theorem onBorder_rot (c : Cell n) (d : Fin 4) :
    OnBorder ((rotc n).symm c) (d - 1) ↔ OnBorder c d := by
  obtain ⟨a, b⟩ := c
  have hb := b.isLt
  have ha := a.isLt
  fin_cases d <;>
    simp [OnBorder, rotc, Fin.val_rev, show (-1 : Fin 4) = 3 from rfl] <;> omega

/-- Rotating a valid labelling gives a valid labelling. -/
theorem valid_rot1 {L : Cell n → Fin 4 → Label k} (h : Valid L) : Valid (rot1 L) := by
  obtain ⟨hb, hh, hv⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro c d
    show L ((rotc n).symm c) (d - 1) = none ↔ OnBorder c d
    rw [hb]
    exact onBorder_rot c d
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
    simp only at h1 h2
    subst h1
    show Fits (L ((rotc n).symm (a, b)) (1 - 1)) (L ((rotc n).symm (a, b')) (3 - 1))
    have e1 : (1 - 1 : Fin 4) = 0 := rfl
    have e2 : (3 - 1 : Fin 4) = 2 := rfl
    rw [e1, e2, rotc_symm_apply, rotc_symm_apply]
    refine fits_symm (hv (b'.rev, a) (b.rev, a) rfl ?_)
    have hb' := b'.isLt
    simp only [Fin.val_rev]
    omega
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
    simp only at h1 h2
    subst h1
    show Fits (L ((rotc n).symm (a, b)) (2 - 1)) (L ((rotc n).symm (a', b)) (0 - 1))
    have e1 : (2 - 1 : Fin 4) = 1 := rfl
    have e2 : (0 - 1 : Fin 4) = 3 := rfl
    rw [e1, e2, rotc_symm_apply, rotc_symm_apply]
    exact hh (b.rev, a) (b.rev, a') rfl h2

/-- Every iterate of a quarter turn preserves validity. -/
theorem valid_iter_rot1 {L : Cell n → Fin 4 → Label k} (h : Valid L) (m : ℕ) :
    Valid (rot1^[m] L) := by
  induction m with
  | zero => simpa using h
  | succ m ih => rw [Function.iterate_succ_apply']; exact valid_rot1 ih

/-- The assembly that rotates the whole square clockwise by `q` quarter turns. -/
def rotAsm (n : ℕ) (q : Fin 4) : Equiv.Perm (Cell n) × (Cell n → Fin 4) :=
  ((rotc n) ^ (q : ℕ), fun _ => q)

theorem symm_pow_succ (m : ℕ) (c : Cell n) :
    ((rotc n) ^ (m + 1)).symm c = ((rotc n) ^ m).symm ((rotc n).symm c) := by
  rw [pow_succ']; rfl

theorem iter_rot1 (L : Cell n → Fin 4 → Label k) (m : ℕ) (c : Cell n) (d : Fin 4) :
    rot1^[m] L c d = L (((rotc n) ^ m).symm c) ((fun e : Fin 4 => e - 1)^[m] d) := by
  induction m generalizing c d with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    show (rot1^[m] L) ((rotc n).symm c) (d - 1) = _
    rw [ih, symm_pow_succ, Function.iterate_succ_apply]

theorem sub_one_iterate (q d : Fin 4) : (fun e : Fin 4 => e - 1)^[(q : ℕ)] d = d - q := by
  revert q d; decide

theorem placed_rotAsm (side : Cell n → Fin 4 → Label k) (q : Fin 4) :
    placed side (rotAsm n q) = rot1^[(q : ℕ)] side := by
  funext c d
  rw [iter_rot1, sub_one_iterate]
  rfl

/-- The whole-square rotations of a valid jigsaw are valid assemblies. -/
theorem valid_placed_rotAsm {side : Cell n → Fin 4 → Label k} (h : Valid side) (q : Fin 4) :
    Valid (placed side (rotAsm n q)) := by
  rw [placed_rotAsm]
  exact valid_iter_rot1 h _

/-- **Every valid n×n jigsaw has at least four assemblies**: the four rotations of the solved
one. -/
theorem four_le_numAssemblies (hn : 1 ≤ n) {side : Cell n → Fin 4 → Label k}
    (h : Valid side) : 4 ≤ numAssemblies side := by
  let c0 : Cell n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hinj : Function.Injective
      (fun q : Fin 4 => (⟨rotAsm n q, valid_placed_rotAsm h q⟩ :
        {a : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side a)})) := by
    intro q q' hqq
    have h2 := congrArg
      (fun x : {a : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side a)} =>
        (x.1).2 c0) hqq
    simpa [rotAsm] using h2
  have hc := Nat.card_le_card_of_injective _ hinj
  simpa [numAssemblies] using hc

end QEDE076Rot


open OpenProblems.QEDE076

namespace QEDE076ColSwap

variable {n k : ℕ}

/-- Exchanging two whole columns of the grid, leaving rows fixed. -/
def colSwap (j j' : Fin n) : Equiv.Perm (Cell n) :=
  (Equiv.refl (Fin n)).prodCongr (Equiv.swap j j')

@[simp] theorem colSwap_apply (j j' : Fin n) (c : Cell n) :
    colSwap j j' c = (c.1, Equiv.swap j j' c.2) := rfl

@[simp] theorem colSwap_symm_apply (j j' : Fin n) (c : Cell n) :
    (colSwap j j').symm c = (c.1, Equiv.swap j j' c.2) := by
  obtain ⟨a, b⟩ := c
  simp [colSwap, Equiv.prodCongr, Equiv.symm_swap]

/-- The assembly that exchanges two columns, with every piece unrotated. -/
def colAsm (j j' : Fin n) : Equiv.Perm (Cell n) × (Cell n → Fin 4) :=
  (colSwap j j', fun _ => 0)

theorem placed_colAsm (side : Cell n → Fin 4 → Label k) (j j' : Fin n) (c : Cell n) (d : Fin 4) :
    placed side (colAsm j j') c d = side (c.1, Equiv.swap j j' c.2) d := by
  show side ((colSwap j j').symm c) (d - 0) = _
  rw [sub_zero, colSwap_symm_apply]

/-- Moving a cell to an interior column does not change which of its sides are on the border. -/
theorem onBorder_colSwap {j j' : Fin n}
    (hj : 0 < (j : ℕ) ∧ (j : ℕ) + 1 < n) (hj' : 0 < (j' : ℕ) ∧ (j' : ℕ) + 1 < n)
    (c : Cell n) (d : Fin 4) :
    OnBorder ((c.1, Equiv.swap j j' c.2) : Cell n) d ↔ OnBorder c d := by
  obtain ⟨a, b⟩ := c
  by_cases hb : b = j
  · subst hb
    rw [Equiv.swap_apply_left]
    simp only [OnBorder]
    omega
  · by_cases hb' : b = j'
    · subst hb'
      rw [Equiv.swap_apply_right]
      simp only [OnBorder]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hb hb']

/-- **Two interchangeable columns give a fifth assembly.**  If two distinct, non-adjacent
interior columns of a valid jigsaw carry the same west labels and the same east labels, then
exchanging them is a valid assembly different from the four rotations, so the jigsaw has more
than four assemblies and cannot assemble uniquely. -/
theorem four_lt_numAssemblies_of_colSwap (hn : 1 ≤ n) {side : Cell n → Fin 4 → Label k}
    (hV : Valid side) (j j' : Fin n) (hne : j ≠ j')
    (hadj : (j : ℕ) + 1 ≠ (j' : ℕ)) (hadj' : (j' : ℕ) + 1 ≠ (j : ℕ))
    (hj : 0 < (j : ℕ) ∧ (j : ℕ) + 1 < n) (hj' : 0 < (j' : ℕ) ∧ (j' : ℕ) + 1 < n)
    (hW : ∀ i : Fin n, side (i, j) 3 = side (i, j') 3)
    (hE : ∀ i : Fin n, side (i, j) 1 = side (i, j') 1) :
    4 < numAssemblies side := by
  have hb := hV.1
  have hh := hV.2.1
  have hv := hV.2.2
  -- the exchanged labelling is valid
  have hvalid : Valid (placed side (colAsm j j')) := by
    refine ⟨?_, ?_, ?_⟩
    · intro c d
      rw [placed_colAsm, hb]
      exact onBorder_colSwap hj hj' c d
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
      simp only at h1 h2
      subst h1
      rw [placed_colAsm, placed_colAsm]
      simp only
      by_cases hbj : b = j
      · -- left cell sits in column j, so its right neighbour is neither j nor j'
        have h2' : (j : ℕ) + 1 = (b' : ℕ) := by rw [← hbj]; exact h2
        have hb'j : b' ≠ j := by intro h; rw [h] at h2'; omega
        have hb'j' : b' ≠ j' := by intro h; rw [h] at h2'; exact hadj h2'
        rw [hbj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb'j hb'j', ← hE a]
        exact hh (a, j) (a, b') rfl h2'
      · by_cases hbj' : b = j'
        · have h2' : (j' : ℕ) + 1 = (b' : ℕ) := by rw [← hbj']; exact h2
          have hb'j : b' ≠ j := by intro h; rw [h] at h2'; exact hadj' h2'
          have hb'j' : b' ≠ j' := by intro h; rw [h] at h2'; omega
          rw [hbj', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb'j hb'j', hE a]
          exact hh (a, j') (a, b') rfl h2'
        · rw [Equiv.swap_apply_of_ne_of_ne hbj hbj']
          by_cases hb'j : b' = j
          · rw [hb'j, Equiv.swap_apply_left, ← hW a]
            exact hh (a, b) (a, j) rfl (by rw [← hb'j]; exact h2)
          · by_cases hb'j' : b' = j'
            · rw [hb'j', Equiv.swap_apply_right, hW a]
              exact hh (a, b) (a, j') rfl (by rw [← hb'j']; exact h2)
            · rw [Equiv.swap_apply_of_ne_of_ne hb'j hb'j']
              exact hh (a, b) (a, b') rfl h2
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
      simp only at h1 h2
      subst h1
      rw [placed_colAsm, placed_colAsm]
      exact hv (a, Equiv.swap j j' b) (a', Equiv.swap j j' b) rfl h2
  -- it is none of the four rotations
  let c0 : Cell n := (⟨0, hn⟩, j)
  have hswap : colSwap j j' c0 ≠ c0 := by
    simp only [colSwap_apply, c0, Equiv.swap_apply_left]
    intro h
    exact hne (congrArg Prod.snd h).symm
  have hinj : Function.Injective
      (fun m : Fin 5 =>
        (if h : (m : ℕ) < 4 then
            ⟨QEDE076Rot.rotAsm n ⟨m, h⟩, QEDE076Rot.valid_placed_rotAsm hV ⟨m, h⟩⟩
          else ⟨colAsm j j', hvalid⟩ :
          {a : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side a)})) := by
    intro m m' hmm
    dsimp only at hmm
    by_cases h : (m : ℕ) < 4 <;> by_cases h' : (m' : ℕ) < 4
    · rw [dif_pos h, dif_pos h'] at hmm
      have hr := congrArg (fun x => (x.1).2 c0) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      have hval : (m : ℕ) = (m' : ℕ) := by simpa using hr
      exact Fin.ext hval
    · -- a rotation equals the column swap: compare the rotation amounts, then the permutation
      rw [dif_pos h, dif_neg h'] at hmm
      have hr := congrArg (fun x => (x.1).2 c0) hmm
      simp only [QEDE076Rot.rotAsm, colAsm] at hr
      have hm0 : (m : ℕ) = 0 := by simpa using hr
      have hperm := congrArg (fun x => (x.1).1 c0) hmm
      simp only [QEDE076Rot.rotAsm, colAsm, hm0, pow_zero, Equiv.Perm.coe_one, id_eq] at hperm
      exact absurd hperm.symm hswap
    · rw [dif_neg h, dif_pos h'] at hmm
      have hr := congrArg (fun x => (x.1).2 c0) hmm
      simp only [QEDE076Rot.rotAsm, colAsm] at hr
      have hm0 : (m' : ℕ) = 0 := by simpa using hr.symm
      have hperm := congrArg (fun x => (x.1).1 c0) hmm
      simp only [QEDE076Rot.rotAsm, colAsm, hm0, pow_zero, Equiv.Perm.coe_one, id_eq] at hperm
      exact absurd hperm hswap
    · have : (m : ℕ) = 4 := by omega
      have : (m' : ℕ) = 4 := by omega
      exact Fin.ext (by omega)
  have hc := Nat.card_le_card_of_injective _ hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  calc 4 < 5 := by norm_num
    _ ≤ numAssemblies side := by simpa [numAssemblies] using hc

/-- **No jigsaw whose horizontal cuts ignore the column can assemble uniquely.**  If the east
label of every cell with an interior east side depends only on its row, and likewise the west
label of every cell with an interior west side, then the puzzle has more than four assemblies:
columns 1 and 3 can be exchanged.  This rules out the whole separable family of designs, in
which the horizontal edge types are a function of the row and the vertical ones a function of
the column. -/
theorem four_lt_numAssemblies_of_rowSeparable (hn : 5 ≤ n) {side : Cell n → Fin 4 → Label k}
    (hV : Valid side) (F G : Fin n → Label k)
    (hEsep : ∀ i j : Fin n, (j : ℕ) + 1 < n → side (i, j) 1 = F i)
    (hWsep : ∀ i j : Fin n, 0 < (j : ℕ) → side (i, j) 3 = G i) :
    4 < numAssemblies side := by
  have h1 : (1 : ℕ) < n := by omega
  have h3 : (3 : ℕ) < n := by omega
  refine four_lt_numAssemblies_of_colSwap (by omega) hV ⟨1, h1⟩ ⟨3, h3⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; simpa using congrArg Fin.val h
  · simp
  · simp
  · exact ⟨by simp, by simp; omega⟩
  · exact ⟨by simp, by simp; omega⟩
  · intro i
    rw [hWsep i ⟨1, h1⟩ (by simp), hWsep i ⟨3, h3⟩ (by simp)]
  · intro i
    rw [hEsep i ⟨1, h1⟩ (by simp; omega), hEsep i ⟨3, h3⟩ (by simp; omega)]

end QEDE076ColSwap

theorem solution {n k : ℕ} (hn : 5 ≤ n)
    {side : Cell n → Fin 4 → Label k} (hV : Valid side) (F G : Fin n → Label k)
    (hEsep : ∀ i j : Fin n, (j : ℕ) + 1 < n → side (i, j) 1 = F i)
    (hWsep : ∀ i j : Fin n, 0 < (j : ℕ) → side (i, j) 3 = G i) :
    4 < numAssemblies side :=
  QEDE076ColSwap.four_lt_numAssemblies_of_rowSeparable hn hV F G hEsep hWsep
