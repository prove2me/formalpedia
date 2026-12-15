-- Prove2me | solution 1 for OpenProblems.QEDE076.four_lt_numAssemblies_of_dominoSwap_adjRows
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:09:29.616316+00:00
-- url     : https://prove2.me/submissions/f0a1667e-9ca6-4bab-941e-d937c9628289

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

namespace QEDE076Domino

variable {n k : ℕ}

/-- Exchanging two disjoint pairs of cells. -/
def pairSwap (p p' q q' : Cell n) : Equiv.Perm (Cell n) :=
  Equiv.swap p p' * Equiv.swap q q'

theorem pairSwap_symm_apply (p p' q q' x : Cell n) :
    (pairSwap p p' q q').symm x = Equiv.swap q q' (Equiv.swap p p' x) := by
  show (Equiv.swap p p' * Equiv.swap q q')⁻¹ x = _
  rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
  rfl

/-- **Two interchangeable dominoes give a fifth assembly.**  Take two horizontal dominoes in the
same row, separated by at least one column, whose six boundary labels agree in pairs: the two
west ends, the two east ends, and the north and south labels of corresponding cells.  Exchanging
the dominoes is then a valid assembly other than the four rotations, so the jigsaw has more than
four assemblies and cannot assemble uniquely. -/
theorem four_lt_numAssemblies_of_dominoSwap {side : Cell n → Fin 4 → Label k}
    (hV : Valid side) (i a b c d : Fin n)
    (hab : (a : ℕ) + 1 = (b : ℕ)) (hcd : (c : ℕ) + 1 = (d : ℕ)) (hgap : (b : ℕ) + 1 < (c : ℕ))
    (hNa : side (i, a) 0 = side (i, c) 0) (hSa : side (i, a) 2 = side (i, c) 2)
    (hNb : side (i, b) 0 = side (i, d) 0) (hSb : side (i, b) 2 = side (i, d) 2)
    (hW : side (i, a) 3 = side (i, c) 3) (hE : side (i, b) 1 = side (i, d) 1) :
    4 < numAssemblies side := by
  have hb := hV.1
  have hh := hV.2.1
  have hv := hV.2.2
  -- the four moved cells, and the column inequalities between them
  set A : Cell n := (i, a) with hA
  set B : Cell n := (i, b) with hB
  set C : Cell n := (i, c) with hC
  set D : Cell n := (i, d) with hD
  have hac : (a : ℕ) < (c : ℕ) := by omega
  have had : (a : ℕ) < (d : ℕ) := by omega
  have hbc : (b : ℕ) < (c : ℕ) := by omega
  have hbd : (b : ℕ) < (d : ℕ) := by omega
  have hAB : A ≠ B := by simp only [hA, hB, ne_eq, Prod.mk.injEq]; intro h; omega
  have hAC : A ≠ C := by simp only [hA, hC, ne_eq, Prod.mk.injEq]; intro h; omega
  have hAD : A ≠ D := by simp only [hA, hD, ne_eq, Prod.mk.injEq]; intro h; omega
  have hBC : B ≠ C := by simp only [hB, hC, ne_eq, Prod.mk.injEq]; intro h; omega
  have hBD : B ≠ D := by simp only [hB, hD, ne_eq, Prod.mk.injEq]; intro h; omega
  have hCD : C ≠ D := by simp only [hC, hD, ne_eq, Prod.mk.injEq]; intro h; omega
  -- the exchanging assembly
  set σ : Equiv.Perm (Cell n) := pairSwap A C B D with hσ
  have hsymm : ∀ x : Cell n, σ.symm x = Equiv.swap B D (Equiv.swap A C x) := by
    intro x; rw [hσ]; exact pairSwap_symm_apply A C B D x
  have hsA : σ.symm A = C := by
    rw [hsymm, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hBC.symm hCD]
  have hsC : σ.symm C = A := by
    rw [hsymm, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hAB hAD]
  have hsB : σ.symm B = D := by
    rw [hsymm, Equiv.swap_apply_of_ne_of_ne hAB.symm hBC, Equiv.swap_apply_left]
  have hsD : σ.symm D = B := by
    rw [hsymm, Equiv.swap_apply_of_ne_of_ne hAD.symm hCD.symm, Equiv.swap_apply_right]
  have hsOther : ∀ x : Cell n, x ≠ A → x ≠ B → x ≠ C → x ≠ D → σ.symm x = x := by
    intro x h1 h2 h3 h4
    rw [hsymm, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h4]
  have hplaced : ∀ (x : Cell n) (e : Fin 4),
      placed side (σ, fun _ => 0) x e = side (σ.symm x) e := by
    intro x e
    show side (σ.symm x) (e - 0) = _
    rw [sub_zero]
  -- cells outside row i never move
  have hrowA : (A : Cell n).1 = i := rfl
  have hnotsupp : ∀ r s : Fin n, r ≠ i → ((r, s) : Cell n) ≠ A ∧ ((r, s) : Cell n) ≠ B ∧
      ((r, s) : Cell n) ≠ C ∧ ((r, s) : Cell n) ≠ D := by
    intro r s hr
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [hA, hB, hC, hD, ne_eq, Prod.mk.injEq, not_and] <;> intro h <;> exact absurd h hr
  -- border sides are preserved, because the swapped labels agree
  have hA1 : ¬ OnBorder A 1 := by have := b.isLt; simp only [hA, OnBorder]; omega
  have hC1 : ¬ OnBorder C 1 := by have := d.isLt; simp only [hC, OnBorder]; omega
  have hB3 : ¬ OnBorder B 3 := by simp only [hB, OnBorder]; omega
  have hD3 : ¬ OnBorder D 3 := by simp only [hD, OnBorder]; omega
  have hbordAC : ∀ e : Fin 4, (side C e = none ↔ OnBorder A e) := by
    intro e
    fin_cases e
    · show side C 0 = none ↔ OnBorder A 0
      rw [← hNa]; exact hb A 0
    · show side C 1 = none ↔ OnBorder A 1
      simp only [hA1, iff_false]; rw [hb C 1]; exact hC1
    · show side C 2 = none ↔ OnBorder A 2
      rw [← hSa]; exact hb A 2
    · show side C 3 = none ↔ OnBorder A 3
      rw [← hW]; exact hb A 3
  have hbordCA : ∀ e : Fin 4, (side A e = none ↔ OnBorder C e) := by
    intro e
    fin_cases e
    · show side A 0 = none ↔ OnBorder C 0
      rw [hNa]; exact hb C 0
    · show side A 1 = none ↔ OnBorder C 1
      simp only [hC1, iff_false]; rw [hb A 1]; exact hA1
    · show side A 2 = none ↔ OnBorder C 2
      rw [hSa]; exact hb C 2
    · show side A 3 = none ↔ OnBorder C 3
      rw [hW]; exact hb C 3
  have hbordBD : ∀ e : Fin 4, (side D e = none ↔ OnBorder B e) := by
    intro e
    fin_cases e
    · show side D 0 = none ↔ OnBorder B 0
      rw [← hNb]; exact hb B 0
    · show side D 1 = none ↔ OnBorder B 1
      rw [← hE]; exact hb B 1
    · show side D 2 = none ↔ OnBorder B 2
      rw [← hSb]; exact hb B 2
    · show side D 3 = none ↔ OnBorder B 3
      simp only [hB3, iff_false]; rw [hb D 3]; exact hD3
  have hbordDB : ∀ e : Fin 4, (side B e = none ↔ OnBorder D e) := by
    intro e
    fin_cases e
    · show side B 0 = none ↔ OnBorder D 0
      rw [hNb]; exact hb D 0
    · show side B 1 = none ↔ OnBorder D 1
      rw [hE]; exact hb D 1
    · show side B 2 = none ↔ OnBorder D 2
      rw [hSb]; exact hb D 2
    · show side B 3 = none ↔ OnBorder D 3
      simp only [hD3, iff_false]; rw [hb B 3]; exact hB3
  have hvalid : Valid (placed side (σ, fun _ => 0)) := by
    refine ⟨?_, ?_, ?_⟩
    · -- flats
      intro x e
      rw [hplaced]
      by_cases hxA : x = A
      · rw [hxA, hsA]; exact hbordAC e
      · by_cases hxB : x = B
        · rw [hxB, hsB]; exact hbordBD e
        · by_cases hxC : x = C
          · rw [hxC, hsC]; exact hbordCA e
          · by_cases hxD : x = D
            · rw [hxD, hsD]; exact hbordDB e
            · rw [hsOther x hxA hxB hxC hxD]; exact hb x e
    · -- horizontal joins
      rintro ⟨r, s⟩ ⟨r', s'⟩ hrow hcol
      simp only at hrow hcol
      subst hrow
      rw [hplaced, hplaced]
      by_cases hr : r = i
      · rw [hr]
        have hcolval : (s : ℕ) + 1 = (s' : ℕ) := hcol
        by_cases hsa : s = a
        · have hs' : s' = b := Fin.ext (by rw [← hcolval, hsa, hab])
          rw [hsa, hs', show ((i, a) : Cell n) = A from rfl, show ((i, b) : Cell n) = B from rfl,
            hsA, hsB]
          exact hh C D rfl hcd
        · by_cases hsb : s = b
          · have h1 : s' ≠ a := by intro h; rw [h, hsb] at hcolval; omega
            have h2 : s' ≠ b := by intro h; rw [h, hsb] at hcolval; omega
            have h3 : s' ≠ c := by intro h; rw [h, hsb] at hcolval; omega
            have h4 : s' ≠ d := by intro h; rw [h, hsb] at hcolval; omega
            rw [hsb, show ((i, b) : Cell n) = B from rfl, hsB,
              hsOther (i, s') (by simp [hA, h1]) (by simp [hB, h2]) (by simp [hC, h3])
                (by simp [hD, h4]), ← hE]
            exact hh B (i, s') rfl (by show (b : ℕ) + 1 = (s' : ℕ); rw [← hsb]; exact hcolval)
          · by_cases hsc : s = c
            · have hs' : s' = d := Fin.ext (by rw [← hcolval, hsc, hcd])
              rw [hsc, hs', show ((i, c) : Cell n) = C from rfl,
                show ((i, d) : Cell n) = D from rfl, hsC, hsD]
              exact hh A B rfl hab
            · by_cases hsd : s = d
              · have h1 : s' ≠ a := by intro h; rw [h, hsd] at hcolval; omega
                have h2 : s' ≠ b := by intro h; rw [h, hsd] at hcolval; omega
                have h3 : s' ≠ c := by intro h; rw [h, hsd] at hcolval; omega
                have h4 : s' ≠ d := by intro h; rw [h, hsd] at hcolval; omega
                rw [hsd, show ((i, d) : Cell n) = D from rfl, hsD,
                  hsOther (i, s') (by simp [hA, h1]) (by simp [hB, h2]) (by simp [hC, h3])
                    (by simp [hD, h4]), hE]
                exact hh D (i, s') rfl (by show (d : ℕ) + 1 = (s' : ℕ); rw [← hsd]; exact hcolval)
              · rw [hsOther (i, s) (by simp [hA, hsa]) (by simp [hB, hsb]) (by simp [hC, hsc])
                    (by simp [hD, hsd])]
                by_cases hs'a : s' = a
                · rw [hs'a, show ((i, a) : Cell n) = A from rfl, hsA, ← hW]
                  exact hh (i, s) A rfl (by show (s : ℕ) + 1 = (a : ℕ); rw [← hs'a]; exact hcolval)
                · by_cases hs'b : s' = b
                  · exact absurd (Fin.ext (by rw [hs'b] at hcolval; omega) : s = a) hsa
                  · by_cases hs'c : s' = c
                    · rw [hs'c, show ((i, c) : Cell n) = C from rfl, hsC, hW]
                      exact hh (i, s) C rfl (by show (s : ℕ) + 1 = (c : ℕ); rw [← hs'c]; exact hcolval)
                    · by_cases hs'd : s' = d
                      · exact absurd (Fin.ext (by rw [hs'd] at hcolval; omega) : s = c) hsc
                      · rw [hsOther (i, s') (by simp [hA, hs'a]) (by simp [hB, hs'b])
                          (by simp [hC, hs'c]) (by simp [hD, hs'd])]
                        exact hh (i, s) (i, s') rfl hcol
      · obtain ⟨n1, n2, n3, n4⟩ := hnotsupp r s hr
        obtain ⟨m1, m2, m3, m4⟩ := hnotsupp r s' hr
        rw [hsOther _ n1 n2 n3 n4, hsOther _ m1 m2 m3 m4]
        exact hh (r, s) (r, s') rfl hcol
    · -- vertical joins: the two cells lie in consecutive rows, so at most one is in row i
      rintro ⟨r, s⟩ ⟨r', s'⟩ hcoleq hrowval
      simp only at hcoleq hrowval
      subst hcoleq
      rw [hplaced, hplaced]
      have hne : r ≠ r' := by intro h; rw [h] at hrowval; omega
      by_cases hr : r = i
      · have hr' : r' ≠ i := by rw [← hr]; exact fun h => hne h.symm
        obtain ⟨m1, m2, m3, m4⟩ := hnotsupp r' s hr'
        have hrow : (i : ℕ) + 1 = (r' : ℕ) := by rw [← hr]; exact hrowval
        rw [hsOther _ m1 m2 m3 m4, hr]
        by_cases hsa : s = a
        · rw [hsa, show ((i, a) : Cell n) = A from rfl, hsA, ← hSa]
          exact hv A (r', a) rfl hrow
        · by_cases hsb : s = b
          · rw [hsb, show ((i, b) : Cell n) = B from rfl, hsB, ← hSb]
            exact hv B (r', b) rfl hrow
          · by_cases hsc : s = c
            · rw [hsc, show ((i, c) : Cell n) = C from rfl, hsC, hSa]
              exact hv C (r', c) rfl hrow
            · by_cases hsd : s = d
              · rw [hsd, show ((i, d) : Cell n) = D from rfl, hsD, hSb]
                exact hv D (r', d) rfl hrow
              · rw [hsOther (i, s) (by simp [hA, hsa]) (by simp [hB, hsb]) (by simp [hC, hsc])
                    (by simp [hD, hsd])]
                exact hv (i, s) (r', s) rfl hrow
      · obtain ⟨n1, n2, n3, n4⟩ := hnotsupp r s hr
        rw [hsOther _ n1 n2 n3 n4]
        by_cases hr' : r' = i
        · have hrow : (r : ℕ) + 1 = (i : ℕ) := by rw [← hr']; exact hrowval
          rw [hr']
          by_cases hsa : s = a
          · rw [hsa, show ((i, a) : Cell n) = A from rfl, hsA, ← hNa]
            exact hv (r, a) A rfl hrow
          · by_cases hsb : s = b
            · rw [hsb, show ((i, b) : Cell n) = B from rfl, hsB, ← hNb]
              exact hv (r, b) B rfl hrow
            · by_cases hsc : s = c
              · rw [hsc, show ((i, c) : Cell n) = C from rfl, hsC, hNa]
                exact hv (r, c) C rfl hrow
              · by_cases hsd : s = d
                · rw [hsd, show ((i, d) : Cell n) = D from rfl, hsD, hNb]
                  exact hv (r, d) D rfl hrow
                · rw [hsOther (i, s) (by simp [hA, hsa]) (by simp [hB, hsb]) (by simp [hC, hsc])
                      (by simp [hD, hsd])]
                  exact hv (r, s) (i, s) rfl hrow
        · obtain ⟨m1, m2, m3, m4⟩ := hnotsupp r' s hr'
          rw [hsOther _ m1 m2 m3 m4]
          exact hv (r, s) (r', s) rfl hrowval
  -- the exchange is none of the four rotations
  have hmove : σ A ≠ A := by
    have : σ A = C := by
      rw [hσ]
      show Equiv.swap A C (Equiv.swap B D A) = C
      rw [Equiv.swap_apply_of_ne_of_ne hAB hAD, Equiv.swap_apply_left]
    rw [this]; exact hAC.symm
  have hinj : Function.Injective
      (fun m : Fin 5 =>
        (if h : (m : ℕ) < 4 then
            ⟨QEDE076Rot.rotAsm n ⟨m, h⟩, QEDE076Rot.valid_placed_rotAsm hV ⟨m, h⟩⟩
          else ⟨(σ, fun _ => 0), hvalid⟩ :
          {x : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side x)})) := by
    intro m m' hmm
    dsimp only at hmm
    by_cases h : (m : ℕ) < 4 <;> by_cases h' : (m' : ℕ) < 4
    · rw [dif_pos h, dif_pos h'] at hmm
      have hr := congrArg (fun x => (x.1).2 A) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      exact Fin.ext (by simpa using hr)
    · rw [dif_pos h, dif_neg h'] at hmm
      have hr := congrArg (fun x => (x.1).2 A) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      have hm0 : (m : ℕ) = 0 := by simpa using hr
      have hperm := congrArg (fun x => (x.1).1 A) hmm
      simp only [QEDE076Rot.rotAsm, hm0, pow_zero, Equiv.Perm.coe_one, id_eq] at hperm
      exact absurd hperm.symm hmove
    · rw [dif_neg h, dif_pos h'] at hmm
      have hr := congrArg (fun x => (x.1).2 A) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      have hm0 : (m' : ℕ) = 0 := by simpa using hr.symm
      have hperm := congrArg (fun x => (x.1).1 A) hmm
      simp only [QEDE076Rot.rotAsm, hm0, pow_zero, Equiv.Perm.coe_one, id_eq] at hperm
      exact absurd hperm hmove
    · exact Fin.ext (by omega)
  have hc := Nat.card_le_card_of_injective _ hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  calc 4 < 5 := by norm_num
    _ ≤ numAssemblies side := by simpa [numAssemblies] using hc


end QEDE076Domino


open OpenProblems.QEDE076

namespace QEDE076Domino2

variable {n k : ℕ}

/-- **Two interchangeable dominoes in distant rows give a fifth assembly.**  Companion to
`QEDE076Domino.four_lt_numAssemblies_of_dominoSwap`, which handles two dominoes in one row: here
the dominoes lie in rows at distance at least two, so no cell of one is adjacent to a cell of the
other whatever their columns.  If their six boundary labels agree in pairs, exchanging them is a
valid assembly other than the four rotations. -/
theorem four_lt_numAssemblies_of_dominoSwap_rows {n k : ℕ} {side : Cell n → Fin 4 → Label k}
    (hV : Valid side) (i i' a b c d : Fin n)
    (hab : (a : ℕ) + 1 = (b : ℕ)) (hcd : (c : ℕ) + 1 = (d : ℕ)) (hrows : (i : ℕ) + 1 < (i' : ℕ))
    (hNa : side (i, a) 0 = side (i', c) 0) (hSa : side (i, a) 2 = side (i', c) 2)
    (hNb : side (i, b) 0 = side (i', d) 0) (hSb : side (i, b) 2 = side (i', d) 2)
    (hW : side (i, a) 3 = side (i', c) 3) (hE : side (i, b) 1 = side (i', d) 1) :
    4 < numAssemblies side := by
  have hb := hV.1
  have hh := hV.2.1
  have hv := hV.2.2
  set A : Cell n := (i, a) with hA
  set B : Cell n := (i, b) with hB
  set C : Cell n := (i', c) with hC
  set D : Cell n := (i', d) with hD
  have hii : i ≠ i' := by intro h; rw [h] at hrows; omega
  have hAB : A ≠ B := by simp only [hA, hB, ne_eq, Prod.mk.injEq]; intro h; omega
  have hAC : A ≠ C := by simp only [hA, hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
  have hAD : A ≠ D := by simp only [hA, hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
  have hBC : B ≠ C := by simp only [hB, hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
  have hBD : B ≠ D := by simp only [hB, hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
  have hCD : C ≠ D := by simp only [hC, hD, ne_eq, Prod.mk.injEq]; intro h; omega
  set σ : Equiv.Perm (Cell n) := QEDE076Domino.pairSwap A C B D with hσ
  have hsymm : ∀ x : Cell n, σ.symm x = Equiv.swap B D (Equiv.swap A C x) := by
    intro x; rw [hσ]; exact QEDE076Domino.pairSwap_symm_apply A C B D x
  have hsA : σ.symm A = C := by
    rw [hsymm, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hBC.symm hCD]
  have hsC : σ.symm C = A := by
    rw [hsymm, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hAB hAD]
  have hsB : σ.symm B = D := by
    rw [hsymm, Equiv.swap_apply_of_ne_of_ne hAB.symm hBC, Equiv.swap_apply_left]
  have hsD : σ.symm D = B := by
    rw [hsymm, Equiv.swap_apply_of_ne_of_ne hAD.symm hCD.symm, Equiv.swap_apply_right]
  have hsOther : ∀ x : Cell n, x ≠ A → x ≠ B → x ≠ C → x ≠ D → σ.symm x = x := by
    intro x h1 h2 h3 h4
    rw [hsymm, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h4]
  have hplaced : ∀ (x : Cell n) (e : Fin 4),
      placed side (σ, fun _ => 0) x e = side (σ.symm x) e := by
    intro x e
    show side (σ.symm x) (e - 0) = _
    rw [sub_zero]
  have hnotrow : ∀ r s : Fin n, r ≠ i → r ≠ i' → ((r, s) : Cell n) ≠ A ∧ ((r, s) : Cell n) ≠ B ∧
      ((r, s) : Cell n) ≠ C ∧ ((r, s) : Cell n) ≠ D := by
    intro r s h h'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hA, hB, hC, hD, ne_eq, Prod.mk.injEq, not_and] <;>
      intro hx
    · exact absurd hx h
    · exact absurd hx h
    · exact absurd hx h'
    · exact absurd hx h'
  have hA1 : ¬ OnBorder A 1 := by have := b.isLt; simp only [hA, OnBorder]; omega
  have hC1 : ¬ OnBorder C 1 := by have := d.isLt; simp only [hC, OnBorder]; omega
  have hB3 : ¬ OnBorder B 3 := by simp only [hB, OnBorder]; omega
  have hD3 : ¬ OnBorder D 3 := by simp only [hD, OnBorder]; omega
  have hbordAC : ∀ e : Fin 4, (side C e = none ↔ OnBorder A e) := by
    intro e
    fin_cases e
    · show side C 0 = none ↔ OnBorder A 0
      rw [← hNa]; exact hb A 0
    · show side C 1 = none ↔ OnBorder A 1
      simp only [hA1, iff_false]; rw [hb C 1]; exact hC1
    · show side C 2 = none ↔ OnBorder A 2
      rw [← hSa]; exact hb A 2
    · show side C 3 = none ↔ OnBorder A 3
      rw [← hW]; exact hb A 3
  have hbordCA : ∀ e : Fin 4, (side A e = none ↔ OnBorder C e) := by
    intro e
    fin_cases e
    · show side A 0 = none ↔ OnBorder C 0
      rw [hNa]; exact hb C 0
    · show side A 1 = none ↔ OnBorder C 1
      simp only [hC1, iff_false]; rw [hb A 1]; exact hA1
    · show side A 2 = none ↔ OnBorder C 2
      rw [hSa]; exact hb C 2
    · show side A 3 = none ↔ OnBorder C 3
      rw [hW]; exact hb C 3
  have hbordBD : ∀ e : Fin 4, (side D e = none ↔ OnBorder B e) := by
    intro e
    fin_cases e
    · show side D 0 = none ↔ OnBorder B 0
      rw [← hNb]; exact hb B 0
    · show side D 1 = none ↔ OnBorder B 1
      rw [← hE]; exact hb B 1
    · show side D 2 = none ↔ OnBorder B 2
      rw [← hSb]; exact hb B 2
    · show side D 3 = none ↔ OnBorder B 3
      simp only [hB3, iff_false]; rw [hb D 3]; exact hD3
  have hbordDB : ∀ e : Fin 4, (side B e = none ↔ OnBorder D e) := by
    intro e
    fin_cases e
    · show side B 0 = none ↔ OnBorder D 0
      rw [hNb]; exact hb D 0
    · show side B 1 = none ↔ OnBorder D 1
      rw [hE]; exact hb D 1
    · show side B 2 = none ↔ OnBorder D 2
      rw [hSb]; exact hb D 2
    · show side B 3 = none ↔ OnBorder D 3
      simp only [hD3, iff_false]; rw [hb B 3]; exact hB3
  have hvalid : Valid (placed side (σ, fun _ => 0)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x e
      rw [hplaced]
      by_cases hxA : x = A
      · rw [hxA, hsA]; exact hbordAC e
      · by_cases hxB : x = B
        · rw [hxB, hsB]; exact hbordBD e
        · by_cases hxC : x = C
          · rw [hxC, hsC]; exact hbordCA e
          · by_cases hxD : x = D
            · rw [hxD, hsD]; exact hbordDB e
            · rw [hsOther x hxA hxB hxC hxD]; exact hb x e
    · -- horizontal joins: both cells share a row, so only one domino can be involved
      rintro ⟨r, s⟩ ⟨r', s'⟩ hrow hcol
      simp only at hrow hcol
      subst hrow
      rw [hplaced, hplaced]
      by_cases hr : r = i
      · rw [hr]
        have hcv : (s : ℕ) + 1 = (s' : ℕ) := hcol
        have hiC : ((i, s) : Cell n) ≠ C := by
          simp only [hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        have hiD : ((i, s) : Cell n) ≠ D := by
          simp only [hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        have hiC' : ((i, s') : Cell n) ≠ C := by
          simp only [hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        have hiD' : ((i, s') : Cell n) ≠ D := by
          simp only [hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        by_cases hsa : s = a
        · have hs' : s' = b := Fin.ext (by rw [← hcv, hsa, hab])
          rw [hsa, hs', show ((i, a) : Cell n) = A from rfl, show ((i, b) : Cell n) = B from rfl,
            hsA, hsB]
          exact hh C D rfl hcd
        · by_cases hsb : s = b
          · have h1 : s' ≠ a := by intro h; rw [h, hsb] at hcv; omega
            have h2 : s' ≠ b := by intro h; rw [h, hsb] at hcv; omega
            rw [hsb, show ((i, b) : Cell n) = B from rfl, hsB,
              hsOther (i, s') (by simp [hA, h1]) (by simp [hB, h2]) hiC' hiD', ← hE]
            exact hh B (i, s') rfl (by show (b : ℕ) + 1 = (s' : ℕ); rw [← hsb]; exact hcv)
          · rw [hsOther (i, s) (by simp [hA, hsa]) (by simp [hB, hsb]) hiC hiD]
            by_cases hs'a : s' = a
            · rw [hs'a, show ((i, a) : Cell n) = A from rfl, hsA, ← hW]
              exact hh (i, s) A rfl (by show (s : ℕ) + 1 = (a : ℕ); rw [← hs'a]; exact hcv)
            · by_cases hs'b : s' = b
              · exact absurd (Fin.ext (by rw [hs'b] at hcv; omega) : s = a) hsa
              · rw [hsOther (i, s') (by simp [hA, hs'a]) (by simp [hB, hs'b]) hiC' hiD']
                exact hh (i, s) (i, s') rfl hcol
      · by_cases hr' : r = i'
        · rw [hr']
          have hcv : (s : ℕ) + 1 = (s' : ℕ) := hcol
          have hiA : ((i', s) : Cell n) ≠ A := by
            simp only [hA, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          have hiB : ((i', s) : Cell n) ≠ B := by
            simp only [hB, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          have hiA' : ((i', s') : Cell n) ≠ A := by
            simp only [hA, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          have hiB' : ((i', s') : Cell n) ≠ B := by
            simp only [hB, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          by_cases hsc : s = c
          · have hs' : s' = d := Fin.ext (by rw [← hcv, hsc, hcd])
            rw [hsc, hs', show ((i', c) : Cell n) = C from rfl, show ((i', d) : Cell n) = D from rfl,
              hsC, hsD]
            exact hh A B rfl hab
          · by_cases hsd : s = d
            · have h1 : s' ≠ c := by intro h; rw [h, hsd] at hcv; omega
              have h2 : s' ≠ d := by intro h; rw [h, hsd] at hcv; omega
              rw [hsd, show ((i', d) : Cell n) = D from rfl, hsD,
                hsOther (i', s') hiA' hiB' (by simp [hC, h1]) (by simp [hD, h2]), hE]
              exact hh D (i', s') rfl (by show (d : ℕ) + 1 = (s' : ℕ); rw [← hsd]; exact hcv)
            · rw [hsOther (i', s) hiA hiB (by simp [hC, hsc]) (by simp [hD, hsd])]
              by_cases hs'c : s' = c
              · rw [hs'c, show ((i', c) : Cell n) = C from rfl, hsC, hW]
                exact hh (i', s) C rfl (by show (s : ℕ) + 1 = (c : ℕ); rw [← hs'c]; exact hcv)
              · by_cases hs'd : s' = d
                · exact absurd (Fin.ext (by rw [hs'd] at hcv; omega) : s = c) hsc
                · rw [hsOther (i', s') hiA' hiB' (by simp [hC, hs'c]) (by simp [hD, hs'd])]
                  exact hh (i', s) (i', s') rfl hcol
        · obtain ⟨n1, n2, n3, n4⟩ := hnotrow r s hr hr'
          obtain ⟨m1, m2, m3, m4⟩ := hnotrow r s' hr hr'
          rw [hsOther _ n1 n2 n3 n4, hsOther _ m1 m2 m3 m4]
          exact hh (r, s) (r, s') rfl hcol
    · -- vertical joins: the rows are at distance at least two, so one cell at most moves
      rintro ⟨r, s⟩ ⟨r', s'⟩ hcoleq hrowval
      simp only at hcoleq hrowval
      subst hcoleq
      rw [hplaced, hplaced]
      by_cases hr : r = i
      · have e1 : r' ≠ i := by intro h; rw [hr, h] at hrowval; omega
        have e2 : r' ≠ i' := by intro h; rw [hr, h] at hrowval; omega
        obtain ⟨m1, m2, m3, m4⟩ := hnotrow r' s e1 e2
        have hrw : (i : ℕ) + 1 = (r' : ℕ) := by rw [← hr]; exact hrowval
        rw [hsOther _ m1 m2 m3 m4, hr]
        have hiC : ((i, s) : Cell n) ≠ C := by
          simp only [hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        have hiD : ((i, s) : Cell n) ≠ D := by
          simp only [hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        by_cases hsa : s = a
        · rw [hsa, show ((i, a) : Cell n) = A from rfl, hsA, ← hSa]
          exact hv A (r', a) rfl hrw
        · by_cases hsb : s = b
          · rw [hsb, show ((i, b) : Cell n) = B from rfl, hsB, ← hSb]
            exact hv B (r', b) rfl hrw
          · rw [hsOther (i, s) (by simp [hA, hsa]) (by simp [hB, hsb]) hiC hiD]
            exact hv (i, s) (r', s) rfl hrw
      · by_cases hr2 : r = i'
        · have e1 : r' ≠ i := by intro h; rw [hr2, h] at hrowval; omega
          have e2 : r' ≠ i' := by intro h; rw [hr2, h] at hrowval; omega
          obtain ⟨m1, m2, m3, m4⟩ := hnotrow r' s e1 e2
          have hrw : (i' : ℕ) + 1 = (r' : ℕ) := by rw [← hr2]; exact hrowval
          rw [hsOther _ m1 m2 m3 m4, hr2]
          have hiA : ((i', s) : Cell n) ≠ A := by
            simp only [hA, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          have hiB : ((i', s) : Cell n) ≠ B := by
            simp only [hB, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          by_cases hsc : s = c
          · rw [hsc, show ((i', c) : Cell n) = C from rfl, hsC, hSa]
            exact hv C (r', c) rfl hrw
          · by_cases hsd : s = d
            · rw [hsd, show ((i', d) : Cell n) = D from rfl, hsD, hSb]
              exact hv D (r', d) rfl hrw
            · rw [hsOther (i', s) hiA hiB (by simp [hC, hsc]) (by simp [hD, hsd])]
              exact hv (i', s) (r', s) rfl hrw
        · obtain ⟨n1, n2, n3, n4⟩ := hnotrow r s hr hr2
          rw [hsOther _ n1 n2 n3 n4]
          by_cases hp : r' = i
          · rw [hp]
            have hrw : (r : ℕ) + 1 = (i : ℕ) := by rw [← hp]; exact hrowval
            have hiC : ((i, s) : Cell n) ≠ C := by
              simp only [hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
            have hiD : ((i, s) : Cell n) ≠ D := by
              simp only [hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
            by_cases hsa : s = a
            · rw [hsa, show ((i, a) : Cell n) = A from rfl, hsA, ← hNa]
              exact hv (r, a) A rfl hrw
            · by_cases hsb : s = b
              · rw [hsb, show ((i, b) : Cell n) = B from rfl, hsB, ← hNb]
                exact hv (r, b) B rfl hrw
              · rw [hsOther (i, s) (by simp [hA, hsa]) (by simp [hB, hsb]) hiC hiD]
                exact hv (r, s) (i, s) rfl hrw
          · by_cases hp' : r' = i'
            · rw [hp']
              have hrw : (r : ℕ) + 1 = (i' : ℕ) := by rw [← hp']; exact hrowval
              have hiA : ((i', s) : Cell n) ≠ A := by
                simp only [hA, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
              have hiB : ((i', s) : Cell n) ≠ B := by
                simp only [hB, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
              by_cases hsc : s = c
              · rw [hsc, show ((i', c) : Cell n) = C from rfl, hsC, hNa]
                exact hv (r, c) C rfl hrw
              · by_cases hsd : s = d
                · rw [hsd, show ((i', d) : Cell n) = D from rfl, hsD, hNb]
                  exact hv (r, d) D rfl hrw
                · rw [hsOther (i', s) hiA hiB (by simp [hC, hsc]) (by simp [hD, hsd])]
                  exact hv (r, s) (i', s) rfl hrw
            · obtain ⟨m1, m2, m3, m4⟩ := hnotrow r' s hp hp'
              rw [hsOther _ m1 m2 m3 m4]
              exact hv (r, s) (r', s) rfl hrowval
  have hmove : σ A ≠ A := by
    have hcc : σ A = C := by
      rw [hσ]
      show Equiv.swap A C (Equiv.swap B D A) = C
      rw [Equiv.swap_apply_of_ne_of_ne hAB hAD, Equiv.swap_apply_left]
    rw [hcc]; exact hAC.symm
  have hinj : Function.Injective
      (fun m : Fin 5 =>
        (if h : (m : ℕ) < 4 then
            ⟨QEDE076Rot.rotAsm n ⟨m, h⟩, QEDE076Rot.valid_placed_rotAsm hV ⟨m, h⟩⟩
          else ⟨(σ, fun _ => 0), hvalid⟩ :
          {x : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side x)})) := by
    intro m m' hmm
    dsimp only at hmm
    by_cases h : (m : ℕ) < 4 <;> by_cases h' : (m' : ℕ) < 4
    · rw [dif_pos h, dif_pos h'] at hmm
      have hr := congrArg (fun x => (x.1).2 A) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      exact Fin.ext (by simpa using hr)
    · rw [dif_pos h, dif_neg h'] at hmm
      have hr := congrArg (fun x => (x.1).2 A) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      have hm0 : (m : ℕ) = 0 := by simpa using hr
      have hperm := congrArg (fun x => (x.1).1 A) hmm
      simp only [QEDE076Rot.rotAsm, hm0, pow_zero, Equiv.Perm.coe_one, id_eq] at hperm
      exact absurd hperm.symm hmove
    · rw [dif_neg h, dif_pos h'] at hmm
      have hr := congrArg (fun x => (x.1).2 A) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      have hm0 : (m' : ℕ) = 0 := by simpa using hr.symm
      have hperm := congrArg (fun x => (x.1).1 A) hmm
      simp only [QEDE076Rot.rotAsm, hm0, pow_zero, Equiv.Perm.coe_one, id_eq] at hperm
      exact absurd hperm hmove
    · exact Fin.ext (by omega)
  have hcard := Nat.card_le_card_of_injective _ hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  calc 4 < 5 := by norm_num
    _ ≤ numAssemblies side := by simpa [numAssemblies] using hcard

end QEDE076Domino2


open OpenProblems.QEDE076

namespace QEDE076Domino3

variable {n k : ℕ}

/-- **Two interchangeable dominoes in adjacent rows give a fifth assembly.**  The last case left
open by the same-row and distant-row versions: the dominoes sit in consecutive rows, and their
columns are disjoint (the left one ends before the right one starts), which is exactly what keeps
no cell of one adjacent to a cell of the other.  Together the three results cover every pair of
horizontal dominoes that are not adjacent to each other. -/
theorem four_lt_numAssemblies_of_dominoSwap_adjRows {n k : ℕ} {side : Cell n → Fin 4 → Label k}
    (hV : Valid side) (i i' a b c d : Fin n)
    (hab : (a : ℕ) + 1 = (b : ℕ)) (hcd : (c : ℕ) + 1 = (d : ℕ)) (hrow : (i : ℕ) + 1 = (i' : ℕ))
    (hcol : (b : ℕ) < (c : ℕ))
    (hNa : side (i, a) 0 = side (i', c) 0) (hSa : side (i, a) 2 = side (i', c) 2)
    (hNb : side (i, b) 0 = side (i', d) 0) (hSb : side (i, b) 2 = side (i', d) 2)
    (hW : side (i, a) 3 = side (i', c) 3) (hE : side (i, b) 1 = side (i', d) 1) :
    4 < numAssemblies side := by
  have hb := hV.1
  have hh := hV.2.1
  have hv := hV.2.2
  set A : Cell n := (i, a) with hA
  set B : Cell n := (i, b) with hB
  set C : Cell n := (i', c) with hC
  set D : Cell n := (i', d) with hD
  have hii : i ≠ i' := by intro h; rw [h] at hrow; omega
  have hAB : A ≠ B := by simp only [hA, hB, ne_eq, Prod.mk.injEq]; intro h; omega
  have hAC : A ≠ C := by simp only [hA, hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
  have hAD : A ≠ D := by simp only [hA, hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
  have hBC : B ≠ C := by simp only [hB, hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
  have hBD : B ≠ D := by simp only [hB, hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
  have hCD : C ≠ D := by simp only [hC, hD, ne_eq, Prod.mk.injEq]; intro h; omega
  set σ : Equiv.Perm (Cell n) := QEDE076Domino.pairSwap A C B D with hσ
  have hsymm : ∀ x : Cell n, σ.symm x = Equiv.swap B D (Equiv.swap A C x) := by
    intro x; rw [hσ]; exact QEDE076Domino.pairSwap_symm_apply A C B D x
  have hsA : σ.symm A = C := by
    rw [hsymm, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hBC.symm hCD]
  have hsC : σ.symm C = A := by
    rw [hsymm, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hAB hAD]
  have hsB : σ.symm B = D := by
    rw [hsymm, Equiv.swap_apply_of_ne_of_ne hAB.symm hBC, Equiv.swap_apply_left]
  have hsD : σ.symm D = B := by
    rw [hsymm, Equiv.swap_apply_of_ne_of_ne hAD.symm hCD.symm, Equiv.swap_apply_right]
  have hsOther : ∀ x : Cell n, x ≠ A → x ≠ B → x ≠ C → x ≠ D → σ.symm x = x := by
    intro x h1 h2 h3 h4
    rw [hsymm, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h4]
  have hplaced : ∀ (x : Cell n) (e : Fin 4),
      placed side (σ, fun _ => 0) x e = side (σ.symm x) e := by
    intro x e
    show side (σ.symm x) (e - 0) = _
    rw [sub_zero]
  have hnotrow : ∀ r s : Fin n, r ≠ i → r ≠ i' → ((r, s) : Cell n) ≠ A ∧ ((r, s) : Cell n) ≠ B ∧
      ((r, s) : Cell n) ≠ C ∧ ((r, s) : Cell n) ≠ D := by
    intro r s h h'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hA, hB, hC, hD, ne_eq, Prod.mk.injEq, not_and] <;>
      intro hx
    · exact absurd hx h
    · exact absurd hx h
    · exact absurd hx h'
    · exact absurd hx h'
  have hA1 : ¬ OnBorder A 1 := by have := b.isLt; simp only [hA, OnBorder]; omega
  have hC1 : ¬ OnBorder C 1 := by have := d.isLt; simp only [hC, OnBorder]; omega
  have hB3 : ¬ OnBorder B 3 := by simp only [hB, OnBorder]; omega
  have hD3 : ¬ OnBorder D 3 := by simp only [hD, OnBorder]; omega
  have hbordAC : ∀ e : Fin 4, (side C e = none ↔ OnBorder A e) := by
    intro e
    fin_cases e
    · show side C 0 = none ↔ OnBorder A 0
      rw [← hNa]; exact hb A 0
    · show side C 1 = none ↔ OnBorder A 1
      simp only [hA1, iff_false]; rw [hb C 1]; exact hC1
    · show side C 2 = none ↔ OnBorder A 2
      rw [← hSa]; exact hb A 2
    · show side C 3 = none ↔ OnBorder A 3
      rw [← hW]; exact hb A 3
  have hbordCA : ∀ e : Fin 4, (side A e = none ↔ OnBorder C e) := by
    intro e
    fin_cases e
    · show side A 0 = none ↔ OnBorder C 0
      rw [hNa]; exact hb C 0
    · show side A 1 = none ↔ OnBorder C 1
      simp only [hC1, iff_false]; rw [hb A 1]; exact hA1
    · show side A 2 = none ↔ OnBorder C 2
      rw [hSa]; exact hb C 2
    · show side A 3 = none ↔ OnBorder C 3
      rw [hW]; exact hb C 3
  have hbordBD : ∀ e : Fin 4, (side D e = none ↔ OnBorder B e) := by
    intro e
    fin_cases e
    · show side D 0 = none ↔ OnBorder B 0
      rw [← hNb]; exact hb B 0
    · show side D 1 = none ↔ OnBorder B 1
      rw [← hE]; exact hb B 1
    · show side D 2 = none ↔ OnBorder B 2
      rw [← hSb]; exact hb B 2
    · show side D 3 = none ↔ OnBorder B 3
      simp only [hB3, iff_false]; rw [hb D 3]; exact hD3
  have hbordDB : ∀ e : Fin 4, (side B e = none ↔ OnBorder D e) := by
    intro e
    fin_cases e
    · show side B 0 = none ↔ OnBorder D 0
      rw [hNb]; exact hb D 0
    · show side B 1 = none ↔ OnBorder D 1
      rw [hE]; exact hb D 1
    · show side B 2 = none ↔ OnBorder D 2
      rw [hSb]; exact hb D 2
    · show side B 3 = none ↔ OnBorder D 3
      simp only [hD3, iff_false]; rw [hb B 3]; exact hB3
  have hvalid : Valid (placed side (σ, fun _ => 0)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x e
      rw [hplaced]
      by_cases hxA : x = A
      · rw [hxA, hsA]; exact hbordAC e
      · by_cases hxB : x = B
        · rw [hxB, hsB]; exact hbordBD e
        · by_cases hxC : x = C
          · rw [hxC, hsC]; exact hbordCA e
          · by_cases hxD : x = D
            · rw [hxD, hsD]; exact hbordDB e
            · rw [hsOther x hxA hxB hxC hxD]; exact hb x e
    · -- horizontal joins: both cells share a row, so only one domino can be involved
      rintro ⟨r, s⟩ ⟨r', s'⟩ hrow hcol
      simp only at hrow hcol
      subst hrow
      rw [hplaced, hplaced]
      by_cases hr : r = i
      · rw [hr]
        have hcv : (s : ℕ) + 1 = (s' : ℕ) := hcol
        have hiC : ((i, s) : Cell n) ≠ C := by
          simp only [hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        have hiD : ((i, s) : Cell n) ≠ D := by
          simp only [hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        have hiC' : ((i, s') : Cell n) ≠ C := by
          simp only [hC, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        have hiD' : ((i, s') : Cell n) ≠ D := by
          simp only [hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii
        by_cases hsa : s = a
        · have hs' : s' = b := Fin.ext (by rw [← hcv, hsa, hab])
          rw [hsa, hs', show ((i, a) : Cell n) = A from rfl, show ((i, b) : Cell n) = B from rfl,
            hsA, hsB]
          exact hh C D rfl hcd
        · by_cases hsb : s = b
          · have h1 : s' ≠ a := by intro h; rw [h, hsb] at hcv; omega
            have h2 : s' ≠ b := by intro h; rw [h, hsb] at hcv; omega
            rw [hsb, show ((i, b) : Cell n) = B from rfl, hsB,
              hsOther (i, s') (by simp [hA, h1]) (by simp [hB, h2]) hiC' hiD', ← hE]
            exact hh B (i, s') rfl (by show (b : ℕ) + 1 = (s' : ℕ); rw [← hsb]; exact hcv)
          · rw [hsOther (i, s) (by simp [hA, hsa]) (by simp [hB, hsb]) hiC hiD]
            by_cases hs'a : s' = a
            · rw [hs'a, show ((i, a) : Cell n) = A from rfl, hsA, ← hW]
              exact hh (i, s) A rfl (by show (s : ℕ) + 1 = (a : ℕ); rw [← hs'a]; exact hcv)
            · by_cases hs'b : s' = b
              · exact absurd (Fin.ext (by rw [hs'b] at hcv; omega) : s = a) hsa
              · rw [hsOther (i, s') (by simp [hA, hs'a]) (by simp [hB, hs'b]) hiC' hiD']
                exact hh (i, s) (i, s') rfl hcol
      · by_cases hr' : r = i'
        · rw [hr']
          have hcv : (s : ℕ) + 1 = (s' : ℕ) := hcol
          have hiA : ((i', s) : Cell n) ≠ A := by
            simp only [hA, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          have hiB : ((i', s) : Cell n) ≠ B := by
            simp only [hB, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          have hiA' : ((i', s') : Cell n) ≠ A := by
            simp only [hA, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          have hiB' : ((i', s') : Cell n) ≠ B := by
            simp only [hB, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii
          by_cases hsc : s = c
          · have hs' : s' = d := Fin.ext (by rw [← hcv, hsc, hcd])
            rw [hsc, hs', show ((i', c) : Cell n) = C from rfl, show ((i', d) : Cell n) = D from rfl,
              hsC, hsD]
            exact hh A B rfl hab
          · by_cases hsd : s = d
            · have h1 : s' ≠ c := by intro h; rw [h, hsd] at hcv; omega
              have h2 : s' ≠ d := by intro h; rw [h, hsd] at hcv; omega
              rw [hsd, show ((i', d) : Cell n) = D from rfl, hsD,
                hsOther (i', s') hiA' hiB' (by simp [hC, h1]) (by simp [hD, h2]), hE]
              exact hh D (i', s') rfl (by show (d : ℕ) + 1 = (s' : ℕ); rw [← hsd]; exact hcv)
            · rw [hsOther (i', s) hiA hiB (by simp [hC, hsc]) (by simp [hD, hsd])]
              by_cases hs'c : s' = c
              · rw [hs'c, show ((i', c) : Cell n) = C from rfl, hsC, hW]
                exact hh (i', s) C rfl (by show (s : ℕ) + 1 = (c : ℕ); rw [← hs'c]; exact hcv)
              · by_cases hs'd : s' = d
                · exact absurd (Fin.ext (by rw [hs'd] at hcv; omega) : s = c) hsc
                · rw [hsOther (i', s') hiA' hiB' (by simp [hC, hs'c]) (by simp [hD, hs'd])]
                  exact hh (i', s) (i', s') rfl hcol
        · obtain ⟨n1, n2, n3, n4⟩ := hnotrow r s hr hr'
          obtain ⟨m1, m2, m3, m4⟩ := hnotrow r s' hr hr'
          rw [hsOther _ n1 n2 n3 n4, hsOther _ m1 m2 m3 m4]
          exact hh (r, s) (r, s') rfl hcol
    · -- vertical joins: the rows are consecutive, but the column sets are disjoint, so such a
      -- join still touches at most one of the two dominoes
      rintro ⟨r, s⟩ ⟨r', s'⟩ hcoleq hrowval
      simp only at hcoleq hrowval
      subst hcoleq
      rw [hplaced, hplaced]
      have hac : a ≠ c := by intro h; rw [h] at hab; omega
      have had : a ≠ d := by intro h; rw [h] at hab; omega
      have hbc : b ≠ c := by intro h; rw [h] at hcol; omega
      have hbd : b ≠ d := by intro h; rw [h] at hcol; omega
      have rowI : ∀ t : Fin n, ((i, t) : Cell n) ≠ C ∧ ((i, t) : Cell n) ≠ D := by
        intro t
        constructor <;>
          (simp only [hC, hD, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hii)
      have rowI' : ∀ t : Fin n, ((i', t) : Cell n) ≠ A ∧ ((i', t) : Cell n) ≠ B := by
        intro t
        constructor <;>
          (simp only [hA, hB, ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hii)
      by_cases hr : r = i
      · have hr2 : r' = i' := Fin.ext (by rw [← hrowval, hr]; exact hrow)
        rw [hr, hr2]
        by_cases hsa : s = a
        · rw [hsa, show ((i, a) : Cell n) = A from rfl, hsA,
            hsOther (i', a) (rowI' a).1 (rowI' a).2
              (by simp only [hC, ne_eq, Prod.mk.injEq, not_and]; intro _; exact hac)
              (by simp only [hD, ne_eq, Prod.mk.injEq, not_and]; intro _; exact had), ← hSa]
          exact hv A (i', a) rfl (by show (i : ℕ) + 1 = (i' : ℕ); exact hrow)
        · by_cases hsb : s = b
          · rw [hsb, show ((i, b) : Cell n) = B from rfl, hsB,
              hsOther (i', b) (rowI' b).1 (rowI' b).2
                (by simp only [hC, ne_eq, Prod.mk.injEq, not_and]; intro _; exact hbc)
                (by simp only [hD, ne_eq, Prod.mk.injEq, not_and]; intro _; exact hbd), ← hSb]
            exact hv B (i', b) rfl (by show (i : ℕ) + 1 = (i' : ℕ); exact hrow)
          · rw [hsOther (i, s) (by simp [hA, hsa]) (by simp [hB, hsb]) (rowI s).1 (rowI s).2]
            by_cases hsc : s = c
            · rw [hsc, show ((i', c) : Cell n) = C from rfl, hsC, hNa]
              exact hv (i, c) C rfl (by show (i : ℕ) + 1 = (i' : ℕ); exact hrow)
            · by_cases hsd : s = d
              · rw [hsd, show ((i', d) : Cell n) = D from rfl, hsD, hNb]
                exact hv (i, d) D rfl (by show (i : ℕ) + 1 = (i' : ℕ); exact hrow)
              · rw [hsOther (i', s) (rowI' s).1 (rowI' s).2 (by simp [hC, hsc]) (by simp [hD, hsd])]
                exact hv (i, s) (i', s) rfl (by show (i : ℕ) + 1 = (i' : ℕ); exact hrow)
      · by_cases hr2 : r = i'
        · -- the upper cell is in the lower domino's row; the cell below is in neither row
          have e1 : r' ≠ i := by intro h; rw [hr2, h] at hrowval; omega
          have e2 : r' ≠ i' := by intro h; rw [hr2, h] at hrowval; omega
          obtain ⟨m1, m2, m3, m4⟩ := hnotrow r' s e1 e2
          have hrw : (i' : ℕ) + 1 = (r' : ℕ) := by rw [← hr2]; exact hrowval
          rw [hsOther _ m1 m2 m3 m4, hr2]
          by_cases hsc : s = c
          · rw [hsc, show ((i', c) : Cell n) = C from rfl, hsC, hSa]
            exact hv C (r', c) rfl hrw
          · by_cases hsd : s = d
            · rw [hsd, show ((i', d) : Cell n) = D from rfl, hsD, hSb]
              exact hv D (r', d) rfl hrw
            · rw [hsOther (i', s) (rowI' s).1 (rowI' s).2 (by simp [hC, hsc]) (by simp [hD, hsd])]
              exact hv (i', s) (r', s) rfl hrw
        · obtain ⟨n1, n2, n3, n4⟩ := hnotrow r s hr hr2
          rw [hsOther _ n1 n2 n3 n4]
          by_cases hp : r' = i
          · rw [hp]
            have hrw : (r : ℕ) + 1 = (i : ℕ) := by rw [← hp]; exact hrowval
            by_cases hsa : s = a
            · rw [hsa, show ((i, a) : Cell n) = A from rfl, hsA, ← hNa]
              exact hv (r, a) A rfl hrw
            · by_cases hsb : s = b
              · rw [hsb, show ((i, b) : Cell n) = B from rfl, hsB, ← hNb]
                exact hv (r, b) B rfl hrw
              · rw [hsOther (i, s) (by simp [hA, hsa]) (by simp [hB, hsb]) (rowI s).1 (rowI s).2]
                exact hv (r, s) (i, s) rfl hrw
          · by_cases hp' : r' = i'
            · rw [hp']
              have hrw : (r : ℕ) + 1 = (i' : ℕ) := by rw [← hp']; exact hrowval
              by_cases hsc : s = c
              · rw [hsc, show ((i', c) : Cell n) = C from rfl, hsC, hNa]
                exact hv (r, c) C rfl hrw
              · by_cases hsd : s = d
                · rw [hsd, show ((i', d) : Cell n) = D from rfl, hsD, hNb]
                  exact hv (r, d) D rfl hrw
                · rw [hsOther (i', s) (rowI' s).1 (rowI' s).2 (by simp [hC, hsc])
                      (by simp [hD, hsd])]
                  exact hv (r, s) (i', s) rfl hrw
            · obtain ⟨m1, m2, m3, m4⟩ := hnotrow r' s hp hp'
              rw [hsOther _ m1 m2 m3 m4]
              exact hv (r, s) (r', s) rfl hrowval
  have hmove : σ A ≠ A := by
    have hcc : σ A = C := by
      rw [hσ]
      show Equiv.swap A C (Equiv.swap B D A) = C
      rw [Equiv.swap_apply_of_ne_of_ne hAB hAD, Equiv.swap_apply_left]
    rw [hcc]; exact hAC.symm
  have hinj : Function.Injective
      (fun m : Fin 5 =>
        (if h : (m : ℕ) < 4 then
            ⟨QEDE076Rot.rotAsm n ⟨m, h⟩, QEDE076Rot.valid_placed_rotAsm hV ⟨m, h⟩⟩
          else ⟨(σ, fun _ => 0), hvalid⟩ :
          {x : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side x)})) := by
    intro m m' hmm
    dsimp only at hmm
    by_cases h : (m : ℕ) < 4 <;> by_cases h' : (m' : ℕ) < 4
    · rw [dif_pos h, dif_pos h'] at hmm
      have hr := congrArg (fun x => (x.1).2 A) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      exact Fin.ext (by simpa using hr)
    · rw [dif_pos h, dif_neg h'] at hmm
      have hr := congrArg (fun x => (x.1).2 A) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      have hm0 : (m : ℕ) = 0 := by simpa using hr
      have hperm := congrArg (fun x => (x.1).1 A) hmm
      simp only [QEDE076Rot.rotAsm, hm0, pow_zero, Equiv.Perm.coe_one, id_eq] at hperm
      exact absurd hperm.symm hmove
    · rw [dif_neg h, dif_pos h'] at hmm
      have hr := congrArg (fun x => (x.1).2 A) hmm
      simp only [QEDE076Rot.rotAsm] at hr
      have hm0 : (m' : ℕ) = 0 := by simpa using hr.symm
      have hperm := congrArg (fun x => (x.1).1 A) hmm
      simp only [QEDE076Rot.rotAsm, hm0, pow_zero, Equiv.Perm.coe_one, id_eq] at hperm
      exact absurd hperm hmove
    · exact Fin.ext (by omega)
  have hcard := Nat.card_le_card_of_injective _ hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  calc 4 < 5 := by norm_num
    _ ≤ numAssemblies side := by simpa [numAssemblies] using hcard

end QEDE076Domino3

theorem solution {n k : ℕ} {side : Cell n → Fin 4 → Label k}
    (hV : Valid side) (i i' a b c d : Fin n)
    (hab : (a : ℕ) + 1 = (b : ℕ)) (hcd : (c : ℕ) + 1 = (d : ℕ)) (hrow : (i : ℕ) + 1 = (i' : ℕ))
    (hcol : (b : ℕ) < (c : ℕ))
    (hNa : side (i, a) 0 = side (i', c) 0) (hSa : side (i, a) 2 = side (i', c) 2)
    (hNb : side (i, b) 0 = side (i', d) 0) (hSb : side (i, b) 2 = side (i', d) 2)
    (hW : side (i, a) 3 = side (i', c) 3) (hE : side (i, b) 1 = side (i', d) 1) :
    4 < numAssemblies side :=
  QEDE076Domino3.four_lt_numAssemblies_of_dominoSwap_adjRows hV i i' a b c d hab hcd hrow hcol
    hNa hSa hNb hSb hW hE
