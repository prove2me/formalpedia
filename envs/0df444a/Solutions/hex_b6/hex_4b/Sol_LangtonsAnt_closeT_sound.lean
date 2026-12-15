-- Prove2me | solution 1 for LangtonsAnt.closeT_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:33.729537+00:00
-- url     : https://prove2.me/submissions/ae640848-a7c3-4adb-911c-0d237b5e0ce4

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
import Theorems.hex_f5.hex_3f.Thm_LangtonsAnt_boxAt_const
import Theorems.hex_60.hex_12.Thm_LangtonsAnt_boxSub_at
import Theorems.hex_d2.hex_7b.Thm_LangtonsAnt_upd_self
import Theorems.hex_3e.hex_cd.Thm_LangtonsAnt_upd_upd

/-
Closing single states, and trees for boxes.

* `closeState f g` (and `closeStateW near g`, in which the walk over the near cells is an argument)
  walks along the run of a state from a time `t` on. It finds the highway of
  the state. Every cell on which the ant stands for the first time before `EXTRA` periods after
  the certificate gives a state with one more cell, which `f` has to close; the state of its run
  at the contact is that of the walk with the cell made black (`snap_run`), so the run is not
  begun again. The cells of the next period give boxes with one parameter, the number of periods
  of the final highway, which `g` has to close; a cell on which the ant has stood since the
  certificate gives none, since its family is that of the earlier visit.
  `closeState_sound`: if `f` closes states to the depth `r` and `g` closes boxes to the depth `r`,
  `closeState f g` closes states to the depth `r + 1`.
* `singleFrom` is the function for the depth 0: it finds the highway.
* `scratch f` runs a state from the start to the first time at which the ant stands on the first
  cell of its list, and gives it to `f`.
* `closeT` reads a tree for a box, as `coverT` of `CoverBox.lean` does; what it asks of a box
  without parameters and of a box that is the family of a line are arguments. `closeT_sound`: if
  these two establish a property of the members, the tree establishes it for the box.
-/

namespace LangtonsAnt

/-! ### The depth 0 -/

/-! ### The walk: the cells of the run, one by one -/

/-! ### Closing a state -/

/-! ### A state, from its start -/

/-! ### Trees -/

theorem slabsT_sound {Q : List Cell → Prop} {f : Box → List Int → Option (List Int)} {mk : Nat → Box}
    (hf : ∀ B toks rest, f B toks = some rest → ∀ ν, Q (boxAt B ν)) :
    ∀ (cnt v : Nat) (toks rest : List Int), slabsT f mk cnt v toks = some rest →
      ∀ u, v ≤ u → u < v + cnt → ∀ ν, Q (boxAt (mk u) ν)
  | 0, _, _, _, _, _, h1, h2, _ => by omega
  | cnt + 1, v, toks, rest, h, u, h1, h2, ν => by
    unfold slabsT at h
    cases hc : f (mk v) toks with
    | none => rw [hc] at h; exact absurd h (by simp)
    | some toks' =>
      rw [hc] at h
      by_cases e : u = v
      · rw [e]
        exact hf _ _ _ hc ν
      · exact slabsT_sound hf cnt (v + 1) toks' rest h u (by omega) (by omega) ν

end LangtonsAnt

open LangtonsAnt in
theorem solution {Q : List Cell → Prop} {k : Nat} {single : Nat → List Cell → Bool}
    {leaf : Box → Line → List Use → Bool}
    (hsingle : ∀ f ζ, single f ζ = true → Q ζ)
    (hleaf : ∀ B l us, leafFits k B l us = true → leaf B l us = true → ∀ ν, Q (boxAt B ν)) :
    ∀ (fuel : Nat) (B : Box) (toks rest : List Int),
      closeT k single leaf fuel B toks = some rest → ∀ ν, Q (boxAt B ν)
| 0, _, _, _, h, _ => absurd h (by simp [closeT])
  | fuel + 1, B, toks, rest, h, ν => by
    have ih := solution hsingle hleaf fuel
    unfold closeT at h
    cases toks with
    | nil => exact absurd h (by simp)
    | cons tag r =>
      dsimp only at h
      by_cases h0 : tag = 0
      · rw [if_pos h0] at h
        cases r with
        | nil => exact absurd h (by simp)
        | cons f r' =>
          dsimp only at h
          by_cases hc : (constB B && single f.toNat (B.map (·.1))) = true
          · rw [Bool.and_eq_true] at hc
            rw [boxAt_const hc.1 ν]
            exact hsingle _ _ hc.2
          · rw [if_neg hc] at h
            exact absurd h (by simp)
      · rw [if_neg h0] at h
        by_cases h1 : tag = 1
        · rw [if_pos h1] at h
          cases hl : readLine r with
          | none => rw [hl] at h; exact absurd h (by simp)
          | some x =>
            obtain ⟨l, r1⟩ := x
            rw [hl] at h
            dsimp only at h
            cases hu : readUses l.ds.length r1 with
            | none => rw [hu] at h; exact absurd h (by simp)
            | some y =>
              obtain ⟨us, r2⟩ := y
              rw [hu] at h
              dsimp only at h
              by_cases hc : (leafFits k B l us && leaf B l us) = true
              · rw [Bool.and_eq_true] at hc
                exact hleaf B l us hc.1 hc.2 ν
              · rw [if_neg hc] at h
                exact absurd h (by simp)
        · rw [if_neg h1] at h
          by_cases h2 : tag = 2
          · rw [if_pos h2] at h
            cases r with
            | nil => exact absurd h (by simp)
            | cons j t =>
              cases t with
              | nil => exact absurd h (by simp)
              | cons δ r' =>
                dsimp only at h
                cases hs : slabsT (closeT k single leaf fuel) (fun v => boxSub j.toNat v 0 B) δ.toNat 0 r' with
                | none => rw [hs] at h; exact absurd h (by simp)
                | some r'' =>
                  rw [hs] at h
                  dsimp only at h
                  by_cases hn : ν j.toNat < δ.toNat
                  · have g : Q (boxAt (boxSub j.toNat (ν j.toNat) 0 B) ν) :=
                      slabsT_sound ih δ.toNat 0 r' r'' hs (ν j.toNat) (Nat.zero_le _) (by omega) ν
                    rw [boxSub_at, Nat.zero_mul, Nat.add_zero, upd_self] at g
                    exact g
                  · have g := ih _ _ _ h (upd ν j.toNat (ν j.toNat - δ.toNat))
                    have e2 : δ.toNat + 1 * (ν j.toNat - δ.toNat) = ν j.toNat := by omega
                    rw [boxSub_at, upd_at, upd_upd, e2, upd_self] at g
                    exact g
          · rw [if_neg h2] at h
            by_cases h3 : tag = 3
            · rw [if_pos h3] at h
              cases r with
              | nil => exact absurd h (by simp)
              | cons j t =>
                cases t with
                | nil => exact absurd h (by simp)
                | cons p r' =>
                  dsimp only at h
                  by_cases hp : 0 < p.toNat
                  · rw [if_pos hp] at h
                    have hr : ν j.toNat % p.toNat < p.toNat := Nat.mod_lt _ hp
                    have g : Q (boxAt (boxSub j.toNat (ν j.toNat % p.toNat) p.toNat B)
                        (upd ν j.toNat (ν j.toNat / p.toNat))) :=
                      slabsT_sound ih p.toNat 0 r' rest h (ν j.toNat % p.toNat) (Nat.zero_le _) (by omega) _
                    rw [boxSub_at, upd_at, upd_upd, Nat.mod_add_div, upd_self] at g
                    exact g
                  · rw [if_neg hp] at h
                    exact absurd h (by simp)
            · rw [if_neg h3] at h
              exact absurd h (by simp)
