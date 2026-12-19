-- Prove2me | solution 1 for RunwayCPS.Makespan.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T14:01:17.998102+00:00
-- url     : https://prove2.me/submissions/d3d94cce-2b7e-4896-b329-f408c03bc17a

import Mathlib
import Definitions.hex_1b.hex_8f.Def_RunwayCPS_Makespan_Network

open RunwayCPS.Makespan

namespace P4RWM

variable {n : ℕ}

theorem last_eq [NeZero n] (w : List (Fin n)) (h : 0 < w.length) :
    w[w.length - 1]? = some (final w) := by
  unfold final
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

/-- the final aircraft of stage `p` sits `t` places before the end of stage `p + t`. -/
theorem shift [NeZero n] (k : ℕ) (v : ℕ → List (Fin n))
    (hv : IsPathIn n (IsStageNode k) k v) (p : ℕ) (hp : 1 ≤ p) :
    ∀ t, p + t ≤ n → t < min (2 * k + 1) (p + t) →
      (v (p + t))[(v (p + t)).length - 1 - t]? = some (final (v p)) := by
  intro t
  induction t with
  | zero =>
    intro h1 h2
    have hlen := (hv.1 p hp (by omega)).1
    simpa using last_eq (v p) (by rw [hlen]; omega)
  | succ t ih =>
    intro h1 h2
    have hlen := (hv.1 (p + t) (by omega) (by omega)).1
    have hlen' := (hv.1 (p + t + 1) (by omega) (by omega)).1
    have harc := hv.2 (p + t) (by omega) (by omega)
    unfold IsArc at harc
    have ih' := ih (by omega) (by omega)
    have e1 : p + (t + 1) = p + t + 1 := by omega
    rw [e1]
    have hidx : (v (p + t + 1)).length - 1 - (t + 1) < min (2 * k) (p + t) := by
      rw [hlen']; omega
    have := congrArg (fun l => l[(v (p + t + 1)).length - 1 - (t + 1)]?) harc
    simp only [List.getElem?_take, hidx, if_true, List.getElem?_drop] at this
    rw [this]
    rw [← ih']
    congr 1
    rw [hlen, hlen']
    omega

theorem path_to_cps [NeZero n] (k : ℕ) (v : ℕ → List (Fin n))
    (hv : IsPathIn n (IsStageNode k) k v) : IsCPS k (pathSeq v) := by
  have hbound : ∀ q : Fin n, |((pathSeq v q : ℕ) : ℤ) - ((q : ℕ) : ℤ)| ≤ (k : ℤ) := by
    intro q
    have hs := hv.1 ((q : ℕ) + 1) (by omega) (by omega)
    obtain ⟨hlen, _, hent⟩ := hs
    have hpos : 0 < (v ((q : ℕ) + 1)).length := by rw [hlen]; omega
    have := hent ⟨(v ((q : ℕ) + 1)).length - 1, by omega⟩
    have hl := last_eq (v ((q : ℕ) + 1)) hpos
    rw [List.getElem?_eq_getElem (by omega)] at hl
    simp only [Option.some.injEq] at hl
    simp only [Fin.getElem_fin, hl] at this
    unfold entryPos at this
    unfold pathSeq
    have e : ((q : ℕ) + 1 : ℤ) - ((v ((q : ℕ) + 1)).length : ℤ) +
        (((v ((q : ℕ) + 1)).length - 1 : ℕ) : ℤ) = ((q : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ (v ((q : ℕ) + 1)).length)]
      ring
    push_cast at this e ⊢
    rw [e] at this
    exact this
  have aux : ∀ q1 q2 : Fin n, (q1 : ℕ) < q2 → pathSeq v q1 = pathSeq v q2 → False := by
    intro q1 q2 hlt heq
    have b1 := abs_le.1 (hbound q1)
    have b2 := abs_le.1 (hbound q2)
    rw [heq] at b1
    have hd : (q2 : ℕ) - q1 ≤ 2 * k := by omega
    have hsh := shift k v hv ((q1 : ℕ) + 1) (by omega) ((q2 : ℕ) - q1)
      (by omega) (by omega)
    have e : (q1 : ℕ) + 1 + ((q2 : ℕ) - q1) = (q2 : ℕ) + 1 := by omega
    rw [e] at hsh
    have hs := hv.1 ((q2 : ℕ) + 1) (by omega) (by omega)
    have hpos : 0 < (v ((q2 : ℕ) + 1)).length := by rw [hs.1]; omega
    have hl := last_eq (v ((q2 : ℕ) + 1)) hpos
    have h1 : final (v ((q1 : ℕ) + 1)) = final (v ((q2 : ℕ) + 1)) := heq
    rw [h1, ← hl] at hsh
    have hidx := (List.getElem?_inj (by omega) hs.2.1).1 hsh
    have hL := hs.1
    rw [hL] at hidx
    omega
  refine ⟨?_, hbound⟩
  rw [← Finite.injective_iff_bijective]
  intro q1 q2 heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact aux q1 q2 hlt heq
  · exact aux q2 q1 hlt heq.symm

/-- total extension of a sequence -/
def ext [NeZero n] (σ : Fin n → Fin n) (q : ℕ) : Fin n :=
  if h : q < n then σ ⟨q, h⟩ else default

def win [NeZero n] (k : ℕ) (σ : Fin n → Fin n) (p : ℕ) : List (Fin n) :=
  (List.range (min (2 * k + 1) p)).map (fun m => ext σ (p - min (2 * k + 1) p + m))

theorem win_get [NeZero n] (k : ℕ) (σ : Fin n → Fin n) (p m : ℕ) (hm : m < min (2 * k + 1) p) :
    (win k σ p)[m]? = some (ext σ (p - min (2 * k + 1) p + m)) := by
  unfold win
  rw [List.getElem?_map, List.getElem?_range hm]
  rfl

theorem cps_to_path [NeZero n] (k : ℕ) (σ : Fin n → Fin n) (hσ : IsCPS k σ) :
    IsPathIn n (IsStageNode k) k (win k σ) ∧ pathSeq (win k σ) = σ := by
  have hlen : ∀ p, (win k σ p).length = min (2 * k + 1) p := by intro p; simp [win]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp1 hpn
    refine ⟨hlen p, ?_, ?_⟩
    · unfold win
      apply List.Nodup.map_on _ (List.nodup_range)
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      unfold ext at hxy
      rw [dif_pos (by omega), dif_pos (by omega)] at hxy
      have := hσ.1.1 hxy
      simp only [Fin.mk.injEq] at this
      omega
    · intro m
      have hm : (m : ℕ) < min (2 * k + 1) p := lt_of_lt_of_eq m.2 (hlen p)
      have hg := win_get k σ p m hm
      rw [List.getElem?_eq_getElem m.2] at hg
      simp only [Option.some.injEq] at hg
      rw [Fin.getElem_fin, hg]
      unfold entryPos ext
      rw [dif_pos (by omega)]
      have := hσ.2 ⟨p - min (2 * k + 1) p + m, by omega⟩
      simp only at this
      have hl' : (((win k σ p).length : ℕ) : ℤ) = ((min (2 * k + 1) p : ℕ) : ℤ) := by rw [hlen]
      rw [hl']
      have e : ((p : ℤ) - ((min (2 * k + 1) p : ℕ) : ℤ) + ((m : ℕ) : ℤ)) =
          (((p - min (2 * k + 1) p + m : ℕ)) : ℤ) := by
        push_cast [Nat.cast_sub (min_le_right _ _ : min (2 * k + 1) p ≤ p)]
        ring
      rw [e]
      exact this
  · intro p hp1 hpn
    unfold IsArc
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_drop]
    split_ifs with hi
    · rw [win_get k σ (p + 1) i (by omega), win_get k σ p _ (by rw [hlen]; omega)]
      congr 2
      rw [hlen]
      omega
    · rw [List.getElem?_eq_none]
      rw [hlen]; omega
  · funext q
    unfold pathSeq
    have hpos : 0 < (win k σ ((q : ℕ) + 1)).length := by rw [hlen]; omega
    have hl := last_eq (win k σ ((q : ℕ) + 1)) hpos
    rw [hlen, win_get k σ _ _ (by omega)] at hl
    simp only [Option.some.injEq] at hl
    rw [← hl]
    unfold ext
    rw [dif_pos (by omega)]
    congr 1
    ext
    simp only
    omega

end P4RWM

theorem solution {n : ℕ} [NeZero n] (k : ℕ) (σ : Fin n → Fin n) :
    IsCPS k σ ↔ ∃ v : ℕ → List (Fin n), IsPathIn n (IsStageNode k) k v ∧ pathSeq v = σ := by
  constructor
  · intro h
    exact ⟨_, P4RWM.cps_to_path k σ h⟩
  · rintro ⟨v, hv, rfl⟩
    exact P4RWM.path_to_cps k v hv
