-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.Supplement.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:54:57.584747+00:00
-- url     : https://prove2.me/submissions/6a5ddc67-8b82-497d-aff6-f39d8177a34f

import Definitions.hex_b2.hex_21.Def_TarskiQuasiFPT_UpperBound_Supplement_LowerBound

open TarskiQuasiFPT.UpperBound TarskiQuasiFPT.UpperBound.Supplement

private theorem signMono {n k : ℕ} (H : Point n k → Point n k) (c : Bool) :
    Monotone (signFn H c) := by
  classical
  intro X Y h
  by_cases hy : Y ∈ (downC : Set (Pair n k))
  · obtain ⟨Z, hZ, hyz⟩ := hy
    have hx : X ∈ (downC : Set (Pair n k)) := ⟨Z, hZ, h.trans hyz⟩
    by_cases hs : H X.1 = X.1 ∧ X.2 = complement X.1
    · have hxz := h.trans hyz
      have hz : Z.2 = complement Z.1 := hZ
      have hzx : Z.1 ≤ X.1 := by
        have hcomp : X.2 ≤ Z.2 := hxz.2
        rw [hs.2, hz] at hcomp
        exact fun i => Fin.rev_le_rev.mp (hcomp i)
      have he : Z.1 = X.1 := le_antisymm hzx hxz.1
      have heq : Z = X := Prod.ext he (by rw [hz, he, hs.2])
      have hxy : X = Y := le_antisymm h (heq ▸ hyz)
      rw [hxy]
    · simp [signFn, hs, hx]
  · have hn : ¬ (H Y.1 = Y.1 ∧ Y.2 = complement Y.1) :=
      fun hY => hy ⟨Y, hY.2, le_rfl⟩
    have hone : signFn H c Y = 1 := by simp [signFn, hn, hy]
    rw [hone]
    exact signFn_le_one _ _ _

private theorem pairMono {n k : ℕ} {H : Point n k → Point n k} (hH : Monotone H) :
    Monotone (G H) := by
  have anti : Antitone (complement : Point n k → Point n k) :=
    fun _ _ h i => Fin.rev_le_rev.mpr (h i)
  exact fun _ _ h => ⟨hH h.1, anti (hH (anti h.2))⟩

private theorem localMono {n k m : ℕ} (t : Fin m) :
    Monotone (toLocal (n := n) (k := k) t) := by
  have hm : Monotone (localCoord (n := n) t) := by
    intro a b hab
    change min (a.val - t.val * n) (n - 1) ≤ min (b.val - t.val * n) (n - 1)
    exact min_le_min (Nat.sub_le_sub_right hab _) le_rfl
  exact fun _ _ h => ⟨fun i => hm (h.1 i), fun i => hm (h.2 i)⟩

private theorem globalMono {n k m : ℕ} (t : Fin m) :
    Monotone (toGlobal (n := n) (k := k) t) := by
  have hm : Monotone (globalCoord (n := n) t) := by
    intro a b hab
    change t.val * n + a.val ≤ t.val * n + b.val
    exact Nat.add_le_add_left hab _
  exact fun _ _ h => ⟨fun i => hm (h.1 i), fun i => hm (h.2 i)⟩

private theorem globalAcross {n k m : ℕ} {a b : Fin m} (hab : a < b) (X Y : Pair n k) :
    toGlobal a X ≤ toGlobal b Y := by
  have hc (u v : Fin n) : globalCoord a u ≤ globalCoord b v := by
    change a.val * n + u.val ≤ b.val * n + v.val
    have hu := u.isLt
    have hh := Nat.mul_le_mul_right n (show a.val + 1 ≤ b.val from hab)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  exact ⟨fun _ => hc _ _, fun _ => hc _ _⟩

private theorem amplifiedMono {n k m : ℕ} (Hs : Fin m → Point n k → Point n k)
    (h : ∀ t, Monotone (Hs t)) (tstar : Fin m) : Monotone (ampFun Hs tstar) := by
  have signLe (a b : Fin m) (ha : a ≤ b) (d : ℕ)
      (X Y : Pair (m * n) k) (hxy : X ≤ Y) :
      a.val + signFn (Hs a) (cSign tstar (a.val + d)) (toLocal a X) ≤
      b.val + signFn (Hs b) (cSign tstar (b.val + d)) (toLocal b Y) := by
    rcases lt_or_eq_of_le ha with hh | rfl
    · have hs := signFn_le_one (Hs a) (cSign tstar (a.val + d)) (toLocal a X)
      have hl : a.val < b.val := hh
      omega
    · exact Nat.add_le_add_left (signMono _ _ (localMono _ hxy)) _
  have outputLe (a b : Fin m) (ha : a ≤ b)
      (X Y : Pair (m * n) k) (hxy : X ≤ Y) :
      toGlobal a (G (Hs a) (toLocal a X)) ≤ toGlobal b (G (Hs b) (toLocal b Y)) := by
    rcases lt_or_eq_of_le ha with hh | rfl
    · exact globalAcross hh _ _
    · exact globalMono _ (pairMono (h _) (localMono _ hxy))
  rintro ⟨a, b, X, Y⟩ ⟨a', b', X', Y'⟩ ⟨ha, hb, hx, hy⟩
  exact ⟨Nat.sub_le_sub_right (signLe b b' hb 1 Y Y' hy) 1,
    min_le_min le_rfl (signLe a a' ha 2 X X' hx),
    outputLe a a' ha X X' hx, outputLe b b' hb Y Y' hy⟩

private theorem iidSupport {β : Type} (D : PMF β) :
    ∀ (m : ℕ) (Hs : Fin m → β), Hs ∈ (iid D m).support → ∀ t, Hs t ∈ D.support := by
  intro m
  induction m with
  | zero => exact fun _ _ t => Fin.elim0 t
  | succ m ih =>
    intro Hs hs
    rw [iid, PMF.mem_support_bind_iff] at hs
    obtain ⟨b, hb, hv⟩ := hs
    rw [PMF.mem_support_map_iff] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    intro t
    refine Fin.cases ?_ (fun i => ?_) t
    · simpa using hb
    · simpa using ih v hv i

theorem solution {n k m : ℕ} [NeZero m] (D : PMF (Point n k → Point n k))
    (hD : ∀ H ∈ D.support, Monotone H ∧ HasUniqueFixedPoint H) :
    ∀ F ∈ (ampDist m D).support, Monotone F := by
  intro F hf
  rw [ampDist, PMF.mem_support_bind_iff] at hf
  obtain ⟨Hs, hs, ht⟩ := hf
  rw [PMF.mem_support_map_iff] at ht
  obtain ⟨tstar, _, rfl⟩ := ht
  exact amplifiedMono Hs (fun t => (hD _ (iidSupport D m Hs hs t)).1) tstar
