-- Prove2me | solution 1 for UninformedMG.lemma_B_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:22:07.044309+00:00
-- url     : https://prove2.me/submissions/ede7c963-0a3f-4c8e-a9b8-7dbc931d99a6

import Mathlib
import Definitions.hex_d8.hex_56.Def_UninformedMG_Phi

section
namespace UninformedMG

namespace Dev.B5

variable {H : ℕ} {G : Game H} {V : CandClass G}

/-- Normalized restriction of `w` to a pool. -/
noncomputable def pool (w : V.C → ℝ) (Gs : Finset V.C) : V.C → ℝ :=
  fun v => w v * (if v ∈ Gs then 1 else 0) / ∑ u ∈ Gs, w u

noncomputable def theta (f : (h : Fin (H + 1)) → G.St h → ℝ) (h : Fin (H + 1)) (v : V.C) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s : G.St h => max (f h s - V.val v h s) 0)

/-- Value of a pool in the comparison problem. -/
noncomputable def pval (w : V.C → ℝ) (c : ℝ) (a : V.C → ℝ) (Gs : Finset V.C) : ℝ :=
  ∑ v, pool w Gs v * a v + c / ∑ u ∈ Gs, w u

noncomputable def supp (w : V.C → ℝ) : Finset V.C := Finset.univ.filter (fun v => 0 < w v)

noncomputable def pools (w : V.C → ℝ) : Finset (Finset V.C) :=
  (supp w).powerset.filter (fun s => s.Nonempty)

lemma sum_supp (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) : ∑ u ∈ supp w, w u = 1 := by
  rw [← hw.2]
  refine Finset.sum_filter_of_ne (fun v _ hv => ?_)
  exact lt_of_le_of_ne (hw.1 v) (Ne.symm hv)

lemma supp_nonempty (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) : (supp w).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := sum_supp w hw
  rw [h] at this
  simp at this

lemma pool_supp (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) : pool w (supp w) = w := by
  funext v
  unfold pool
  rw [sum_supp w hw]
  by_cases h : v ∈ supp w
  · simp [h]
  · have : w v = 0 := by
      have h' : ¬ 0 < w v := by simpa [supp] using h
      exact le_antisymm (not_lt.1 h') (hw.1 v)
    simp [this]

lemma pools_nonempty (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) : (pools w).Nonempty :=
  ⟨supp w, by simp [pools, supp_nonempty w hw]⟩

lemma mem_pools (w : V.C → ℝ) (Gs : Finset V.C) :
    Gs ∈ pools w ↔ Gs.Nonempty ∧ ∀ v ∈ Gs, 0 < w v := by
  unfold pools supp
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun v hv => (Finset.mem_filter.1 (h1 hv)).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 v hv⟩, h1⟩

lemma mass_pos (w : V.C → ℝ) (Gs : Finset V.C) (h : Gs ∈ pools w) : 0 < ∑ u ∈ Gs, w u := by
  rw [mem_pools] at h
  exact Finset.sum_pos h.2 h.1

lemma pool_simplex (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) (Gs : Finset V.C) (h : Gs ∈ pools w) :
    pool w Gs ∈ stdSimplex ℝ V.C := by
  have hm := mass_pos w Gs h
  constructor
  · intro v
    unfold pool
    apply div_nonneg _ hm.le
    apply mul_nonneg (hw.1 v)
    split_ifs <;> norm_num
  · unfold pool
    rw [← Finset.sum_div]
    rw [div_eq_one_iff_eq hm.ne']
    simp [mul_ite]

/-- The best pool. -/
noncomputable def best (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) (c : ℝ) (a : V.C → ℝ) :
    Finset V.C :=
  Classical.choose (Finset.exists_min_image (pools w) (pval w c a) (pools_nonempty w hw))

lemma best_spec (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) (c : ℝ) (a : V.C → ℝ) :
    best w hw c a ∈ pools w ∧ ∀ Gs ∈ pools w, pval w c a (best w hw c a) ≤ pval w c a Gs :=
  Classical.choose_spec (Finset.exists_min_image (pools w) (pval w c a) (pools_nonempty w hw))

noncomputable def Fop (π : CPolicy V) (Rc : (h : Fin H) → G.St h.castSucc → (V.C → ℝ) → ℝ)
    (h : Fin H) (s : G.St h.castSucc) (p : V.C → ℝ) (f : G.St h.succ → ℝ) : ℝ :=
  Rc h s p + ∑ v, p v * V.val v h.castSucc s +
    ∑ a, Finset.univ.sup' Finset.univ_nonempty
      (fun s' : G.St h.succ => ∑ v, p v * π h s v a * (f s' - V.val v h.succ s'))

noncomputable def aval (h : Fin H) (s : G.St h.castSucc) (f : G.St h.succ → ℝ) (v : V.C) : ℝ :=
  V.val v h.castSucc s +
    Finset.univ.sup' Finset.univ_nonempty (fun s' : G.St h.succ => max (f s' - V.val v h.succ s') 0)

noncomputable def pick (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) (c : ℝ) (h : Fin H)
    (s : G.St h.castSucc) (f : G.St h.succ → ℝ) : V.C → ℝ :=
  if h.val = 0 then w else pool w (best w hw c (aval h s f))

noncomputable def Psi (π : CPolicy V) (Rc : (h : Fin H) → G.St h.castSucc → (V.C → ℝ) → ℝ)
    (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) (c : ℝ) : (h : Fin (H + 1)) → G.St h → ℝ :=
  Fin.reverseInduction (motive := fun h => G.St h → ℝ) (fun _ => 0)
    (fun i f s => Fop π Rc i s (pick w hw c i s f) f)

lemma Psi_last (π : CPolicy V) (Rc : (h : Fin H) → G.St h.castSucc → (V.C → ℝ) → ℝ)
    (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) (c : ℝ) (s : G.St (Fin.last H)) :
    Psi π Rc w hw c (Fin.last H) s = 0 := by
  unfold Psi
  rw [Fin.reverseInduction_last]

lemma Psi_castSucc (π : CPolicy V) (Rc : (h : Fin H) → G.St h.castSucc → (V.C → ℝ) → ℝ)
    (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) (c : ℝ) (i : Fin H) (s : G.St i.castSucc) :
    Psi π Rc w hw c i.castSucc s =
      Fop π Rc i s (pick w hw c i s (Psi π Rc w hw c i.succ)) (Psi π Rc w hw c i.succ) := by
  unfold Psi
  rw [Fin.reverseInduction_castSucc]

noncomputable def Bsum (G : Game H) (n : ℕ) : ℝ :=
  ∑ j : Fin H, if n ≤ j.val then (Fintype.card (G.St j.castSucc) : ℝ) else 0

lemma Bsum_succ (i : Fin H) :
    Bsum G i.val = Bsum G (i.val + 1) + Fintype.card (G.St i.castSucc) := by
  unfold Bsum
  have : ∀ j : Fin H, (if i.val ≤ j.val then (Fintype.card (G.St j.castSucc) : ℝ) else 0) =
      (if i.val + 1 ≤ j.val then (Fintype.card (G.St j.castSucc) : ℝ) else 0) +
        (if j = i then (Fintype.card (G.St j.castSucc) : ℝ) else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · have : j.val ≠ i.val := fun h => hj (Fin.ext h)
      by_cases h1 : i.val ≤ j.val
      · have h2 : i.val + 1 ≤ j.val := by omega
        simp [h1, h2, hj]
      · have h2 : ¬ i.val + 1 ≤ j.val := by omega
        simp [h1, h2, hj]
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib]
  simp

lemma Bsum_zero : Bsum G 0 = G.numStates := by
  unfold Bsum Game.numStates
  push_cast
  exact Finset.sum_congr rfl (fun j _ => by simp)

lemma Bsum_nonneg (n : ℕ) : 0 ≤ Bsum G n := by
  unfold Bsum
  exact Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)

lemma Bsum_anti {m n : ℕ} (h : m ≤ n) : Bsum G n ≤ Bsum G m := by
  unfold Bsum
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases h1 : n ≤ j.val
  · rw [if_pos h1, if_pos (le_trans h h1)]
  · rw [if_neg h1]
    split_ifs <;> positivity

lemma Bsum_one (hH : 0 < H) : Bsum G 1 + 1 ≤ G.numStates := by
  have h := Bsum_succ (G := G) ⟨0, hH⟩
  simp only [Nat.zero_add] at h
  rw [Bsum_zero] at h
  have : (1 : ℝ) ≤ Fintype.card (G.St (⟨0, hH⟩ : Fin H).castSucc) := by
    exact_mod_cast Fintype.card_pos
  linarith

variable (π : CPolicy V) (Rc : (h : Fin H) → G.St h.castSucc → (V.C → ℝ) → ℝ)
    (w : V.C → ℝ) (hw : w ∈ stdSimplex ℝ V.C) (c : ℝ)

/-- The maximum over successors is bounded by the pooled `theta`. -/
lemma Fop_le (hπ : ∀ h s v, π h s v ∈ stdSimplex ℝ (G.Act h)) (h : Fin H) (s : G.St h.castSucc)
    (p : V.C → ℝ) (hp : ∀ v, 0 ≤ p v) (f : G.St h.succ → ℝ) :
    Fop π Rc h s p f ≤ Rc h s p + ∑ v, p v * aval h s f v := by
  unfold Fop aval
  simp only [mul_add, Finset.sum_add_distrib]
  rw [add_assoc]
  gcongr
  set θ : V.C → ℝ := fun v => Finset.univ.sup' Finset.univ_nonempty
    (fun s' : G.St h.succ => max (f s' - V.val v h.succ s') 0) with hθ
  have : ∀ a, Finset.univ.sup' Finset.univ_nonempty
      (fun s' : G.St h.succ => ∑ v, p v * π h s v a * (f s' - V.val v h.succ s'))
      ≤ ∑ v, p v * π h s v a * θ v := by
    intro a
    refine Finset.sup'_le _ _ (fun s' _ => ?_)
    refine Finset.sum_le_sum (fun v _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp v) ((hπ h s v).1 a))
    exact le_trans (le_max_left _ 0)
      (Finset.le_sup' (fun s' : G.St h.succ => max (f s' - V.val v h.succ s') 0)
        (Finset.mem_univ s'))
  refine le_trans (Finset.sum_le_sum (fun a _ => this a)) (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum, (hπ h s v).2, mul_one]

lemma visit_zero (π : CPolicy V) (q : Mixing V) (T : Kernel G) (s₁ s : G.St 0) :
    visit V π q T s₁ 0 s = if s = s₁ then 1 else 0 := rfl

lemma visit_succ (π : CPolicy V) (q : Mixing V) (T : Kernel G) (s₁ : G.St 0) (i : Fin H)
    (s' : G.St i.succ) : visit V π q T s₁ i.succ s' =
      ∑ s, ∑ v, ∑ a, visit V π q T s₁ i.castSucc s * q i s v * π i s v a * T i s a s' := rfl

end Dev.B5

open Dev.B5 in
theorem chk_lemma_B_5 {H : ℕ} (hH : 2 ≤ H) (G : Game H) (V : CandClass G)
    (hV0 : ∀ v (s : G.St 0), V.val v 0 s = 0)
    (hVlast : ∀ v (s : G.St (Fin.last H)), V.val v (Fin.last H) s = 0)
    (hVnn : ∀ v h s, 0 ≤ V.val v h s) (hVle : ∀ v h s, V.val v h s ≤ 1)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / (2 * (G.numStates : ℝ)))
    (w : V.C → ℝ) (π : CPolicy V) (hz : IsJoint V w π)
    (Rc : (h : Fin H) → G.St h.castSucc → (V.C → ℝ) → ℝ)
    (hRnn : ∀ h s p, p ∈ stdSimplex ℝ V.C → (∀ v, w v = 0 → p v = 0) → 0 ≤ Rc h s p)
    (c : ℝ) (hc : 2 * lam ≤ c)
    (hRc : ∀ Gs : Finset V.C, Gs.Nonempty → (∀ v ∈ Gs, 0 < w v) → ∀ h s,
      Rc h s (fun v => w v * (if v ∈ Gs then 1 else 0) / ∑ u ∈ Gs, w u) ≤ c / ∑ u ∈ Gs, w u) :
    ∃ q : Mixing V, feasibleMix V lam w q ∧
      ∀ s₁ : G.St 0, PhiR V π Rc q s₁ ≤ c * G.numStates := by
  obtain ⟨hw, hπ⟩ := hz
  have hH0 : 0 < H := by omega
  have hc0 : 0 < c := by linarith
  have hB1 := Bsum_one (G := G) hH0
  have hS1 : (1 : ℝ) ≤ G.numStates := by
    have := Bsum_nonneg (G := G) 1
    linarith
  have hlamS : lam * G.numStates ≤ 1 / 2 := by
    have h2 : (0 : ℝ) < 2 * G.numStates := by linarith
    rw [le_div_iff₀ h2] at hlam
    linarith
  have hlam1 : lam ≤ 1 := by
    have : lam * 1 ≤ lam * G.numStates := mul_le_mul_of_nonneg_left hS1 hlam0.le
    linarith
  set Ψ := Psi π Rc w hw c with hΨ
  -- the comparison value dominates the Bellman value
  have hle : ∀ (i : Fin H), i.val ≠ 0 → ∀ s : G.St i.castSucc,
      Ψ i.castSucc s ≤ pval w c (aval i s (Ψ i.succ)) (best w hw c (aval i s (Ψ i.succ))) := by
    intro i hi s
    have hb := (best_spec w hw c (aval i s (Ψ i.succ))).1
    have hp := pool_simplex w hw _ hb
    have e : Ψ i.castSucc s = Fop π Rc i s (pool w (best w hw c (aval i s (Ψ i.succ))))
        (Ψ i.succ) := by
      rw [hΨ, Psi_castSucc]
      simp only [pick, if_neg hi]
    rw [e]
    refine le_trans (Fop_le π Rc hπ i s _ hp.1 _) ?_
    unfold pval
    have := hRc _ ((mem_pools w _).1 hb).1 ((mem_pools w _).1 hb).2 i s
    change Rc i s (pool w _) ≤ _ at this
    linarith
  have htheta_nn : ∀ (h : Fin (H + 1)) (v : V.C), 0 ≤ theta Ψ h v := by
    intro h v
    obtain ⟨s⟩ := (inferInstance : Nonempty (G.St h))
    refine le_trans (le_max_right (Ψ h s - V.val v h s) 0) ?_
    exact Finset.le_sup' (fun s : G.St h => max (Ψ h s - V.val v h s) 0) (Finset.mem_univ s)
  have haval : ∀ (i : Fin H) (s : G.St i.castSucc) (v : V.C),
      aval i s (Ψ i.succ) v = V.val v i.castSucc s + theta Ψ i.succ v := fun i s v => rfl
  have hclaim : ∀ h : Fin (H + 1), 1 ≤ h.val → ∑ v, w v * theta Ψ h v ≤ c * Bsum G h.val := by
    intro h
    induction h using Fin.reverseInduction with
    | last =>
      intro _
      have : ∀ v : V.C, theta Ψ (Fin.last H) v = 0 := by
        intro v
        refine le_antisymm (Finset.sup'_le _ _ (fun s _ => ?_)) (htheta_nn _ _)
        rw [hΨ, Psi_last, hVlast]
        simp
      simp only [this, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hc0.le (Bsum_nonneg _)
    | cast i ih =>
      intro hi
      have hi0 : i.val ≠ 0 := by
        simp only [Fin.val_castSucc] at hi
        omega
      have IH := ih (by simp)
      simp only [Fin.val_succ] at IH
      -- pointwise excess bound at each state
      have hs : ∀ s : G.St i.castSucc,
          ∑ v, w v * max (Ψ i.castSucc s - V.val v i.castSucc s - theta Ψ i.succ v) 0 ≤ c := by
        intro s
        set a := aval i s (Ψ i.succ) with ha
        set U := pval w c a (best w hw c a) with hU
        have hΨU : Ψ i.castSucc s ≤ U := hle i hi0 s
        have h1 : ∑ v, w v * max (Ψ i.castSucc s - V.val v i.castSucc s - theta Ψ i.succ v) 0
            ≤ ∑ v, w v * max (U - a v) 0 := by
          refine Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left ?_ (hw.1 v))
          refine max_le_max ?_ le_rfl
          rw [ha, haval]
          linarith
        refine le_trans h1 ?_
        set Gs := (supp w).filter (fun v => a v < U) with hGs
        have h2 : ∑ v, w v * max (U - a v) 0 = ∑ v ∈ Gs, w v * (U - a v) := by
          rw [← Finset.sum_subset (Finset.subset_univ Gs)]
          · refine Finset.sum_congr rfl (fun v hv => ?_)
            have := (Finset.mem_filter.1 hv).2
            rw [max_eq_left (by linarith)]
          · intro v _ hv
            by_cases hwv : 0 < w v
            · have : ¬ a v < U := by
                intro h
                exact hv (Finset.mem_filter.2 ⟨by simp [supp, hwv], h⟩)
              rw [max_eq_right (by linarith), mul_zero]
            · rw [le_antisymm (not_lt.1 hwv) (hw.1 v), zero_mul]
        rw [h2]
        rcases Gs.eq_empty_or_nonempty with he | hne
        · rw [he]
          simpa using hc0.le
        · have hmem : Gs ∈ pools w := by
            rw [mem_pools]
            refine ⟨hne, fun v hv => ?_⟩
            have := (Finset.mem_filter.1 hv).1
            simpa [supp] using this
          have hm := mass_pos w Gs hmem
          have hmin := (best_spec w hw c a).2 Gs hmem
          rw [← hU] at hmin
          have e : pval w c a Gs = ((∑ v ∈ Gs, w v * a v) + c) / ∑ u ∈ Gs, w u := by
            unfold pval pool
            rw [add_div]
            congr 1
            rw [Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ Gs)]
            · refine Finset.sum_congr rfl (fun v hv => ?_)
              rw [if_pos hv]
              ring
            · intro v _ hv
              rw [if_neg hv]
              simp
          rw [e, le_div_iff₀ hm] at hmin
          have : ∑ v ∈ Gs, w v * (U - a v) = U * (∑ u ∈ Gs, w u) - ∑ v ∈ Gs, w v * a v := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun v _ => by ring)
          rw [this]
          linarith
      have ht : ∀ v, theta Ψ i.castSucc v ≤ theta Ψ i.succ v +
          ∑ s : G.St i.castSucc,
            max (Ψ i.castSucc s - V.val v i.castSucc s - theta Ψ i.succ v) 0 := by
        intro v
        refine Finset.sup'_le _ _ (fun s _ => ?_)
        have h1 := Finset.single_le_sum (f := fun s : G.St i.castSucc =>
            max (Ψ i.castSucc s - V.val v i.castSucc s - theta Ψ i.succ v) 0)
          (fun _ _ => le_max_right _ _) (Finset.mem_univ s)
        have h0 := htheta_nn i.succ v
        refine max_le ?_ ?_
        · have h2 := le_max_left (Ψ i.castSucc s - V.val v i.castSucc s - theta Ψ i.succ v) 0
          linarith
        · have : (0:ℝ) ≤ ∑ s : G.St i.castSucc,
              max (Ψ i.castSucc s - V.val v i.castSucc s - theta Ψ i.succ v) 0 :=
            Finset.sum_nonneg (fun _ _ => le_max_right _ _)
          linarith
      calc ∑ v, w v * theta Ψ i.castSucc v
          ≤ ∑ v, w v * (theta Ψ i.succ v + ∑ s : G.St i.castSucc,
              max (Ψ i.castSucc s - V.val v i.castSucc s - theta Ψ i.succ v) 0) :=
            Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (ht v) (hw.1 v))
        _ = (∑ v, w v * theta Ψ i.succ v) + ∑ s : G.St i.castSucc, ∑ v,
              w v * max (Ψ i.castSucc s - V.val v i.castSucc s - theta Ψ i.succ v) 0 := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            rw [Finset.sum_comm (f := fun v (s : G.St i.castSucc) =>
              w v * max (Ψ i.castSucc s - V.val v i.castSucc s - theta Ψ i.succ v) 0)]
        _ ≤ c * Bsum G (i.val + 1) + ∑ _s : G.St i.castSucc, c :=
            add_le_add IH (Finset.sum_le_sum (fun s _ => hs s))
        _ = c * Bsum G i.castSucc.val := by
            rw [Fin.val_castSucc, Bsum_succ i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  -- the mixing table
  let q : Mixing V := fun h s => pick w hw c h s (Ψ h.succ)
  have hqfeas : ∀ h s, q h s ∈ stdSimplex ℝ V.C ∧ (∀ v, w v = 0 → q h s v = 0) ∧
      ∀ v, lam * q h s v ≤ w v := by
    intro h s
    by_cases h0 : h.val = 0
    · have e : q h s = w := by simp only [q, pick, if_pos h0]
      rw [e]
      refine ⟨hw, fun v hv => hv, fun v => ?_⟩
      have := mul_le_mul_of_nonneg_right hlam1 (hw.1 v)
      linarith
    · have e : q h s = pool w (best w hw c (aval h s (Ψ h.succ))) := by
        simp only [q, pick, if_neg h0]
      rw [e]
      set a := aval h s (Ψ h.succ) with ha
      have hb := (best_spec w hw c a).1
      set Gs := best w hw c a with hGs
      have hm := mass_pos w Gs hb
      refine ⟨pool_simplex w hw _ hb, fun v hv => by simp [pool, hv], fun v => ?_⟩
      have hann : ∀ v, 0 ≤ a v := by
        intro v
        rw [ha, haval]
        exact add_nonneg (hVnn _ _ _) (htheta_nn _ _)
      have hU1 : pval w c a Gs ≤ 1 + c * G.numStates := by
        have hmin := (best_spec w hw c a).2 (supp w) (by
          rw [mem_pools]
          exact ⟨supp_nonempty w hw, fun v hv => by simpa [supp] using hv⟩)
        rw [← hGs] at hmin
        refine le_trans hmin ?_
        unfold pval
        rw [pool_supp w hw, sum_supp w hw, div_one]
        have h1 : ∑ v, w v * a v ≤ ∑ v, (w v * 1 + w v * theta Ψ h.succ v) := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          rw [ha, haval, mul_add]
          have := mul_le_mul_of_nonneg_left (hVle v h.castSucc s) (hw.1 v)
          linarith
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul] at h1
        have h2 := hclaim h.succ (by simp)
        have h3 : Bsum G h.succ.val + 1 ≤ G.numStates := by
          have := Bsum_anti (G := G) (m := 1) (n := h.succ.val) (by simp)
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hc0.le
        linarith
      have hU2 : c / (∑ u ∈ Gs, w u) ≤ pval w c a Gs := by
        unfold pval
        have : 0 ≤ ∑ v, pool w Gs v * a v :=
          Finset.sum_nonneg (fun v _ => mul_nonneg ((pool_simplex w hw _ hb).1 v) (hann v))
        linarith
      have hcm : c ≤ (1 + c * G.numStates) * (∑ u ∈ Gs, w u) := by
        have := le_trans hU2 hU1
        rwa [div_le_iff₀ hm] at this
      have hlm : lam ≤ ∑ u ∈ Gs, w u := by
        have h1 : lam * (1 + c * G.numStates) ≤ c := by
          have h2 := mul_le_mul_of_nonneg_left hlamS hc0.le
          nlinarith
        have h3 : lam * (1 + c * G.numStates) ≤
            (1 + c * G.numStates) * (∑ u ∈ Gs, w u) := le_trans h1 hcm
        have h4 : (0:ℝ) < 1 + c * G.numStates := by positivity
        rw [mul_comm] at h3
        exact le_of_mul_le_mul_left h3 h4
      unfold pool
      split_ifs with hv
      · rw [mul_one, mul_div_assoc', div_le_iff₀ hm]
        exact (mul_le_mul_of_nonneg_right hlm (hw.1 v)).trans_eq (mul_comm _ _)
      · simpa using hw.1 v
  refine ⟨q, ⟨fun h s => (hqfeas h s).1, fun h h0 s => by simp only [q, pick, if_pos h0],
    fun h s v => (hqfeas h s).2.2 v⟩, fun s₁ => ?_⟩
  -- initial value
  have hinit : Ψ 0 s₁ ≤ c * G.numStates := by
    set i : Fin H := ⟨0, hH0⟩ with hi
    have h0 : (0 : Fin (H + 1)) = i.castSucc := rfl
    have key : ∀ s : G.St i.castSucc, (fun v => V.val v i.castSucc s) = fun _ => (0:ℝ) := by
      intro s
      funext v
      exact hV0 v s
    have : ∀ s : G.St i.castSucc, Ψ i.castSucc s ≤ c * G.numStates := by
      intro s
      have e : Ψ i.castSucc s = Fop π Rc i s w (Ψ i.succ) := by
        rw [hΨ, Psi_castSucc]
        have : i.val = 0 := rfl
        simp only [pick, if_pos this]
      rw [e]
      refine le_trans (Fop_le π Rc hπ i s w hw.1 _) ?_
      have h1 : Rc i s w ≤ c := by
        have := hRc (supp w) (supp_nonempty w hw) (fun v hv => by simpa [supp] using hv) i s
        change Rc i s (pool w (supp w)) ≤ _ at this
        rw [pool_supp w hw, sum_supp w hw, div_one] at this
        exact this
      have h2 : ∑ v, w v * aval i s (Ψ i.succ) v = ∑ v, w v * theta Ψ i.succ v := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [haval, congrFun (key s) v, zero_add]
      have h3 := hclaim i.succ (by simp)
      have h4 : i.succ.val = 1 := rfl
      rw [h4] at h3
      have h5 := mul_le_mul_of_nonneg_left hB1 hc0.le
      linarith
    exact this s₁
  -- any kernel
  have hne : Nonempty {T : Kernel G // IsKernel G T} := by
    refine ⟨⟨fun h _ _ _ => 1 / (Fintype.card (G.St h.succ) : ℝ), fun h s a => ⟨fun _ => by positivity, ?_⟩⟩⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self]
    exact_mod_cast Fintype.card_ne_zero
  refine ciSup_le (fun ⟨T, hT⟩ => ?_)
  simp only
  have hqπ : ∀ h s v a, 0 ≤ q h s v * π h s v a :=
    fun h s v a => mul_nonneg ((hqfeas h s).1.1 v) ((hπ h s v).1 a)
  have hvis : ∀ (h : Fin (H + 1)) (s : G.St h), 0 ≤ visit V π q T s₁ h s := by
    intro h
    induction h using Fin.induction with
    | zero =>
      intro s
      rw [visit_zero]
      split_ifs <;> norm_num
    | succ i ih =>
      intro s'
      rw [visit_succ]
      refine Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun v _ =>
        Finset.sum_nonneg (fun a _ => ?_)))
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ((hqfeas i s).1.1 v)) ((hπ i s v).1 a))
        ((hT i s a).1 s')
      exact ih s
  set d := visit V π q T s₁ with hd
  set r : (h : Fin H) → G.St h.castSucc → ℝ := fun h s =>
    (∑ v, ∑ a, q h s v * π h s v a * (V.val v h.castSucc s - ∑ s', T h s a s' * V.val v h.succ s'))
      + Rc h s (q h s) with hr
  have htot : drift V π q T s₁ + ∑ h : Fin H, ∑ s, d h.castSucc s * Rc h s (q h s)
      = ∑ h : Fin H, ∑ s, d h.castSucc s * r h s := by
    unfold drift
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hr]
    simp only [mul_add, Finset.mul_sum, ← hd]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun a _ => by ring))
  rw [htot]
  set E : Fin (H + 1) → ℝ := fun h => ∑ s, d h s * Ψ h s with hE
  have hstep : ∀ i : Fin H, (∑ s, d i.castSucc s * r i s) + E i.succ ≤ E i.castSucc := by
    intro i
    have e1 : E i.succ = ∑ s, d i.castSucc s *
        ∑ v, ∑ a, q i s v * π i s v a * ∑ s', T i s a s' * Ψ i.succ s' := by
      have e0 : ∀ s' : G.St i.succ, d i.succ s' =
          ∑ s, ∑ v, ∑ a, d i.castSucc s * q i s v * π i s v a * T i s a s' := by
        intro s'
        rw [hd, visit_succ]
      simp only [hE, e0, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun s' _ => by ring))
    rw [e1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hvis _ _)
    have e2 : Ψ i.castSucc s = Fop π Rc i s (q i s) (Ψ i.succ) := by
      rw [hΨ, Psi_castSucc]
    rw [e2]
    unfold Fop
    have e3 : r i s + (∑ v, ∑ a, q i s v * π i s v a * ∑ s', T i s a s' * Ψ i.succ s') =
        Rc i s (q i s) + ∑ v, q i s v * V.val v i.castSucc s +
          ∑ a, ∑ s', T i s a s' *
            ∑ v, q i s v * π i s v a * (Ψ i.succ s' - V.val v i.succ s') := by
      have h1 : ∑ v, q i s v * V.val v i.castSucc s =
          ∑ v, ∑ a, q i s v * π i s v a * V.val v i.castSucc s := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [← Finset.sum_mul, ← Finset.mul_sum, (hπ i s v).2, mul_one]
      have h2 : ∑ a, ∑ s', T i s a s' *
            ∑ v, q i s v * π i s v a * (Ψ i.succ s' - V.val v i.succ s')
          = ∑ v, ∑ a, q i s v * π i s v a *
              ((∑ s', T i s a s' * Ψ i.succ s') - ∑ s', T i s a s' * V.val v i.succ s') := by
        rw [Finset.sum_comm (f := fun v a => q i s v * π i s v a *
              ((∑ s', T i s a s' * Ψ i.succ s') - ∑ s', T i s a s' * V.val v i.succ s'))]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun s' _ => by ring))
      rw [h1, h2, hr]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e3]
    gcongr with a _
    calc ∑ s', T i s a s' * ∑ v, q i s v * π i s v a * (Ψ i.succ s' - V.val v i.succ s')
        ≤ ∑ s', T i s a s' * Finset.univ.sup' Finset.univ_nonempty
            (fun s' : G.St i.succ => ∑ v, q i s v * π i s v a * (Ψ i.succ s' - V.val v i.succ s')) :=
          Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun s' : G.St i.succ => ∑ v, q i s v * π i s v a *
              (Ψ i.succ s' - V.val v i.succ s')) (Finset.mem_univ s')) ((hT i s a).1 s'))
      _ = _ := by rw [← Finset.sum_mul, (hT i s a).2, one_mul]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
  rw [Finset.sum_add_distrib] at hsum
  have htel : (∑ i : Fin H, E i.castSucc) + E (Fin.last H) = E 0 + ∑ i : Fin H, E i.succ := by
    rw [← Fin.sum_univ_castSucc, ← Fin.sum_univ_succ]
  have hElast : E (Fin.last H) = 0 := by
    simp only [hE, hΨ, Psi_last, mul_zero, Finset.sum_const_zero]
  have hE0 : E 0 = Ψ 0 s₁ := by
    have : ∀ s, d 0 s = if s = s₁ then (1:ℝ) else 0 := by
      intro s
      rw [hd, visit_zero]
    simp only [hE, this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  linarith

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_lemma_B_5 := @UninformedMG.chk_lemma_B_5
