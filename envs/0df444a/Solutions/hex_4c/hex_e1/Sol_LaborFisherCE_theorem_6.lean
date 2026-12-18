-- Prove2me | solution 1 for LaborFisherCE.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:52:19.727558+00:00
-- url     : https://prove2.me/submissions/3de43664-3b1b-43df-b308-e6e7422b775b

import Definitions.hex_ef.hex_0c.Def_LaborFisherCE_Preferences

open LaborFisherCE Finset

private lemma user_bound {k : ℕ} {p z x : Fin k → ℝ} {B : ℝ} {u : (Fin k → ℝ) → ℝ}
    (hp : ∀ l, 0 ≤ p l) (hx : x ∈ demandSet u p B) (hz : z ∈ orthant k)
    (hu : LocallyNonSatiated u) (h : u x ≤ u z) : B ≤ cost p z := by
  by_contra! hc
  obtain ⟨l, hl⟩ := hu z hz
  let a := (B - cost p z) / ((∑ t, p t) + 1)
  have hs : 0 ≤ ∑ t, p t := sum_nonneg fun i _ => hp i
  have ha : 0 < a := div_pos (sub_pos.mpr hc) (by linarith)
  let w := fun t => z t + a
  have hw : z ≤ w := fun t => le_add_of_nonneg_right ha.le
  have hc' : cost p w ≤ B := by
    have he : a * ((∑ t, p t) + 1) = B - cost p z := div_mul_cancel₀ _ (by linarith)
    have he' : cost p w = cost p z + (∑ t, p t) * a := by
      simp [cost, w, mul_add, sum_add_distrib, sum_mul]
    nlinarith
  exact (hl w hw (lt_add_of_pos_right _ ha)).not_ge
    ((hx.2 w ⟨fun t => (hz t).trans (hw t), hc'⟩).trans h)

private lemma worker_bound {k : ℕ} {p z y : Fin k → ℝ} {E : ℝ} {d : (Fin k → ℝ) → ℝ}
    (hE : 0 < E) (hy : y ∈ supplySet d p E) (hz : z ∈ orthant k)
    (hd : StronglyIncreasing d) (h : d z ≤ d y) : cost p z ≤ E := by
  by_contra! hc
  let a := E / cost p z
  have ha : 0 < a := div_pos hE (hE.trans hc)
  have hb : a < 1 := (div_lt_one (hE.trans hc)).2 hc
  have hpos : ∃ l, 0 < z l := by
    by_contra! hn
    have he : z = 0 := funext fun l => le_antisymm (hn l) (hz l)
    simp [he, cost] at hc
    linarith
  obtain ⟨l,hl⟩ := hpos
  let w := fun t => z t * a
  have hw : w ∈ orthant k := fun t => mul_nonneg (hz t) ha.le
  have he : cost p w = E := by
    simp only [cost, w, ← mul_assoc, ← sum_mul]
    exact mul_div_cancel₀ _ (ne_of_gt (hE.trans hc))
  exact (hd w hw z (fun t => mul_le_of_le_one_right (hz t) hb.le)
    ⟨l,mul_lt_of_lt_one_right hl hb⟩).not_ge (h.trans (hy.2 w ⟨hw, he.ge⟩))

theorem solution {n m k : ℕ} (M : Market n m k) (hM : M.Standing) (hA2 : M.Assumption2)
    (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ) (hCE : M.IsCE p x y) :
    M.IsParetoOptimal x y ∧ (x, y) ≠ (0, 0) := by
  obtain ⟨hp,hx,hy,hclear⟩ := hCE
  obtain ⟨_,hm,_,_,hE,htot⟩ := hM
  refine ⟨⟨⟨fun i => (hx i).1.1, fun j => (hy j).1.1, fun l => (hclear l).le⟩, ?_⟩, ?_⟩
  · rintro ⟨v,w,hf,hu,hd,hs⟩
    have hB' := fun i => user_bound hp (hx i) (hf.1 i) ((hA2.1 i).2.1) (hu i)
    have hE' := fun j => worker_bound (hE j) (hy j) (hf.2.1 j) ((hA2.2 j).2.1) (hd j)
    have htot' : ∑ i, cost p (v i) ≤ ∑ j, cost p (w j) := by
      unfold cost
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin m)))]
      simp_rw [← mul_sum]
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hf.2.2 l) (hp l)
    rcases hs with ⟨i,hi⟩ | ⟨j,hj⟩
    · have hi' : M.B i < cost p (v i) := by
        by_contra! hn
        exact hi.not_ge ((hx i).2 _ ⟨hf.1 i, hn⟩)
      have hh := sum_lt_sum (fun t _ => hB' t) ⟨i,mem_univ _,hi'⟩
      linarith [sum_le_sum (fun t (_ : t ∈ univ) => hE' t)]
    · have hj' : cost p (w j) < M.E j := by
        by_contra! hn
        exact hj.not_ge ((hy j).2 _ ⟨hf.2.1 j, hn⟩)
      have hh := sum_lt_sum (fun t _ => hE' t) ⟨j,mem_univ _,hj'⟩
      linarith [sum_le_sum (fun t (_ : t ∈ univ) => hB' t)]
  · intro he
    have he' : y = 0 := congrArg Prod.snd he
    let j : Fin m := ⟨0, hm⟩
    have hj := (hy j).1.2
    simp [he', cost] at hj
    exact (hE j).not_ge hj
