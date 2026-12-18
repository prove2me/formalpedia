-- Prove2me | solution 1 for ProperEqExtensive.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:30:47.842465+00:00
-- url     : https://prove2.me/submissions/b542c145-3c67-4a0a-bb05-ebfce0a6deb3

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly
import Theorems.hex_a3.hex_a2.Thm_ProperEqExtensive_lemma_3_4

open ProperEqExtensive

/- Following arXiv:2602.10096v1, pp. 10–11, Lemma 3.6. We bound the total positive contribution to player 2's incentive directly, without sorting the vertices. -/

section Deviations

variable {S : Fin 2 → Type} [∀ i, Fintype (S i)] (G : NFGame (Fin 2) S)
    (π : ∀ i, S i → ℝ) (f : S 0 → S 1 → ℝ)

private lemma pair_exp (i : Fin 2) (hu : ∀ s, G.u i s = f (s 0) (s 1)) :
    G.expUtil i π = ∑ x, ∑ y, π 0 x * π 1 y * f x y := by
  unfold NFGame.expUtil
  rw [← Fintype.sum_prod_type (fun p : S 0 × S 1 => π 0 p.1 * π 1 p.2 * f p.1 p.2)]
  let _ : DecidableEq (Fin 2) := fun _ _ => Classical.propDecidable _
  apply Fintype.sum_equiv (piFinTwoEquiv S)
  intro s
  rw [Fin.prod_univ_two, hu]
  rfl

private lemma dev_first (hu : ∀ s, G.u 0 s = f (s 0) (s 1)) (x : S 0) :
    G.devUtil 0 x π = ∑ y, π 1 y * f x y := by
  classical
  unfold NFGame.devUtil
  rw [pair_exp G _ f 0 hu, Finset.sum_comm]
  simp [Function.update, pureMixed, ite_mul]

private lemma dev_second (hu : ∀ s, G.u 1 s = f (s 0) (s 1)) (y : S 1) :
    G.devUtil 1 y π = ∑ x, π 0 x * f x y := by
  classical
  unfold NFGame.devUtil
  rw [pair_exp G _ f 1 hu]
  simp [Function.update, pureMixed, mul_ite, ite_mul]

end Deviations

private lemma apex_extreme {d : ℕ} (w : Fin d → ℤ) :
    ∃ a ∈ Set.extremePoints ℝ (partX w), a 0 = 1 ∧ wz w a = 0 := by
  let a : Fin (d + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  have ha : a 0 = 1 := rfl
  have hw : wz w a = 0 := by simp [wz, a]
  refine ⟨a, mem_extremePoints_iff_left.mpr ⟨?_, ?_⟩, ha, hw⟩
  · simp [partX, a, wz]
  · rintro x hx y hy ⟨u, v, hu, hv, huv, he⟩
    have he0 : u * x 0 + v * y 0 = 1 := (congrFun he 0).trans ha
    have hx0 : x 0 = 1 := by
      apply le_antisymm hx.2.1
      by_contra! h
      linarith only [huv, he0, mul_lt_mul_of_pos_left h hu,
        mul_le_mul_of_nonneg_left hy.2.1 hv.le]
    funext i
    refine Fin.cases hx0 (fun j => ?_) i
    have hj := hx.2.2.1 j
    rw [hx0, sub_self, abs_nonpos_iff] at hj
    simpa [a] using hj

private lemma vertex_cases {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) :
    (s 0 = 1 ∧ wz w s = 0) ∨
    (s 0 = 0 ∧ (wz w s = 1 ∨ ∀ i : Fin d, s i.succ = 1 ∨ s i.succ = -1)) := by
  obtain ⟨⟨h0, h1, hb, hc⟩, he⟩ := hs
  rcases h1.eq_or_lt with h | h
  · left
    refine ⟨h, Finset.sum_eq_zero fun i _ => ?_⟩
    have hi := hb i
    rw [h, sub_self, abs_nonpos_iff] at hi
    rw [hi, mul_zero]
  have ht : s 0 = 0 := by
    by_contra hne
    let a : Fin (d + 1) → ℝ := fun j => if j = 0 then 1 else 0
    let b : Fin (d + 1) → ℝ := fun j => if j = 0 then 0 else s j / (1 - s 0)
    have hp := sub_pos.mpr h
    have ha : a ∈ partX w := by simp [partX, a, wz]
    have hbase : b ∈ partX w := by
      simp only [partX, Set.mem_ofPred_eq, b, ite_true, sub_zero, Fin.succ_ne_zero, ite_false]
      refine ⟨le_rfl, zero_le_one, fun i => ?_, ?_⟩
      · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
        exact hb i
      · simpa [wz, mul_div_assoc, Finset.sum_div, Fin.succ_ne_zero] using
          (div_le_one hp).mpr hc
    have heq := he ha hbase ⟨s 0, 1 - s 0, lt_of_le_of_ne h0 (Ne.symm hne), hp,
      by ring, by
        ext j
        by_cases hj : j = 0
        · simp [a, b, hj]
        · simp [a, b, hj, mul_div_cancel₀ _ hp.ne']⟩
    exact h.ne (by simpa [a] using (congrFun heq 0).symm)
  right
  rw [ht, sub_zero] at hc
  refine ⟨ht, hc.eq_or_lt.imp_right fun hsl i => ?_⟩
  have hi := hb i
  rw [ht, sub_zero] at hi
  by_contra! hn
  have hl := (abs_le.mp hi).1.lt_of_ne (Ne.symm hn.2)
  have hu := (abs_le.mp hi).2.lt_of_ne hn.1
  let δ := min (min (1 - s i.succ) (s i.succ + 1)) ((1 - wz w s) / (|(w i : ℝ)| + 1))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith))
    (div_pos (by linarith) (by positivity))
  let shift (t : ℝ) (j : Fin (d + 1)) := s j + if j = i.succ then t else 0
  have mem (t : ℝ) (hdt : |t| ≤ δ) : shift t ∈ partX w := by
    obtain ⟨⟨hup, hlo⟩, hw⟩ := (and_congr_left' (le_min_iff)).mp (le_min_iff.mp hdt)
    have hz : shift t 0 = 0 := by simp [shift, ht, (Fin.succ_ne_zero i).symm]
    refine ⟨hz.ge, hz.le.trans zero_le_one, fun j => ?_, ?_⟩
    · rw [hz, sub_zero]
      by_cases hij : j = i
      · simp only [shift, hij, ite_true, abs_le]
        constructor <;> linarith [le_abs_self t, neg_le_abs t]
      · simpa [shift, hij, ht] using hb j
    · have heq : wz w (shift t) = wz w s + (w i : ℝ) * t := by
        simp [wz, shift, mul_add, Finset.sum_add_distrib, mul_ite]
      rw [heq, hz, sub_zero]
      have := (le_div_iff₀ (by positivity : 0 < |(w i : ℝ)| + 1)).mp hw
      have hab := le_abs_self ((w i : ℝ) * t)
      rw [abs_mul] at hab
      nlinarith [abs_nonneg t]
  have eq := he (mem δ (abs_of_pos hδ).le) (mem (-δ) (by rw [abs_neg, abs_of_pos hδ]))
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift]
      split <;> ring⟩
  have hbad : s i.succ + δ = s i.succ := by simpa [shift] using congrFun eq i.succ
  linarith

private lemma below_apex {d : ℕ} (w : Fin d → ℤ) (hsol : ¬ HasPartition w)
    (s : Fin (d + 1) → ℝ) (hs : s ∈ Set.extremePoints ℝ (partX w))
    (h : 0 < 1 - wz w s - 2 * s 0) : partUtilde w s < -(1 / 2) := by
  rcases vertex_cases w s hs with ⟨ht, hw⟩ | ⟨ht, hw | hz⟩
  · linarith
  · linarith
  have signs (i : Fin d) : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ (k : ℝ) = s i.succ := by
    rcases hz i with hi | hi
    · exact ⟨1, Or.inl rfl, by simp [hi]⟩
    · exact ⟨-1, Or.inr rfl, by simp [hi]⟩
  choose z hsign hcast using signs
  let n := ∑ i, w i * z i
  have hn : n ≠ 0 := fun hn => hsol ⟨z, hsign, hn⟩
  have he : (n : ℝ) = wz w s := by simp [n, wz, hcast]
  have hlt : n < 1 := by
    have : (n : ℝ) < 1 := by linarith
    exact_mod_cast this
  have hn' : n ≤ -1 := by omega
  have hn'' : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
  unfold partUtilde
  linarith

private lemma incentive_neg {A : Type} [Fintype A] (p r : A → ℝ) (a : A)
    (hp : ∀ x, 0 < p x) (ha : r a = -1) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ε ≤ 1 / (1 + ∑ x, |r x|))
    (hbad : ∀ x, 0 < r x → p x ≤ ε * p a) :
    ∑ x, p x * r x < 0 := by
  classical
  have hden : 0 < 1 + ∑ x, |r x| := by positivity
  have hlt : ε * (∑ x, |r x|) < 1 := by
    linarith only [(le_div_iff₀ hden).mp hsmall, hε]
  have hpa := hp a
  calc
    ∑ x, p x * r x ≤ ∑ x, (ε * p a * |r x| - if x = a then p a else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x = a
      · subst x
        simp only [ha, if_true, abs_neg, abs_one, mul_one, mul_neg, mul_one]
        linarith only [mul_pos hε hpa]
      rw [if_neg hx, sub_zero]
      by_cases hr : 0 < r x
      · rw [abs_of_pos hr]
        exact mul_le_mul_of_nonneg_right (hbad x hr) hr.le
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hp x).le (le_of_not_gt hr))
        (by positivity)
    _ = ε * p a * (∑ x, |r x|) - p a := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    _ < 0 := by linarith only [mul_lt_mul_of_pos_right hlt hpa]

private lemma prefer_zero {d : ℕ} (w : Fin d → ℤ) (V : Finset (Fin (d + 1) → ℝ))
    (p : ↥V → ℝ) (h : ∑ s : ↥V, p s * (1 - wz w s - 2 * s.val 0) < 0) :
    ∑ s : ↥V, p s * partU w s 1 < ∑ s : ↥V, p s * partU w s 0 := by
  have hw : 0 ≤ wnorm1 w := by unfold wnorm1; positivity
  have hc : 0 < 1 / (3 * (1 + wnorm1 w)) := by positivity
  rw [← sub_neg, ← Finset.sum_sub_distrib]
  apply lt_of_eq_of_lt _ (mul_neg_of_pos_of_neg hc h)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold partU partDelta
  ring

theorem solution {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (hsol : ¬ HasPartition w) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ π : ∀ i, ↥((partGame w V0).V i) → ℝ, (partGame w V0).toNF.IsEpsProperEq ε π →
        partY ((partGame w V0).expect π) ≤ ε := by
  classical
  let r : ↥V0 → ℝ := fun s => 1 - wz w s - 2 * s.val 0
  refine ⟨1 / (1 + ∑ s, |r s|), by positivity, ?_⟩
  intro ε hε hsmall π hπ
  let G := partGame w V0
  have hB : G.V 1 = {fun _ => 0, fun _ => 1} := rfl
  let b₀ : ↥(G.V 1) := ⟨fun _ => 0, by simp [hB]⟩
  let b₁ : ↥(G.V 1) := ⟨fun _ => 1, by simp [hB]⟩
  have hne : b₀ ≠ b₁ := by
    intro he
    have := congrFun (congrArg Subtype.val he) ⟨0, by simp [partDims]⟩
    exact zero_ne_one this
  have huniv : (Finset.univ : Finset ↥(G.V 1)) = {b₀, b₁} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hb := b.property
    simp only [hB, Finset.mem_insert, Finset.mem_singleton] at hb
    exact hb.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  have pair_sum (g : ↥(G.V 1) → ℝ) : ∑ b, g b = g b₀ + g b₁ := by
    rw [huniv, Finset.sum_pair hne]
  have hprob := (hπ 1).1.2
  rw [pair_sum] at hprob
  have hpos := (hπ 1).1.1 b₀
  have hy : π 1 b₁ < 1 := by linarith only [hprob, hpos]
  let f : ↥(G.V 0) → ↥(G.V 1) → ℝ := fun s b => partU w s.val (b.val ⟨0, by simp [partDims]⟩)
  have hdev (s : ↥V0) : G.toNF.devUtil 0 s π = partU w s (π 1 b₁) := by
    rw [dev_first G.toNF π f (fun _ => rfl) s, pair_sum]
    change π 1 b₀ * partU w s 0 + π 1 b₁ * partU w s 1 = _
    rw [show π 1 b₀ = 1 - π 1 b₁ by linarith only [hprob]]
    unfold partU partDelta
    ring
  obtain ⟨v, hv, ht, hw⟩ := apex_extreme w
  let a : ↥V0 := ⟨v, by rw [← Finset.mem_coe, hV]; exact hv⟩
  have ha : r a = -1 := by simp [r, a, ht, hw]; norm_num
  have hbad (s : ↥V0) (hs : 0 < r s) : π 0 s ≤ ε * π 0 a := by
    have hv' : s.val ∈ Set.extremePoints ℝ (partX w) := by rw [← hV]; exact s.property
    have hlt : partUtilde w s < partUtilde w v := by
      simpa only [partUtilde, ht, hw, mul_one, add_zero] using below_apex w hsol s hv' hs
    apply (hπ 0).2 s a
    rw [hdev, hdev]
    exact lemma_3_4 w v s hv hv' hlt _ ((hπ 1).1.1 b₁).le hy.le (fun h => (hy.ne h).elim)
  have hr := incentive_neg (A := ↥V0) (π 0) r a (hπ 0).1.1 ha ε hε hsmall hbad
  have hlt : G.toNF.devUtil 1 b₁ π < G.toNF.devUtil 1 b₀ π := by
    rw [dev_second G.toNF π f (fun _ => rfl), dev_second G.toNF π f (fun _ => rfl)]
    exact prefer_zero w V0 (π 0) hr
  have hy_eq : partY (G.expect π) = π 1 b₁ := by
    unfold partY VGame.expect
    rw [Finset.sum_apply, pair_sum]
    change π 1 b₀ * 0 + π 1 b₁ * 1 = _
    ring
  rw [hy_eq]
  exact ((hπ 1).2 b₁ b₀ hlt).trans (mul_le_of_le_one_right hε.le
    (by linarith only [hprob, (hπ 1).1.1 b₁]))
