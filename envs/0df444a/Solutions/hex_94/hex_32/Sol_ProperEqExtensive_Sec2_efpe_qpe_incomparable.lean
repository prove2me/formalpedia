-- Prove2me | solution 1 for ProperEqExtensive.Sec2.efpe_qpe_incomparable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:01:18.040555+00:00
-- url     : https://prove2.me/submissions/323ae9ca-74c7-4983-9c44-b31ae2ddb7f7

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

noncomputable section

namespace ProperEqExtensive.EQIa

open ProperEqExtensive

abbrev p1 : TFDP where
  m := 5
  k := 2
  root := 0
  parent := ![0, 1]
  dec := ![none, some 0, some 0, some 1, some 1]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1, 2, 2]
  depth_lt := by decide

abbrev p2 : TFDP where
  m := 3
  k := 1
  root := 0
  parent := ![0]
  dec := ![none, some 0, some 0]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1]
  depth_lt := by decide

abbrev T : Fin 2 → TFDP
  | 0 => p1
  | 1 => p2

abbrev sq (s1 : Fin 5) (s2 : Fin 3) : ∀ i : Fin 2, Fin (T i).m
  | 0 => s1
  | 1 => s2

abbrev game : EFG where
  n := 2
  T := T
  terms := [⟨![1, 0], sq 3 0⟩, ⟨![1, 1], sq 2 1⟩]

abbrev xstar : game.Profile
  | 0 => ![1, 0, 1, 0, 0]
  | 1 => ![1, 1, 0]

abbrev prof (e : ℝ) : game.Profile
  | 0 => ![1, e, 1 - e, e * (1 - e), e * e]
  | 1 => ![1, 1 - e * e, e * e]

lemma erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
lemma erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

lemma uvec0 (x : game.Profile) : game.uvec 0 x = ![0, 0, x 1 1, x 1 0, 0] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase0, List.filter, sq]

lemma uvec1 (x : game.Profile) : game.uvec 1 x = ![0, x 0 2, 0] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase1, List.filter, sq]

section anc
variable (S : TFDP)
lemma anc_step {a b : Fin S.m} {j : Fin S.k} (h : S.dec b = some j) (hp : S.parent j = a) :
    S.Anc a b := Relation.ReflTransGen.single ⟨j, h, hp⟩

lemma anc_depth_le {a b : Fin S.m} (h : S.Anc a b) : S.depth a ≤ S.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (S.depth_lt _ j hj).le

lemma anc_cases {a b : Fin S.m} (h : S.Anc a b) (hne : a ≠ b) :
    ∃ j, S.dec b = some j ∧ S.Anc a (S.parent j) := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact ⟨j', hj', hd⟩

lemma not_anc_depth {a b : Fin S.m} (h : S.depth b < S.depth a) : ¬ S.Anc a b :=
  fun h' => absurd (anc_depth_le S h') (not_le.2 h)

lemma not_anc_eq {a b : Fin S.m} (hne : a ≠ b) (h : S.depth a = S.depth b) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j, hj, h2⟩ := anc_cases S h' hne
  have := anc_depth_le S h2
  have := S.depth_lt b j hj
  omega

lemma not_anc_up {a b : Fin S.m} {j : Fin S.k} (hd : S.dec b = some j) (hne : a ≠ b)
    (h : ¬ S.Anc a (S.parent j)) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j', hj', h2⟩ := anc_cases S h' hne
  rw [hd] at hj'; cases hj'
  exact h h2
end anc

open Classical in
lemma sub1 (σ : Fin 5) : Finset.univ.filter (fun τ => p1.Anc σ τ) =
    (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ := by
  fin_cases σ <;> ext τ <;> fin_cases τ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Fin.isValue, iff_true, iff_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;>
    first
    | (apply iff_of_true; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (apply iff_of_false; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide)))

open Classical in
lemma sub2 (σ : Fin 3) : Finset.univ.filter (fun τ => p2.Anc σ τ) =
    (![Finset.univ, {1}, {2}] : Fin 3 → Finset (Fin 3)) σ := by
  fin_cases σ <;> ext τ <;> fin_cases τ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Fin.isValue, iff_true, iff_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;>
    first
    | (apply iff_of_true; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (apply iff_of_false; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide)))

lemma acts1_0 : p1.acts 0 = {1, 2} := by decide
lemma acts1_1 : p1.acts 1 = {3, 4} := by decide
lemma acts2_0 : p2.acts 0 = {1, 2} := by decide

lemma W1 (u x : Fin 5 → ℝ) (σ : Fin 5) : p1.subVal u x σ =
    (∑ τ ∈ (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ, u τ * x τ) / x σ := by
  unfold TFDP.subVal; rw [sub1]

lemma W2 (u x : Fin 3 → ℝ) (σ : Fin 3) : p2.subVal u x σ =
    (∑ τ ∈ (![Finset.univ, {1}, {2}] : Fin 3 → Finset (Fin 3)) σ, u τ * x τ) / x σ := by
  unfold TFDP.subVal; rw [sub2]

lemma mem1 (x : Fin 5 → ℝ) (h0 : x 0 = 1) (e0 : x 0 = x 1 + x 2) (e1 : x 1 = x 3 + x 4)
    (hnn : ∀ σ, 0 ≤ x σ) : x ∈ p1.seqPoly := by
  refine ⟨h0, fun j => ?_, hnn⟩
  fin_cases j
  · show x 0 = ∑ σ ∈ p1.acts 0, x σ
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e0
  · show x 1 = ∑ σ ∈ p1.acts 1, x σ
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e1

lemma mem2 (x : Fin 3 → ℝ) (h0 : x 0 = 1) (e0 : x 0 = x 1 + x 2)
    (hnn : ∀ σ, 0 ≤ x σ) : x ∈ p2.seqPoly := by
  refine ⟨h0, fun j => ?_, hnn⟩
  fin_cases j
  show x 0 = ∑ σ ∈ p2.acts 0, x σ
  rw [acts2_0, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e0

lemma prof_eps {e : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 2) : game.IsEpsExtPerfectEq e (prof e) := by
  have hp0 : prof e 0 = ![1, e, 1 - e, e * (1 - e), e * e] := rfl
  have hp1 : prof e 1 = ![1, 1 - e * e, e * e] := rfl
  have h1e : 0 < 1 - e := by linarith
  have hee : e * e < e := by nlinarith
  intro i
  fin_cases i
  · show p1.IsAgentPerfectBR (game.uvec 0 (prof e)) e (prof e 0)
    have hu : game.uvec 0 (prof e) = ![0, 0, 1 - e * e, 1, 0] := by
      rw [uvec0, hp1]; funext σ; fin_cases σ <;> simp
    rw [hu, hp0]
    have w1 : p1.subVal ![0, 0, 1 - e * e, 1, 0] ![1, e, 1 - e, e * (1 - e), e * e] 1 = 1 - e := by
      rw [W1]; simp [Finset.sum_insert]; field_simp
    have w2 : p1.subVal ![0, 0, 1 - e * e, 1, 0] ![1, e, 1 - e, e * (1 - e), e * e] 2 = 1 - e * e := by
      rw [W1]; simp; field_simp
    have w3 : p1.subVal ![0, 0, 1 - e * e, 1, 0] ![1, e, 1 - e, e * (1 - e), e * e] 3 = 1 := by
      rw [W1]; simp; exact ⟨he.ne', h1e.ne'⟩
    have w4 : p1.subVal ![0, 0, 1 - e * e, 1, 0] ![1, e, 1 - e, e * (1 - e), e * e] 4 = 0 := by
      rw [W1]; simp
    refine ⟨mem1 _ (by simp) (by simp) (by simp; ring) (fun σ => by
      fin_cases σ <;> simp <;> nlinarith), fun σ => by fin_cases σ <;> simp <;> nlinarith, ?_⟩
    intro j a ha a' ha' hlt
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue] at ha ha'
      rw [acts1_0] at ha ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · show e ≤ e * 1; linarith
      · rw [w1, w2] at hlt; linarith
      · exact absurd hlt (lt_irrefl _)
    · simp only [Fin.mk_one, Fin.isValue] at ha ha'
      rw [acts1_1] at ha ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · rw [w3, w4] at hlt; linarith
      · show e * e ≤ e * e; exact le_refl _
      · exact absurd hlt (lt_irrefl _)
  · show p2.IsAgentPerfectBR (game.uvec 1 (prof e)) e (prof e 1)
    have hu : game.uvec 1 (prof e) = ![0, 1 - e, 0] := by
      rw [uvec1, hp0]; funext σ; fin_cases σ <;> simp
    rw [hu, hp1]
    have w1 : p2.subVal ![0, 1 - e, 0] ![1, 1 - e * e, e * e] 1 = 1 - e := by
      have hne : (1:ℝ) - e ^ 2 ≠ 0 := by nlinarith
      have hne' : (1:ℝ) - e * e ≠ 0 := by nlinarith
      rw [W2]; simp; field_simp
    have w2 : p2.subVal ![0, 1 - e, 0] ![1, 1 - e * e, e * e] 2 = 0 := by
      rw [W2]; simp
    refine ⟨mem2 _ (by simp) (by simp) (fun σ => by
      fin_cases σ <;> simp <;> nlinarith), fun σ => by fin_cases σ <;> simp <;> nlinarith, ?_⟩
    intro j a ha a' ha' hlt
    fin_cases j
    simp only [Fin.zero_eta, Fin.isValue] at ha ha'
    rw [acts2_0] at ha ha'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · rw [w1, w2] at hlt; linarith
    · show e * e ≤ e * 1; nlinarith
    · exact absurd hlt (lt_irrefl _)

open Filter Topology in
lemma prof_cont : Continuous (fun e : ℝ => prof e) := by
  refine continuous_pi fun i => continuous_pi fun σ => ?_
  fin_cases i <;> fin_cases σ <;> simp <;> fun_prop

open Filter Topology in
lemma xstar_efpe : game.IsExtPerfectEq xstar := by
  set et : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1) / 2 with het
  have hpos : ∀ t, 0 < et t := fun t => by simp only [het]; positivity
  have hle : ∀ t, et t ≤ 1 / 2 := by
    intro t
    simp only [het]
    have : 1 / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg t : (0:ℝ) ≤ t); linarith
    linarith
  have hlim : Tendsto et atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (2 : ℝ)
    simpa [het] using this
  have h0 : prof 0 = xstar := by
    funext i σ; fin_cases i <;> fin_cases σ <;> simp
  refine ⟨fun t => prof (et t), et, hpos, hlim, ?_, fun t => prof_eps (hpos t) (hle t)⟩
  have := (prof_cont.tendsto 0).comp hlim
  rw [h0] at this
  exact this


lemma ustar_eq_of (S : TFDP) (u : Fin S.m → ℝ) (σ : Fin S.m) (v : ℝ) (pt : Fin S.m → ℝ)
    (hpt : pt ∈ S.seqPoly) (hσ : pt σ = 1) (hv : ip u pt = v)
    (hub : ∀ x ∈ S.seqPoly, x σ = 1 → ip u x ≤ v) : S.ustar u σ = v := by
  unfold TFDP.ustar
  apply IsGreatest.csSup_eq
  refine ⟨⟨pt, ⟨hpt, hσ⟩, hv⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, hxσ⟩, rfl⟩
  exact hub x hx hxσ

lemma ip5 (u x : Fin 5 → ℝ) : ip u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 := by
  simp [ip, Fin.sum_univ_succ]; ring

lemma flow1 (x : Fin 5 → ℝ) (hx : x ∈ p1.seqPoly) :
    x 0 = 1 ∧ x 0 = x 1 + x 2 ∧ x 1 = x 3 + x 4 ∧ ∀ σ, 0 ≤ x σ := by
  refine ⟨hx.1, ?_, ?_, hx.2.2⟩
  · have := hx.2.1 0
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this
  · have := hx.2.1 1
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this

lemma usB (y0 yc : ℝ) : p1.ustar ![0, 0, yc, y0, 0] 2 = yc := by
  refine ustar_eq_of p1 _ 2 yc ![1, 0, 1, 0, 0]
    (mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)) (by simp)
    (by rw [ip5]; simp) ?_
  intro x hx h2
  obtain ⟨h0, e0, e1, hnn⟩ := flow1 x hx
  have h3 : x 3 = 0 := by have := hnn 3; have := hnn 4; linarith
  rw [ip5]; simp [h2, h3]

lemma usA (y0 yc : ℝ) (hy : 0 ≤ y0) : p1.ustar ![0, 0, yc, y0, 0] 1 = y0 := by
  refine ustar_eq_of p1 _ 1 y0 ![1, 1, 0, 1, 0]
    (mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)) (by simp)
    (by rw [ip5]; simp) ?_
  intro x hx h1
  obtain ⟨h0, e0, e1, hnn⟩ := flow1 x hx
  have h2 : x 2 = 0 := by linarith
  have h3 : x 3 ≤ 1 := by have := hnn 4; linarith
  rw [ip5]; simp [h2]; nlinarith

open Filter Topology in
lemma not_qpe : ¬ game.IsQuasiPerfectEq xstar := by
  rintro ⟨xt, εt, hpos, hε, hx, hbr⟩
  have hb : ∀ t, xt t 0 2 ≤ εt t := by
    intro t
    have hb0 : p1.IsQuasiPerfectBR (game.uvec 0 (xt t)) (εt t) (xt t 0) := hbr t 0
    have hb1 : p2.IsQuasiPerfectBR (game.uvec 1 (xt t)) (εt t) (xt t 1) := hbr t 1
    obtain ⟨hmem, hfm, hcond⟩ := hb0
    obtain ⟨hmem2, hfm2, -⟩ := hb1
    rw [uvec0] at hcond
    have hy0 : xt t 1 0 = 1 := hmem2.1
    have hsum : xt t 1 0 = xt t 1 1 + xt t 1 2 := by
      have := hmem2.2.1 0
      rw [acts2_0, Finset.sum_insert (by decide), Finset.sum_singleton] at this
      exact this
    have hyc : xt t 1 1 < 1 := by have := hfm2 2; linarith
    have hlt : p1.ustar ![0, 0, xt t 1 1, xt t 1 0, 0] 2 <
        p1.ustar ![0, 0, xt t 1 1, xt t 1 0, 0] 1 := by
      rw [usB, usA _ _ (by rw [hy0]; norm_num), hy0]; exact hyc
    have := hcond 0 2 (by rw [acts1_0]; simp) 1 (by rw [acts1_0]; simp) hlt
    change xt t 0 2 ≤ εt t * xt t 0 0 at this
    rw [show xt t 0 0 = 1 from hmem.1, mul_one] at this
    exact this
  have h1 : Tendsto (fun t => xt t 0 2) atTop (𝓝 (xstar 0 2)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx 0) 2
  have := le_of_tendsto_of_tendsto' h1 hε hb
  have hv : xstar 0 2 = 1 := rfl
  rw [hv] at this
  linarith

end ProperEqExtensive.EQIa

namespace ProperEqExtensive.EQIb

open ProperEqExtensive

abbrev p1 : TFDP where
  m := 5
  k := 2
  root := 0
  parent := ![0, 1]
  dec := ![none, some 0, some 0, some 1, some 1]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1, 2, 2]
  depth_lt := by decide


abbrev T : Fin 1 → TFDP := fun _ => p1

/-- One player: `A` then `a` (payoff 1) or `b` (payoff 0); or `B` (payoff 1). -/
abbrev game : EFG where
  n := 1
  T := T
  terms := [⟨![1], fun _ => (3 : Fin 5)⟩, ⟨![1], fun _ => (2 : Fin 5)⟩]

abbrev xstar : game.Profile := fun _ => ![1, 1, 0, 1, 0]

lemma uvec0 (x : game.Profile) : game.uvec 0 x = ![0, 0, 1, 1, 0] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, List.filter]

section anc
variable (S : TFDP)
lemma anc_step {a b : Fin S.m} {j : Fin S.k} (h : S.dec b = some j) (hp : S.parent j = a) :
    S.Anc a b := Relation.ReflTransGen.single ⟨j, h, hp⟩

lemma anc_depth_le {a b : Fin S.m} (h : S.Anc a b) : S.depth a ≤ S.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (S.depth_lt _ j hj).le

lemma anc_cases {a b : Fin S.m} (h : S.Anc a b) (hne : a ≠ b) :
    ∃ j, S.dec b = some j ∧ S.Anc a (S.parent j) := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact ⟨j', hj', hd⟩

lemma not_anc_depth {a b : Fin S.m} (h : S.depth b < S.depth a) : ¬ S.Anc a b :=
  fun h' => absurd (anc_depth_le S h') (not_le.2 h)

lemma not_anc_eq {a b : Fin S.m} (hne : a ≠ b) (h : S.depth a = S.depth b) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j, hj, h2⟩ := anc_cases S h' hne
  have := anc_depth_le S h2
  have := S.depth_lt b j hj
  omega

lemma not_anc_up {a b : Fin S.m} {j : Fin S.k} (hd : S.dec b = some j) (hne : a ≠ b)
    (h : ¬ S.Anc a (S.parent j)) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j', hj', h2⟩ := anc_cases S h' hne
  rw [hd] at hj'; cases hj'
  exact h h2
end anc

open Classical in
lemma sub1 (σ : Fin 5) : Finset.univ.filter (fun τ => p1.Anc σ τ) =
    (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ := by
  fin_cases σ <;> ext τ <;> fin_cases τ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Fin.isValue, iff_true, iff_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;>
    first
    | (apply iff_of_true; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (apply iff_of_false; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide)))


lemma acts1_0 : p1.acts 0 = {1, 2} := by decide
lemma acts1_1 : p1.acts 1 = {3, 4} := by decide

lemma W1 (u x : Fin 5 → ℝ) (σ : Fin 5) : p1.subVal u x σ =
    (∑ τ ∈ (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ, u τ * x τ) / x σ := by
  unfold TFDP.subVal; rw [sub1]

lemma mem1 (x : Fin 5 → ℝ) (h0 : x 0 = 1) (e0 : x 0 = x 1 + x 2) (e1 : x 1 = x 3 + x 4)
    (hnn : ∀ σ, 0 ≤ x σ) : x ∈ p1.seqPoly := by
  refine ⟨h0, fun j => ?_, hnn⟩
  fin_cases j
  · show x 0 = ∑ σ ∈ p1.acts 0, x σ
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e0
  · show x 1 = ∑ σ ∈ p1.acts 1, x σ
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e1


lemma ustar_eq_of (S : TFDP) (u : Fin S.m → ℝ) (σ : Fin S.m) (v : ℝ) (pt : Fin S.m → ℝ)
    (hpt : pt ∈ S.seqPoly) (hσ : pt σ = 1) (hv : ip u pt = v)
    (hub : ∀ x ∈ S.seqPoly, x σ = 1 → ip u x ≤ v) : S.ustar u σ = v := by
  unfold TFDP.ustar
  apply IsGreatest.csSup_eq
  refine ⟨⟨pt, ⟨hpt, hσ⟩, hv⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, hxσ⟩, rfl⟩
  exact hub x hx hxσ

lemma ip5 (u x : Fin 5 → ℝ) : ip u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 := by
  simp [ip, Fin.sum_univ_succ]; ring

lemma flow1 (x : Fin 5 → ℝ) (hx : x ∈ p1.seqPoly) :
    x 0 = 1 ∧ x 0 = x 1 + x 2 ∧ x 1 = x 3 + x 4 ∧ ∀ σ, 0 ≤ x σ := by
  refine ⟨hx.1, ?_, ?_, hx.2.2⟩
  · have := hx.2.1 0
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this
  · have := hx.2.1 1
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this

lemma ub1 (x : Fin 5 → ℝ) (hx : x ∈ p1.seqPoly) : ip ![0, 0, 1, 1, 0] x ≤ 1 := by
  obtain ⟨h0, e0, e1, hnn⟩ := flow1 x hx
  have := hnn 4
  rw [ip5]; simp; linarith

lemma memAa : (![1, 1, 0, 1, 0] : Fin 5 → ℝ) ∈ p1.seqPoly :=
  mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)
lemma memB : (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ∈ p1.seqPoly :=
  mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)
lemma memAb : (![1, 1, 0, 0, 1] : Fin 5 → ℝ) ∈ p1.seqPoly :=
  mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

lemma us1 : p1.ustar ![0, 0, 1, 1, 0] 1 = 1 :=
  ustar_eq_of p1 _ 1 1 _ memAa (by simp) (by rw [ip5]; simp) (fun x hx _ => ub1 x hx)
lemma us2 : p1.ustar ![0, 0, 1, 1, 0] 2 = 1 :=
  ustar_eq_of p1 _ 2 1 _ memB (by simp) (by rw [ip5]; simp) (fun x hx _ => ub1 x hx)
lemma us3 : p1.ustar ![0, 0, 1, 1, 0] 3 = 1 :=
  ustar_eq_of p1 _ 3 1 _ memAa (by simp) (by rw [ip5]; simp) (fun x hx _ => ub1 x hx)
lemma us4 : p1.ustar ![0, 0, 1, 1, 0] 4 = 0 := by
  refine ustar_eq_of p1 _ 4 0 _ memAb (by simp) (by rw [ip5]; simp) ?_
  intro x hx h4
  obtain ⟨h0, e0, e1, hnn⟩ := flow1 x hx
  have h3 : x 3 = 0 := by have := hnn 2; have := hnn 3; linarith
  have h2 : x 2 = 0 := by have := hnn 2; have := hnn 3; linarith
  rw [ip5]; simp [h2, h3]

abbrev qprof (e : ℝ) : game.Profile := fun _ => ![1, 1 - e, e, (1 - e) * (1 - e), e * (1 - e)]

lemma qprof_eps {e : ℝ} (he : 0 < e) (he1 : e < 1) : game.IsEpsQuasiPerfectEq e (qprof e) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h1e : 0 < 1 - e := by linarith
  show p1.IsQuasiPerfectBR (game.uvec 0 (qprof e)) e (qprof e 0)
  rw [uvec0]
  have hq : qprof e 0 = ![1, 1 - e, e, (1 - e) * (1 - e), e * (1 - e)] := rfl
  rw [hq]
  refine ⟨mem1 _ (by simp) (by simp <;> ring) (by simp <;> ring) (fun σ => by
    fin_cases σ <;> simp <;> nlinarith), fun σ => by fin_cases σ <;> simp <;> nlinarith, ?_⟩
  intro j a ha a' ha' hlt
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue] at ha ha'
    rw [acts1_0] at ha ha'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · rw [us1, us2] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [us1, us2] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (lt_irrefl _)
  · simp only [Fin.mk_one, Fin.isValue] at ha ha'
    rw [acts1_1] at ha ha'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · rw [us3, us4] at hlt; linarith
    · show e * (1 - e) ≤ e * (1 - e); exact le_refl _
    · exact absurd hlt (lt_irrefl _)

open Filter Topology in
lemma qprof_cont : Continuous (fun e : ℝ => qprof e) := by
  refine continuous_pi fun i => continuous_pi fun σ => ?_
  fin_cases σ <;> simp <;> fun_prop

open Filter Topology in
lemma xstar_qpe : game.IsQuasiPerfectEq xstar := by
  set et : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1) / 2 with het
  have hpos : ∀ t, 0 < et t := fun t => by simp only [het]; positivity
  have hle : ∀ t, et t < 1 := by
    intro t
    simp only [het]
    have : 1 / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg t : (0:ℝ) ≤ t); linarith
    linarith
  have hlim : Tendsto et atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (2 : ℝ)
    simpa [het] using this
  have h0 : qprof 0 = xstar := by
    funext i σ; fin_cases σ <;> simp
  refine ⟨fun t => qprof (et t), et, hpos, hlim, ?_, fun t => qprof_eps (hpos t) (hle t)⟩
  have := (qprof_cont.tendsto 0).comp hlim
  rw [h0] at this
  exact this

open Filter Topology in
open Filter Topology in
lemma not_efpe : ¬ game.IsExtPerfectEq xstar := by
  rintro ⟨xt, εt, hpos, hε, hx, hbr⟩
  have hb : ∀ t, xt t 0 1 ≤ εt t := by
    intro t
    obtain ⟨hmem, hfm, hcond⟩ := hbr t 0
    have hu : game.uvec 0 (xt t) = ![0, 0, 1, 1, 0] := uvec0 _
    rw [hu] at hcond
    have hx1 := hfm 1
    have hx4 := hfm 4
    have h01 : (xt t 0) 1 = (xt t 0) 3 + (xt t 0) 4 := by
      have := hmem.2.1 1
      rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton] at this
      exact this
    have wA : p1.subVal ![0, 0, 1, 1, 0] (xt t 0) 1 = (xt t 0) 3 / (xt t 0) 1 := by
      rw [W1]; simp [Finset.sum_insert]
    have wB : p1.subVal ![0, 0, 1, 1, 0] (xt t 0) 2 = 1 := by
      rw [W1]; simp; exact (hfm 2).ne'
    have hlt : p1.subVal ![0, 0, 1, 1, 0] (xt t 0) 1 < p1.subVal ![0, 0, 1, 1, 0] (xt t 0) 2 := by
      rw [wA, wB, div_lt_one hx1]; linarith
    have := hcond 0 1 (by rw [acts1_0]; simp) 2 (by rw [acts1_0]; simp) hlt
    have hr := hmem.1
    simp only at this
    change xt t 0 1 ≤ εt t * xt t 0 0 at this
    rw [show xt t 0 0 = 1 from hr, mul_one] at this
    exact this
  have h1 : Tendsto (fun t => xt t 0 1) atTop (𝓝 (xstar 0 1)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx 0) 1
  have := le_of_tendsto_of_tendsto' h1 hε hb
  simp at this
  linarith


end ProperEqExtensive.EQIb

open ProperEqExtensive in
theorem solution :
    (∃ (Γ : EFG) (x : Γ.Profile), Γ.IsExtPerfectEq x ∧ ¬ Γ.IsQuasiPerfectEq x) ∧
      (∃ (Γ : EFG) (x : Γ.Profile), Γ.IsQuasiPerfectEq x ∧ ¬ Γ.IsExtPerfectEq x) :=
  ⟨⟨ProperEqExtensive.EQIa.game, ProperEqExtensive.EQIa.xstar, ProperEqExtensive.EQIa.xstar_efpe,
    ProperEqExtensive.EQIa.not_qpe⟩,
   ⟨ProperEqExtensive.EQIb.game, ProperEqExtensive.EQIb.xstar, ProperEqExtensive.EQIb.xstar_qpe,
    ProperEqExtensive.EQIb.not_efpe⟩⟩
