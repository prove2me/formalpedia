-- Prove2me | solution 1 for AJOnline.rand_tensor_competitive
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:23:58.915059+00:00
-- url     : https://prove2.me/submissions/f8479192-af1a-4b57-9ed3-ddd1a11c8918

import Mathlib
import Definitions.hex_64.hex_89.Def_AJOnline_CostedGame
import Definitions.hex_f6.hex_49.Def_AJGames_BehTensor

set_option autoImplicit false

open AJOnline
open AJGames
open scoped ENNReal NNReal

universe u

private lemma bind_congr_supp {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a, p a ≠ 0 → f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ha]

private lemma map_bind' {α β γ : Type*} (p : PMF α) (f : α → PMF β) (g : β → γ) :
    (p.bind f).map g = p.bind fun a => (f a).map g := by
  simp only [PMF.map, PMF.bind_bind]

private lemma bind_map' {α β γ : Type*} (p : PMF α) (h : α → β) (f : β → PMF γ) :
    (p.map h).bind f = p.bind fun a => f (h a) := by
  simp only [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]

private lemma tsum_map_mul {α β : Type*} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ∑' t, p t * f (g t) = ∑' u, (p.map g) u * f u := by
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun t => ?_
  rw [tsum_eq_single (g t) (fun u hu => by rw [if_neg hu, zero_mul])]
  simp

variable {A B : Game.{u}}

private lemma tensor_snoc {s : List (A.M ⊕ B.M)} {a : A.M ⊕ B.M}
    (hs : s ∈ (Game.tensor A B).pos) (hTR : ∀ m, s.getLast? = some m → TR A.lab B.lab m a)
    (hL : projL (s ++ [a]) ∈ A.pos) (hR : projR (s ++ [a]) ∈ B.pos) :
    s ++ [a] ∈ (Game.tensor A B).pos :=
  ⟨List.isChain_append.2 ⟨hs.1, List.isChain_singleton _, fun x hx y hy => by
    simp at hy; subst hy; exact hTR x hx⟩, hL, hR⟩

private lemma not_ptm_snoc {G : Game.{u}} (s : List G.M) (x : G.M) (hx : G.lab x = Pl.P) :
    ¬ PlayerToMove G (s ++ [x]) := by
  rintro ⟨m, hm, hO⟩
  simp at hm; subst hm; rw [hx] at hO; cases hO

private lemma lab_ne_O {G : Game.{u}} {s : List G.M} (h : ¬ PlayerToMove G s) {m : G.M}
    (hm : s.getLast? = some m) : G.lab m ≠ Pl.O := fun hO => h ⟨m, hm, hO⟩

private lemma ptm_snoc {G : Game.{u}} (s : List G.M) (x : G.M) (hx : G.lab x = Pl.O) :
    PlayerToMove G (s ++ [x]) := ⟨x, by simp, hx⟩

/-- The left restriction of the play-out of `βA ⊗ βB` is the play-out of `βA` on the left
requests of the Opponent-labelled prefix of the script. -/
private lemma map_projL_playOut (βA : BehStrategy A) (βB : BehStrategy B)
    (hsB : βB.NonStop) (hoA : OpenToOpponent A) (hoB : OpenToOpponent B) :
    ∀ (rs s : List (A.M ⊕ B.M)), s ∈ (Game.tensor A B).pos →
      ¬ PlayerToMove (Game.tensor A B) s → ¬ PlayerToMove A (projL s) →
      ¬ PlayerToMove B (projR s) →
      (playOut (tensorB βA βB) s rs).map projL =
        playOut βA (projL s) (projL (rs.takeWhile fun r => decide (Sum.elim A.lab B.lab r = Pl.O)))
  | [], s, _, _, _, _ => by simp [playOut, PMF.pure_map, projL]
  | Sum.inl a :: rs, s, hs, hn, hnA, hnB => by
    by_cases ha : A.lab a = Pl.O
    · have hA1 : projL s ++ [a] ∈ A.pos := hoA _ hs.2.1 hnA a ha
      have h1 : s ++ [Sum.inl a] ∈ (Game.tensor A B).pos :=
        tensor_snoc hs (fun m hm => ⟨by
            intro he; exact lab_ne_O hn hm (he.trans ha), Or.inr ha⟩)
          (by rw [projL_snoc_inl]; exact hA1) (by rw [projR_snoc_inl]; exact hs.2.2)
      rw [show (Sum.inl a :: rs).takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) = Sum.inl a :: rs.takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) from
        List.takeWhile_cons_of_pos (decide_eq_true ha), projL_cons_inl]
      have hnext : (tensorB βA βB).next (s ++ [Sum.inl a]) =
          (βA.next (projL s ++ [a])).map (Option.map Sum.inl) := by
        show tensorBNext βA βB _ = _
        unfold tensorBNext
        simp [projL_snoc_inl]
      simp only [playOut]
      rw [if_pos ⟨ha, h1⟩, if_pos ⟨ha, hA1⟩, hnext, map_bind', bind_map']
      refine bind_congr_supp _ _ _ fun o ho => ?_
      cases o with
      | none => simp [PMF.pure_map, projL_snoc_inl]
      | some x =>
        obtain ⟨_, hx, hext⟩ := βA.legal _ x ho
        simp only [Option.map_some, Option.elim_some]
        have h2 : s ++ [Sum.inl a] ++ [Sum.inl x] ∈ (Game.tensor A B).pos :=
          tensor_snoc h1 (fun m hm => by
              simp at hm; subst hm
              exact ⟨by show A.lab a ≠ A.lab x; rw [ha, hx]; decide, Or.inl rfl⟩)
            (by rw [projL_snoc_inl, projL_snoc_inl]; exact hext hA1)
            (by rw [projR_snoc_inl, projR_snoc_inl]; exact hs.2.2)
        rw [map_projL_playOut βA βB hsB hoA hoB rs _ h2 (not_ptm_snoc _ _ hx)
          (by rw [projL_snoc_inl]; exact not_ptm_snoc _ _ hx)
          (by rw [projR_snoc_inl, projR_snoc_inl]; exact hnB),
          projL_snoc_inl, projL_snoc_inl]
    · rw [show (Sum.inl a :: rs).takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) = [] from
        List.takeWhile_cons_of_neg (fun h => ha (of_decide_eq_true h))]
      simp only [playOut]
      rw [if_neg (fun h => ha h.1)]
      simp [PMF.pure_map, playOut]
  | Sum.inr b :: rs, s, hs, hn, hnA, hnB => by
    by_cases hb : B.lab b = Pl.O
    · have hB1 : projR s ++ [b] ∈ B.pos := hoB _ hs.2.2 hnB b hb
      have h1 : s ++ [Sum.inr b] ∈ (Game.tensor A B).pos :=
        tensor_snoc hs (fun m hm => ⟨by
            intro he; exact lab_ne_O hn hm (he.trans hb), Or.inr hb⟩)
          (by rw [projL_snoc_inr]; exact hs.2.1) (by rw [projR_snoc_inr]; exact hB1)
      rw [show (Sum.inr b :: rs).takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) = Sum.inr b :: rs.takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) from
        List.takeWhile_cons_of_pos (decide_eq_true hb), projL_cons_inr]
      have hnext : (tensorB βA βB).next (s ++ [Sum.inr b]) =
          (βB.next (projR s ++ [b])).map (Option.map Sum.inr) := by
        show tensorBNext βA βB _ = _
        unfold tensorBNext
        simp [projR_snoc_inr]
      conv_lhs => simp only [playOut]
      rw [if_pos ⟨hb, h1⟩, hnext, map_bind', bind_map']
      conv_rhs => rw [← PMF.bind_const (βB.next (projR s ++ [b]))
        (playOut βA (projL s) _)]
      refine bind_congr_supp _ _ _ fun o ho => ?_
      cases o with
      | none => exact absurd (hsB _ hB1 (ptm_snoc _ _ hb)) ho
      | some y =>
        obtain ⟨_, hy, hext⟩ := βB.legal _ y ho
        simp only [Option.map_some, Option.elim_some]
        have h2 : s ++ [Sum.inr b] ++ [Sum.inr y] ∈ (Game.tensor A B).pos :=
          tensor_snoc h1 (fun m hm => by
              simp at hm; subst hm
              exact ⟨by show B.lab b ≠ B.lab y; rw [hb, hy]; decide, Or.inl rfl⟩)
            (by rw [projL_snoc_inr, projL_snoc_inr]; exact hs.2.1)
            (by rw [projR_snoc_inr, projR_snoc_inr]; exact hext hB1)
        rw [map_projL_playOut βA βB hsB hoA hoB rs _ h2 (not_ptm_snoc _ _ hy)
          (by rw [projL_snoc_inr, projL_snoc_inr]; exact hnA)
          (by rw [projR_snoc_inr]; exact not_ptm_snoc _ _ hy),
          projL_snoc_inr, projL_snoc_inr]
    · rw [show (Sum.inr b :: rs).takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) = [] from
        List.takeWhile_cons_of_neg (fun h => hb (of_decide_eq_true h))]
      simp only [playOut]
      rw [if_neg (fun h => hb h.1)]
      simp [PMF.pure_map, playOut]

/-- The mirror statement for the right restriction. -/
private lemma map_projR_playOut (βA : BehStrategy A) (βB : BehStrategy B)
    (hsA : βA.NonStop) (hoA : OpenToOpponent A) (hoB : OpenToOpponent B) :
    ∀ (rs s : List (A.M ⊕ B.M)), s ∈ (Game.tensor A B).pos →
      ¬ PlayerToMove (Game.tensor A B) s → ¬ PlayerToMove A (projL s) →
      ¬ PlayerToMove B (projR s) →
      (playOut (tensorB βA βB) s rs).map projR =
        playOut βB (projR s) (projR (rs.takeWhile fun r => decide (Sum.elim A.lab B.lab r = Pl.O)))
  | [], s, _, _, _, _ => by simp [playOut, PMF.pure_map, projR]
  | Sum.inr b :: rs, s, hs, hn, hnA, hnB => by
    by_cases hb : B.lab b = Pl.O
    · have hB1 : projR s ++ [b] ∈ B.pos := hoB _ hs.2.2 hnB b hb
      have h1 : s ++ [Sum.inr b] ∈ (Game.tensor A B).pos :=
        tensor_snoc hs (fun m hm => ⟨by
            intro he; exact lab_ne_O hn hm (he.trans hb), Or.inr hb⟩)
          (by rw [projL_snoc_inr]; exact hs.2.1) (by rw [projR_snoc_inr]; exact hB1)
      rw [show (Sum.inr b :: rs).takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) = Sum.inr b :: rs.takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) from
        List.takeWhile_cons_of_pos (decide_eq_true hb), projR_cons_inr]
      have hnext : (tensorB βA βB).next (s ++ [Sum.inr b]) =
          (βB.next (projR s ++ [b])).map (Option.map Sum.inr) := by
        show tensorBNext βA βB _ = _
        unfold tensorBNext
        simp [projR_snoc_inr]
      simp only [playOut]
      rw [if_pos ⟨hb, h1⟩, if_pos ⟨hb, hB1⟩, hnext, map_bind', bind_map']
      refine bind_congr_supp _ _ _ fun o ho => ?_
      cases o with
      | none => simp [PMF.pure_map, projR_snoc_inr]
      | some y =>
        obtain ⟨_, hy, hext⟩ := βB.legal _ y ho
        simp only [Option.map_some, Option.elim_some]
        have h2 : s ++ [Sum.inr b] ++ [Sum.inr y] ∈ (Game.tensor A B).pos :=
          tensor_snoc h1 (fun m hm => by
              simp at hm; subst hm
              exact ⟨by show B.lab b ≠ B.lab y; rw [hb, hy]; decide, Or.inl rfl⟩)
            (by rw [projL_snoc_inr, projL_snoc_inr]; exact hs.2.1)
            (by rw [projR_snoc_inr, projR_snoc_inr]; exact hext hB1)
        rw [map_projR_playOut βA βB hsA hoA hoB rs _ h2 (not_ptm_snoc _ _ hy)
          (by rw [projL_snoc_inr, projL_snoc_inr]; exact hnA)
          (by rw [projR_snoc_inr]; exact not_ptm_snoc _ _ hy),
          projR_snoc_inr, projR_snoc_inr]
    · rw [show (Sum.inr b :: rs).takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) = [] from
        List.takeWhile_cons_of_neg (fun h => hb (of_decide_eq_true h))]
      simp only [playOut]
      rw [if_neg (fun h => hb h.1)]
      simp [PMF.pure_map, playOut]
  | Sum.inl a :: rs, s, hs, hn, hnA, hnB => by
    by_cases ha : A.lab a = Pl.O
    · have hA1 : projL s ++ [a] ∈ A.pos := hoA _ hs.2.1 hnA a ha
      have h1 : s ++ [Sum.inl a] ∈ (Game.tensor A B).pos :=
        tensor_snoc hs (fun m hm => ⟨by
            intro he; exact lab_ne_O hn hm (he.trans ha), Or.inr ha⟩)
          (by rw [projL_snoc_inl]; exact hA1) (by rw [projR_snoc_inl]; exact hs.2.2)
      rw [show (Sum.inl a :: rs).takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) = Sum.inl a :: rs.takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) from
        List.takeWhile_cons_of_pos (decide_eq_true ha), projR_cons_inl]
      have hnext : (tensorB βA βB).next (s ++ [Sum.inl a]) =
          (βA.next (projL s ++ [a])).map (Option.map Sum.inl) := by
        show tensorBNext βA βB _ = _
        unfold tensorBNext
        simp [projL_snoc_inl]
      conv_lhs => simp only [playOut]
      rw [if_pos ⟨ha, h1⟩, hnext, map_bind', bind_map']
      conv_rhs => rw [← PMF.bind_const (βA.next (projL s ++ [a]))
        (playOut βB (projR s) _)]
      refine bind_congr_supp _ _ _ fun o ho => ?_
      cases o with
      | none => exact absurd (hsA _ hA1 (ptm_snoc _ _ ha)) ho
      | some x =>
        obtain ⟨_, hx, hext⟩ := βA.legal _ x ho
        simp only [Option.map_some, Option.elim_some]
        have h2 : s ++ [Sum.inl a] ++ [Sum.inl x] ∈ (Game.tensor A B).pos :=
          tensor_snoc h1 (fun m hm => by
              simp at hm; subst hm
              exact ⟨by show A.lab a ≠ A.lab x; rw [ha, hx]; decide, Or.inl rfl⟩)
            (by rw [projL_snoc_inl, projL_snoc_inl]; exact hext hA1)
            (by rw [projR_snoc_inl, projR_snoc_inl]; exact hs.2.2)
        rw [map_projR_playOut βA βB hsA hoA hoB rs _ h2 (not_ptm_snoc _ _ hx)
          (by rw [projL_snoc_inl]; exact not_ptm_snoc _ _ hx)
          (by rw [projR_snoc_inl, projR_snoc_inl]; exact hnB),
          projR_snoc_inl, projR_snoc_inl]
    · rw [show (Sum.inl a :: rs).takeWhile (fun r => decide (Sum.elim A.lab B.lab r = Pl.O)) = [] from
        List.takeWhile_cons_of_neg (fun h => ha (of_decide_eq_true h))]
      simp only [playOut]
      rw [if_neg (fun h => ha h.1)]
      simp [PMF.pure_map, playOut]

theorem solution (C D : CostedGame.{u}) (βA : BehStrategy C.G) (βB : BehStrategy D.G)
    (ρ₁ b₁ ρ₂ b₂ : ℝ≥0) (hA : RandCompetitive C βA ρ₁ b₁) (hB : RandCompetitive D βB ρ₂ b₂)
    (hsA : βA.NonStop) (hsB : βB.NonStop) (hoA : OpenToOpponent C.G) (hoB : OpenToOpponent D.G) :
    RandCompetitive (C.tensor D) (tensorB βA βB) (max ρ₁ ρ₂) (b₁ + b₂) := by
  intro rs
  set tw := rs.takeWhile fun r => decide (Sum.elim C.G.lab D.G.lab r = Pl.O)
  have h0 : ([] : List (C.G.M ⊕ D.G.M)) ∈ (Game.tensor C.G D.G).pos := (Game.tensor C.G D.G).nil_mem
  have hn : ∀ {G : Game.{u}}, ¬ PlayerToMove G [] := fun ⟨m, hm, _⟩ => by simp at hm
  have hL := map_projL_playOut βA βB hsB hoA hoB rs [] h0 hn hn hn
  have hR := map_projR_playOut βA βB hsA hoA hoB rs [] h0 hn hn hn
  simp only [projL_nil', projR_nil'] at hL hR
  have hsplit : ∀ (f : List C.G.M → ℝ≥0∞) (g : List D.G.M → ℝ≥0∞),
      ∑' t, playOut (tensorB βA βB) [] rs t * (f (projL t) + g (projR t)) =
        ∑' u, playOut βA [] (projL tw) u * f u + ∑' v, playOut βB [] (projR tw) v * g v := by
    intro f g
    simp_rw [mul_add]
    rw [ENNReal.tsum_add, tsum_map_mul _ projL f, tsum_map_mul _ projR g, hL, hR]
  have ealg : expAlg (C.tensor D) (tensorB βA βB) rs =
      expAlg C βA (projL tw) + expAlg D βB (projR tw) := hsplit C.alg D.alg
  have eopt : expOpt (C.tensor D) (tensorB βA βB) rs =
      expOpt C βA (projL tw) + expOpt D βB (projR tw) := hsplit C.opt D.opt
  rw [ealg, eopt]
  calc expAlg C βA (projL tw) + expAlg D βB (projR tw)
      ≤ ((ρ₁ : ℝ≥0∞) * expOpt C βA (projL tw) + b₁) +
        ((ρ₂ : ℝ≥0∞) * expOpt D βB (projR tw) + b₂) := add_le_add (hA _) (hB _)
    _ ≤ ((max ρ₁ ρ₂ : ℝ≥0) : ℝ≥0∞) * expOpt C βA (projL tw) + b₁ +
        (((max ρ₁ ρ₂ : ℝ≥0) : ℝ≥0∞) * expOpt D βB (projR tw) + b₂) := by
      gcongr
      · exact_mod_cast le_max_left ρ₁ ρ₂
      · exact_mod_cast le_max_right ρ₁ ρ₂
    _ = ((max ρ₁ ρ₂ : ℝ≥0) : ℝ≥0∞) * (expOpt C βA (projL tw) + expOpt D βB (projR tw)) +
        ((b₁ + b₂ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, mul_add]; ring
