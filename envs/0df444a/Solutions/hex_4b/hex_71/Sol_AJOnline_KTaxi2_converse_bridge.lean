-- Prove2me | solution 1 for AJOnline.KTaxi2.converse_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:22:34.955001+00:00
-- url     : https://prove2.me/submissions/bf60773f-5bfa-48ea-ac8b-74cbc67a2e27

import Mathlib
import Definitions.hex_f1.hex_f2.Def_AJOnline_KTaxi2

set_option autoImplicit false

open AJOnline.KTaxi2
open AJGames KTaxi.Competitive.Supplement
open scoped ENNReal NNReal

private lemma mem_cfg_of_valid_snoc : ∀ (X : Multiset ℝ) (s : List Mv) (q : ℝ × ℝ) (c : ℝ),
    s.getLast? = some (Mv.req q) → Valid X (s ++ [Mv.serve c]) → c ∈ cfg X s
  | _, [], _, _, hl, _ => by simp at hl
  | X, [.req q'], q, c, _, hv => by
    have h : c ∈ X ∧ Valid ((X.erase c).cons q'.2) [] := hv
    exact h.1
  | X, .req q' :: .serve a :: rest, q, c, hl, hv => by
    have hv' : a ∈ X ∧ Valid ((X.erase a).cons q'.2) (rest ++ [Mv.serve c]) := hv
    show c ∈ cfg ((X.erase a).cons q'.2) rest
    refine mem_cfg_of_valid_snoc _ rest q c ?_ hv'.2
    cases rest with
    | nil => simp at hl
    | cons m rest' => simpa using hl
  | X, .req _ :: .req _ :: _, _, _, _, hv => by simp [Valid] at hv
  | X, .serve _ :: _, _, _, _, hv => by simp [Valid] at hv

private lemma eq_pure_of {α : Type*} (p : PMF α) (a : α) (h : ∀ b, b ≠ a → p b = 0) :
    p = PMF.pure a := by
  have ha : p a = 1 := by
    rw [← PMF.tsum_coe p]
    exact (tsum_eq_single a (fun b hb => h b hb)).symm
  ext b
  by_cases hb : b = a
  · subst hb; rw [PMF.pure_apply_self, ha]
  · rw [PMF.pure_apply_of_ne _ _ hb, h b hb]

/-- Read a next-move option as a serving location. -/
private def locOf (d : ℝ) : Option Mv → ℝ
  | some (Mv.serve a) => a
  | _ => d

open Classical in
private noncomputable def lawOf (x₀ : Fin 2 → ℝ) (β : BehStrategy (game x₀)) (X : Multiset ℝ)
    (q : ℝ × ℝ) : PMF ℝ :=
  if h : ∃ s ∈ (game x₀).pos, cfg (locations x₀) s = X ∧ s.getLast? = some (Mv.req q) then
    (β.next h.choose).map (locOf q.1)
  else if q.1 ∈ X then PMF.pure q.1
  else if hX : X ≠ 0 then PMF.pure (Classical.choose (Multiset.exists_mem_of_ne_zero hX))
  else PMF.pure q.1

theorem solution (x₀ : Fin 2 → ℝ) (β : BehStrategy (game x₀))
    (hdep : ∀ s ∈ (game x₀).pos, ∀ t ∈ (game x₀).pos,
      cfg (locations x₀) s = cfg (locations x₀) t → s.getLast? = t.getLast? → β.next s = β.next t)
    (hstop : ∀ s ∈ (game x₀).pos, ∀ q, s.getLast? = some (Mv.req q) → β.next s none = 0)
    (hlazy : ∀ s ∈ (game x₀).pos, ∀ q, s.getLast? = some (Mv.req q) →
      q.1 ∈ cfg (locations x₀) s → β.next s = PMF.pure (some (Mv.serve q.1))) :
    ∃ A : MemorylessPolicy, ∀ s ∈ (game x₀).pos, (behOf A x₀).next s = β.next s := by
  -- at a legal position ending with a request, `β` only serves from the configuration
  have hsupp : ∀ s ∈ (game x₀).pos, ∀ q, s.getLast? = some (Mv.req q) → ∀ o,
      β.next s o ≠ 0 → ∃ b, o = some (Mv.serve b) ∧ b ∈ cfg (locations x₀) s := by
    intro s hs q hl o ho
    cases o with
    | none => exact absurd (hstop s hs q hl) ho
    | some m =>
      obtain ⟨_, hP, hext⟩ := β.legal s m ho
      cases m with
      | req r => exact absurd hP (by simp [lab])
      | serve b => exact ⟨b, rfl, mem_cfg_of_valid_snoc _ s q b hl (hext hs)⟩
  -- pulling back and pushing forward is the identity
  have hround : ∀ s ∈ (game x₀).pos, ∀ q, s.getLast? = some (Mv.req q) →
      ((β.next s).map (locOf q.1)).bind (fun a => PMF.pure (some (Mv.serve a))) = β.next s := by
    intro s hs q hl
    rw [PMF.map, PMF.bind_bind]
    conv_rhs => rw [← PMF.bind_pure (β.next s)]
    ext o
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun o' => ?_
    by_cases h0 : β.next s o' = 0
    · rw [h0, zero_mul, zero_mul]
    · obtain ⟨b, rfl, _⟩ := hsupp s hs q hl o' h0
      simp [locOf]
  refine ⟨{ law := lawOf x₀ β, supported := ?_, lazy := ?_ }, ?_⟩
  · intro X q a hX ha
    unfold lawOf at ha
    split_ifs at ha with h h1 h2
    · obtain ⟨hs, hcfg, hl⟩ := h.choose_spec
      rw [PMF.map_apply] at ha
      obtain ⟨o, ho⟩ : ∃ o, (if a = locOf q.1 o then β.next h.choose o else 0) ≠ 0 := by
        by_contra hne; push Not at hne; exact ha (ENNReal.tsum_eq_zero.2 hne)
      split_ifs at ho with hao
      · obtain ⟨b, rfl, hb⟩ := hsupp _ hs q hl o ho
        simp only [locOf] at hao
        rw [hao, ← hcfg]; exact hb
      · exact absurd rfl ho
    · rw [PMF.pure_apply] at ha; split_ifs at ha with hh
      · rw [hh]; exact h1
      · exact absurd rfl ha
    · rw [PMF.pure_apply] at ha; split_ifs at ha with hh
      · rw [hh]; exact Classical.choose_spec (Multiset.exists_mem_of_ne_zero h2)
      · exact absurd rfl ha
    · push Not at h2; subst h2; simp at hX
  · intro X q hX hq
    unfold lawOf
    split_ifs with h
    · obtain ⟨hs, hcfg, hl⟩ := h.choose_spec
      rw [hlazy _ hs q hl (hcfg.symm ▸ hq), PMF.pure_map]
      rfl
    · rfl
  · intro s hs
    show nextOf _ x₀ s = β.next s
    unfold nextOf
    cases hl : s.getLast? with
    | none =>
      symm; refine eq_pure_of _ _ fun o ho => ?_
      obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 ho
      by_contra h
      obtain ⟨⟨m', hm', _⟩, _, _⟩ := β.legal s m h
      rw [hl] at hm'; cases hm'
    | some m =>
      cases m with
      | serve b =>
        symm; refine eq_pure_of _ _ fun o ho => ?_
        obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 ho
        by_contra h
        obtain ⟨⟨m', hm', hO⟩, _, _⟩ := β.legal s m h
        rw [hl] at hm'; cases hm'; simp [lab] at hO
      | req q =>
        simp only
        have hex : ∃ t ∈ (game x₀).pos, cfg (locations x₀) t = cfg (locations x₀) s ∧
            t.getLast? = some (Mv.req q) := ⟨s, hs, rfl, hl⟩
        have hlaw : lawOf x₀ β (cfg (locations x₀) s) q = (β.next s).map (locOf q.1) := by
          unfold lawOf
          rw [dif_pos hex]
          obtain ⟨ht, hcfg, hl'⟩ := hex.choose_spec
          rw [hdep _ ht s hs hcfg (hl'.trans hl.symm)]
        show (lawOf x₀ β (cfg (locations x₀) s) q).bind _ = _
        rw [hlaw, hround s hs q hl]
