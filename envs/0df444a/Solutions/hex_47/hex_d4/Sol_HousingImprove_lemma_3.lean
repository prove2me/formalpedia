-- Prove2me | solution 1 for HousingImprove.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T16:25:24.780132+00:00
-- url     : https://prove2.me/submissions/f18a2bdd-e8ed-4ed5-96c1-6f7e238a3897

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Theorems.hex_af.hex_09.Thm_HousingImprove_distinct_improvers
import Theorems.hex_4f.hex_9d.Thm_HousingImprove_step_invariants
import Theorems.hex_f0.hex_16.Thm_HousingImprove_lemma_1
import Theorems.hex_e9.hex_4b.Thm_HousingImprove_lemma_2
import Theorems.hex_bd.hex_b6.Thm_HousingImprove_lemma_3_claim

open HousingImprove

universe u

private lemma tildeAcc_refl {N : Type u} (H' : Market N) (p : N) (X : Equiv.Perm N)
    (Q : Set N) (hQ : Q ⊆ Qset H' X p) (x : Tilde Q) :
    tildeAcc H' p Q x x := by
  cases x with
  | inl a =>
    refine ⟨(H'.isStrictOrder a).irrefl a, ?_⟩
    rintro ⟨haQ, rfl⟩
    exact (hQ haQ).1 rfl
  | inr q => rfl

private lemma acceptable_imp_tildeAcc {N : Type u} (H' : Market N) (p : N) (X : Equiv.Perm N)
    (Q : Set N) (hQ : Q ⊆ Qset H' X p) {x y : Tilde Q}
    (hacc : (tildeMarket H' p Q).Acceptable x y) :
    tildeAcc H' p Q x y := by
  by_contra hnot
  exact hacc (Or.inr ⟨hnot, tildeAcc_refl H' p X Q hQ x⟩)

private lemma tildeAcc_inl_inl_imp_acceptable {N : Type u} (H' : Market N) (p : N) (Q : Set N)
    {a b : N} (hacc : tildeAcc H' p Q (.inl a) (.inl b)) :
    (tildeMarket H' p Q).Acceptable (.inl a) (.inl b) := by
  rintro (⟨_, _, hrel⟩ | ⟨hnot, _⟩)
  · exact hacc.1 hrel
  · exact hnot hacc

private lemma X_acceptable_H' {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (hX : H.IsCore X) (hH : IsPImprovement p H H') (a : N) :
    H'.Acceptable a (X a) := by
  have hchar := (distinct_improvers p H H').1.mp hH
  intro hlt
  by_cases hap : a = p
  · subst hap
    rw [hchar.1] at hlt
    exact hX.1 a hlt
  · by_cases hXp : X a = p
    · rw [hXp] at hlt
      have hHlt := (hchar.2 a hap).2.2 a hlt
      rw [← hXp] at hHlt
      exact hX.1 a hHlt
    · have hHlt := ((hchar.2 a hap).1 (X a) a hXp hap).mp hlt
      exact hX.1 a hHlt

private lemma tildeAcc_inl_imp_H'_acc {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : Q ⊆ Qset H' X p) {a : N} {c : Tilde Q}
    (hacc : tildeAcc H' p Q (.inl a) c) :
    H'.Acceptable a (tildeIota p c) := by
  cases c with
  | inl c₀ => exact hacc.1
  | inr q =>
    have hqa : q.1 = a := hacc
    have haQ : a ∈ Q := hqa ▸ q.2
    have hXp : H'.lt a (X a) p := (hQ haQ).2
    intro hpa
    exact X_acceptable_H' H H' p X hX hH a ((H'.isStrictOrder a).trans (X a) p a hXp hpa)

theorem solution {N : Type u} [Fintype N] (H H' : Market N) (p : N) (X : Equiv.Perm N)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q) (s : HMState Q) (hs : HMReachable H' X p Q s) (hT : s.IsTerminal)
    (XR : Equiv.Perm s.RN) (hXR : (H'.restrict s.RN).IsCore XR) :
    ∃ X' : Equiv.Perm N, s.IsOutput p XR X' ∧ H'.IsCore X' := by
  classical
  have hinv := step_invariants H H' p X hX hH Q hQ s hs
  have hsub := hinv.1
  have hY_exists : ∀ a : N, a ∉ s.RN → ∃ b : Tilde Q, s.Y (.inl a) = some b := by
    intro a ha
    have ha_notV : Sum.inl a ∉ s.V := by
      intro hV
      obtain ⟨q, hq⟩ := hinv.2.1 hV
      cases hq
    exact Option.ne_none_iff_exists'.mp (fun h => ha_notV ⟨ha, h⟩)
  let f : N → N := fun a =>
    if h : a ∈ s.RN then (XR ⟨a, h⟩).1 else tildeIota p (Classical.choose (hY_exists a h))
  have hout_f : s.IsOutput p XR f := by
    refine ⟨?_, ?_⟩
    · intro a h
      simp [f, h]
    · intro a b ha hYa
      simp only [f, ha, ↓reduceDIte]
      have hch := Classical.choose_spec (hY_exists a ha)
      exact congrArg (tildeIota p) (Option.some.inj (hch.symm.trans hYa))
  have hinr_to_p : ∀ {a : N} {q : {x : N // x ∈ Q}},
      s.Y (.inl a) = some (.inr q) → s.Y (.inr q) = some (.inl p) := by
    intro a q hYa
    have hq_alive : Sum.inr q ∈ s.alive := (hsub.1 _ _ hYa).2.1
    have hq_notU : Sum.inr q ∉ s.U := fun hU => hU.2 (.inl a) hYa
    have hq_notV : Sum.inr q ∉ s.V := by rwa [← hT]
    have hYq_ne : s.Y (.inr q) ≠ none := fun h => hq_notV ⟨hq_alive, h⟩
    obtain ⟨w, hYq⟩ := Option.ne_none_iff_exists'.mp hYq_ne
    have hacc_w : tildeAcc H' p Q (.inr q) w :=
      acceptable_imp_tildeAcc H' p X Q hQ.2 (hsub.1 _ _ hYq).2.2
    cases w with
    | inl b =>
      have hbp : b = p := hacc_w
      rw [hbp] at hYq
      exact hYq
    | inr q' =>
      have hqq : q = q' := hacc_w
      rw [← hqq] at hYq
      exact absurd (hsub.2 _ _ _ hYa hYq) Sum.inl_ne_inr
  have hf_RN : ∀ a : N, f a ∈ s.RN ↔ a ∈ s.RN := by
    intro a
    constructor
    · intro hfa
      by_contra ha
      obtain ⟨b, hYa⟩ := hY_exists a ha
      have hfa_eq : f a = tildeIota p b := hout_f.2 a b ha hYa
      rw [hfa_eq] at hfa
      cases b with
      | inl b₀ =>
        exact (hsub.1 _ _ hYa).2.1 hfa
      | inr q =>
        exact (hsub.1 _ _ (hinr_to_p hYa)).2.1 hfa
    · intro ha
      simp only [f, ha, ↓reduceDIte]
      exact (XR ⟨a, ha⟩).2
  have hinj : Function.Injective f := by
    intro a₁ a₂ hfeq
    by_cases h1 : a₁ ∈ s.RN
    · have h2 : a₂ ∈ s.RN := (hf_RN a₂).mp (hfeq ▸ (hf_RN a₁).mpr h1)
      have heq1 : (XR ⟨a₁, h1⟩).1 = (XR ⟨a₂, h2⟩).1 := by
        simpa [f, h1, h2] using hfeq
      have heq2 : (⟨a₁, h1⟩ : s.RN) = ⟨a₂, h2⟩ := XR.injective (Subtype.ext heq1)
      exact congrArg Subtype.val heq2
    · have h2 : a₂ ∉ s.RN := fun h2' => h1 ((hf_RN a₁).mp (hfeq.symm ▸ (hf_RN a₂).mpr h2'))
      obtain ⟨b₁, hY1⟩ := hY_exists a₁ h1
      obtain ⟨b₂, hY2⟩ := hY_exists a₂ h2
      have hiota : tildeIota p b₁ = tildeIota p b₂ := by
        rw [← hout_f.2 a₁ b₁ h1 hY1, ← hout_f.2 a₂ b₂ h2 hY2, hfeq]
      cases b₁ with
      | inl c₁ =>
        cases b₂ with
        | inl c₂ =>
          have hc : c₁ = c₂ := hiota
          subst hc
          exact Sum.inl.inj (hsub.2 _ _ _ hY1 hY2)
        | inr q₂ =>
          have hc : c₁ = p := hiota
          subst hc
          have hYq2 := hinr_to_p hY2
          exact absurd (hsub.2 _ _ _ hY1 hYq2) Sum.inl_ne_inr
      | inr q₁ =>
        cases b₂ with
        | inl c₂ =>
          have hc : p = c₂ := hiota
          subst hc
          have hYq1 := hinr_to_p hY1
          exact absurd (hsub.2 _ _ _ hYq1 hY2) Sum.inr_ne_inl
        | inr q₂ =>
          have hYq1 := hinr_to_p hY1
          have hYq2 := hinr_to_p hY2
          have hqeq : q₁ = q₂ := Sum.inr.inj (hsub.2 _ _ _ hYq1 hYq2)
          subst hqeq
          exact Sum.inl.inj (hsub.2 _ _ _ hY1 hY2)
  let X' : Equiv.Perm N := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hX'_coe : (X' : N → N) = f := by
    ext a
    rfl
  have hout : s.IsOutput p XR X' := by
    simpa [hX'_coe] using hout_f
  have halloc : H'.IsAllocation X' := by
    intro a
    by_cases ha : a ∈ s.RN
    · have hX'a : X' a = (XR ⟨a, ha⟩).1 := hout.1 a ha
      rw [hX'a]
      exact hXR.1 ⟨a, ha⟩
    · obtain ⟨b, hYa⟩ := hY_exists a ha
      have hX'a : X' a = tildeIota p b := hout.2 a b ha hYa
      rw [hX'a]
      have hacc_b : tildeAcc H' p Q (.inl a) b :=
        acceptable_imp_tildeAcc H' p X Q hQ.2 (hsub.1 _ _ hYa).2.2
      exact tildeAcc_inl_imp_H'_acc H H' p X hX hH Q hQ.2 hacc_b
  have hno_cross : ∀ u v : N, u ∉ s.RN → H'.lt u (X' u) v → v ∉ s.RN := by
    intro u v hu huv hv
    have hcl := lemma_3_claim H H' p X hX hH Q hQ s hs hT XR X' hout u v hu huv
    obtain ⟨hnot_qp, c, hYu, hlt⟩ := hcl
    have hacc_H'v : H'.Acceptable u v := by
      intro hvu
      exact halloc u ((H'.isStrictOrder u).trans (X' u) v u huv hvu)
    have hacc_uv : (tildeMarket H' p Q).Acceptable (.inl u) (.inl v) :=
      tildeAcc_inl_inl_imp_acceptable H' p Q ⟨hacc_H'v, hnot_qp⟩
    exact lemma_2 H H' p X hX hH Q hQ s hs hT ⟨.inl u, .inl v, c, hacc_uv, hu, hv, hYu, hlt⟩
  refine ⟨X', hout, halloc, ?_⟩
  intro a hcyc
  by_cases ha : a ∈ s.RN
  · have hlift_R : ∀ {x y : N},
        Relation.TransGen (fun u v => H'.lt u (X' u) v) x y →
        ∀ hy : y ∈ s.RN, ∃ hx : x ∈ s.RN,
          Relation.TransGen (fun u v : s.RN => (H'.restrict s.RN).lt u (XR u) v) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hpath
      induction hpath with
      | single hxy =>
        rename_i w
        intro hy
        have hx : x ∈ s.RN := by
          by_contra hx'
          exact hno_cross x w hx' hxy hy
        refine ⟨hx, Relation.TransGen.single ?_⟩
        show H'.lt x (XR ⟨x, hx⟩).1 w
        rw [← hout.1 x hx]
        exact hxy
      | tail hxz hzy ih =>
        rename_i z w
        intro hy
        have hz : z ∈ s.RN := by
          by_contra hz'
          exact hno_cross z w hz' hzy hy
        obtain ⟨hx, hpath_xz⟩ := ih hz
        refine ⟨hx, Relation.TransGen.tail hpath_xz ?_⟩
        show H'.lt z (XR ⟨z, hz⟩).1 w
        rw [← hout.1 z hz]
        exact hzy
    obtain ⟨_, hcycR⟩ := hlift_R hcyc ha
    exact hXR.2 ⟨a, ha⟩ hcycR
  · have hlift_N : ∀ {x y : N},
        Relation.TransGen (fun u v => H'.lt u (X' u) v) x y →
        x ∉ s.RN →
        y ∉ s.RN ∧ Relation.TransGen (s.Aug H' p) (.inl x) (.inl y) := by
      intro x y hpath
      induction hpath with
      | single hxy =>
        rename_i w
        intro hx
        have hy : w ∉ s.RN := hno_cross x w hx hxy
        have hcl := lemma_3_claim H H' p X hX hH Q hQ s hs hT XR X' hout x w hx hxy
        obtain ⟨hnot_qp, c, hYx, hlt⟩ := hcl
        have hacc_H'y : H'.Acceptable x w := by
          intro hyx
          exact halloc x ((H'.isStrictOrder x).trans (X' x) w x hxy hyx)
        have hacc_xy : (tildeMarket H' p Q).Acceptable (.inl x) (.inl w) :=
          tildeAcc_inl_inl_imp_acceptable H' p Q ⟨hacc_H'y, hnot_qp⟩
        exact ⟨hy, Relation.TransGen.single ⟨hx, hy, hacc_xy, Or.inr ⟨c, hYx, hlt⟩⟩⟩
      | tail hxz hzy ih =>
        rename_i z w
        intro hx
        obtain ⟨hz, hpath_xz⟩ := ih hx
        have hy : w ∉ s.RN := hno_cross z w hz hzy
        have hcl := lemma_3_claim H H' p X hX hH Q hQ s hs hT XR X' hout z w hz hzy
        obtain ⟨hnot_qp, c, hYz, hlt⟩ := hcl
        have hacc_H'y : H'.Acceptable z w := by
          intro hyz
          exact halloc z ((H'.isStrictOrder z).trans (X' z) w z hzy hyz)
        have hacc_zy : (tildeMarket H' p Q).Acceptable (.inl z) (.inl w) :=
          tildeAcc_inl_inl_imp_acceptable H' p Q ⟨hacc_H'y, hnot_qp⟩
        exact ⟨hy, Relation.TransGen.tail hpath_xz ⟨hz, hy, hacc_zy, Or.inr ⟨c, hYz, hlt⟩⟩⟩
    have hcycY := (hlift_N hcyc ha).2
    exact lemma_1 H H' p X hX hH Q hQ s hs (.inl a) hcycY
