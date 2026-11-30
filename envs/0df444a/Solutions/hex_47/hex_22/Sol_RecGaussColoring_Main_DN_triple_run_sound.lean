-- Prove2me | solution 1 for RecGaussColoring.Main.DN.triple_run_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:29:01.67113+00:00
-- url     : https://prove2.me/submissions/d32e02ec-b2db-4e71-b857-e5bd000a9d2b

import Theorems.hex_23.hex_0d.Thm_RecGaussColoring_Main_DN_mc_test_spec
import Theorems.hex_9e.hex_5a.Thm_RecGaussColoring_Main_DN_coc_spec

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN.DN2T

open RecGaussColoring.Main RecGaussColoring.Main.DN

section
variable {I : Graph3} (P : Prm) (r0 : Fin I.n) (S T : Finset (Fin I.n))

theorem step_prog {X Y : Finset (Fin I.n)} {out : List ℤ}
    (h : cocStep I P r0 S T X Y = CCStep.done (CCRes.prog out)) :
    ∃ W, mcTest I P W = MCRes.prog out := by
  unfold cocStep at h
  by_cases hS : S ⊆ X
  · rw [if_pos hS] at h; simp at h
  · rw [if_neg hS] at h
    split at h
    · split at h
      · rename_i hm; simp only [CCStep.done.injEq, CCRes.prog.injEq] at h; subst h; exact ⟨_, hm⟩
      · simp at h
      · simp at h
    · split at h
      · split at h
        · rename_i hm; simp only [CCStep.done.injEq, CCRes.prog.injEq] at h; subst h; exact ⟨_, hm⟩
        · simp at h
        · simp at h
      · simp at h

theorem loop_prog : ∀ f X Y out, cocLoop I P r0 S T f X Y = CCRes.prog out →
    ∃ W, mcTest I P W = MCRes.prog out := by
  intro f
  induction f with
  | zero => intro X Y out h; simp [cocLoop] at h
  | succ f ih =>
    intro X Y out h
    unfold cocLoop at h
    split at h
    · rename_i r hr; subst h; exact step_prog P r0 S T hr
    · exact ih _ _ _ h

theorem coc_prog {t : Fin I.n} {out : List ℤ} (h : cutOrColor I P r0 S T t = CCRes.prog out) :
    IsProgress 1 (P.kk I.n : ℝ) I out := by
  obtain ⟨W, hW⟩ := loop_prog P r0 S T _ _ _ _ h
  exact (mc_test_spec P I W).1 out hW

theorem scanU_none : ∀ l : List (Fin I.n), scanU I P r0 S T l = none →
    ∀ t ∈ l, cutOrColor I P r0 S T t = CCRes.mono := by
  intro l
  induction l with
  | nil => intro _ t ht; simp at ht
  | cons a l ih =>
    intro h t ht
    unfold scanU at h
    split at h
    · rename_i hm
      rw [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hm
      · exact ih h t ht
    · simp at h

theorem scanU_some : ∀ (l : List (Fin I.n)) (r : CCRes I), scanU I P r0 S T l = some r →
    ∃ t ∈ l, cutOrColor I P r0 S T t = r := by
  intro l
  induction l with
  | nil => intro r h; simp [scanU] at h
  | cons a l ih =>
    intro r h
    unfold scanU at h
    split at h
    · obtain ⟨t, ht, hc⟩ := ih r h
      exact ⟨t, List.mem_cons_of_mem _ ht, hc⟩
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨a, List.mem_cons_self, rfl⟩

end

theorem decodes_encSet (I : Graph3) (A : Finset (Fin I.n)) : DecodesSet I (encSet I A) A := by
  refine ⟨by simp [encSet], ?_⟩
  intro i
  simp [encSet, List.getD_eq_getElem?_getD]

theorem monoPair_prog (P : Prm) (I : Graph3) (S : Finset (Fin I.n)) (h2 : 2 ≤ S.card)
    (hS : ∀ color : Fin I.n → Fin 3, (∀ i j, I.G.Adj i j → color i ≠ color j) →
      ∀ x ∈ S, ∀ y ∈ S, color x = color y) :
    IsProgress 1 (P.kk I.n : ℝ) I (monoPair I S) := by
  unfold monoPair
  have hnd : ((List.finRange I.n).filter (fun x => decide (x ∈ S))).Nodup :=
    (List.nodup_finRange I.n).filter _
  have hmem : ∀ x, x ∈ (List.finRange I.n).filter (fun x => decide (x ∈ S)) ↔ x ∈ S := by
    intro x; simp
  have hlen : ((List.finRange I.n).filter (fun x => decide (x ∈ S))).length = S.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x; simp
  generalize hL : (List.finRange I.n).filter (fun x => decide (x ∈ S)) = L at hnd hmem hlen
  match L, hnd, hmem, hlen with
  | [], _, _, hlen => simp at hlen; omega
  | [_], _, _, hlen => simp at hlen; omega
  | u :: v :: _, hnd, hmem, _ =>
    right; right
    refine ⟨u, v, rfl, ?_, ?_⟩
    · intro huv
      rw [List.nodup_cons] at hnd
      exact hnd.1 (by rw [huv]; exact List.mem_cons_self)
    · intro color hcol
      exact hS color hcol u ((hmem u).1 List.mem_cons_self) v
        ((hmem v).1 (List.mem_cons_of_mem _ List.mem_cons_self))

theorem mono_case (P : Prm) (I : Graph3) (r0 : Fin I.n) (δ : ℚ) (S T : Finset (Fin I.n))
    (hS : S ⊆ nb I r0) (h1 : ¬ S.card ≤ 1)
    (hmulti : mcTest I P (highDeg I δ S T) = MCRes.multi)
    (hscan : scanU I P r0 S T ((List.finRange I.n).filter fun x => decide (x ∈ highDeg I δ S T)) = none) :
    IsProgress 1 (P.kk I.n : ℝ) I (monoPair I S) := by
  have MC := mc_test_spec P I
  apply monoPair_prog
  · omega
  · intro color hcol x hx y hy
    obtain ⟨a, ha, b, hb, hab⟩ := (MC _).2.1 hmulti color hcol
    have : ∃ t ∈ highDeg I δ S T, color t ≠ color r0 := by
      by_cases hc : color a = color r0
      · exact ⟨b, hb, fun hb' => hab (hc.trans hb'.symm)⟩
      · exact ⟨a, ha, hc⟩
    obtain ⟨t, ht, htc⟩ := this
    have hmono := scanU_none P r0 S T _ hscan t (by simp [ht])
    exact (coc_spec P I r0 S T t).1 hS hmono color hcol htc x hx y hy

theorem innerStep_prog (P : Prm) (I : Graph3) (r0 : Fin I.n) (δ : ℚ) (S T : Finset (Fin I.n))
    {out : List ℤ} (h : innerStep I P r0 δ S T = InStep.done (InRes.prog out)) :
    IsProgress 1 (P.kk I.n : ℝ) I out := by
  have MC := mc_test_spec P I
  unfold innerStep at h
  split_ifs at h
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals first
    | (simp at h; done)
    | (split_ifs at h <;> simp at h; done)
    | (simp only [InStep.done.injEq, InRes.prog.injEq] at h; subst h
       exact (MC _).1 _ (by assumption))
    | (simp only [InStep.done.injEq, InRes.prog.injEq] at h; subst h
       exact mono_case P I r0 δ S T (by assumption) (by assumption) (by assumption) (by assumption))
    | (simp only [InStep.done.injEq, InRes.prog.injEq] at h; subst h
       obtain ⟨t, _, hc⟩ := scanU_some P r0 S T _ _ (by assumption)
       exact coc_prog P r0 S T hc)

theorem innerLoop_prog (P : Prm) (I : Graph3) (r0 : Fin I.n) (δ : ℚ) :
    ∀ f (S T : Finset (Fin I.n)) out, innerLoop I P r0 δ f S T = InRes.prog out →
      IsProgress 1 (P.kk I.n : ℝ) I out := by
  intro f
  induction f with
  | zero => intro S T out h; simp [innerLoop] at h
  | succ f ih =>
    intro S T out h
    unfold innerLoop at h
    split at h
    · rename_i r hr; subst h; exact innerStep_prog P I r0 δ S T hr
    · exact ih _ _ _ h

theorem rounds_prog (P : Prm) (I : Graph3) (r0 : Fin I.n) :
    ∀ R (S T : Finset (Fin I.n)) δ out, rounds I P r0 R S T δ = some out →
      IsProgress 1 (P.kk I.n : ℝ) I out := by
  intro R
  induction R with
  | zero => intro S T δ out h; simp [rounds] at h
  | succ R ih =>
    intro S T δ out h
    unfold rounds at h
    split at h
    · rename_i out' hr
      simp only [Option.some.injEq] at h
      subst h
      unfold roundStep at hr
      split at hr
      · rename_i o hi
        simp only [RStep.prog.injEq] at hr
        subst hr
        exact innerLoop_prog P I r0 δ _ _ _ _ hi
      · simp at hr
      · simp at hr
    · simp at h
    · exact ih _ _ _ _ h

theorem triple_run_sound' (P : Prm) (I : Graph3) (v : Fin I.n) (i j : ℕ) (out : List ℤ)
    (h : tripleRun I P v i j = some out) : IsProgress 1 (P.kk I.n : ℝ) I out := by
  unfold tripleRun at h
  split_ifs at h with hA
  · simp only [Option.some.injEq] at h
    subst h
    left
    refine ⟨_, rfl, _, decodes_encSet I _, hA.1, ?_⟩
    have := hA.2
    rw [one_mul]
    exact_mod_cast this
  · exact rounds_prog P I v _ _ _ _ _ h

end RecGaussColoring.Main.DN.DN2T

open RecGaussColoring.Main RecGaussColoring.Main.DN in
theorem solution (P : Prm) (I : Graph3) (v : Fin I.n) (i j : ℕ) (out : List ℤ)
    (h : tripleRun I P v i j = some out) : IsProgress 1 (P.kk I.n : ℝ) I out :=
  RecGaussColoring.Main.DN.DN2T.triple_run_sound' P I v i j out h
