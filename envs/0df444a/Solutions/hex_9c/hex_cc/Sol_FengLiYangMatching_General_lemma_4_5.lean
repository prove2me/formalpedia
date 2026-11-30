-- Prove2me | solution 1 for FengLiYangMatching.General.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-17T20:06:14.222748+00:00
-- url     : https://prove2.me/submissions/672752fc-ffe4-443d-a0fa-175fe412747f

import Definitions.hex_a9.hex_c3.Def_FengLiYangMatching_General_Process
import Definitions.hex_73.hex_58.Def_FengLiYangMatching_General_Local
import Mathlib
open MeasureTheory Finset
namespace FengLiYangMatching.General
noncomputable section

lemma actual_step_mono {n : ℕ} (a b : ℝ) (S : State n) (e : Edge n) (t : ℝ) (coin : Bool) :
    S.actual ⊆ (step a b S e t coin).actual := by
  classical
  unfold step
  split_ifs <;> simp_all

lemma fold_actual_mono {n : ℕ} (a b : ℝ) (l : List (Edge n × ℝ × Bool)) (S : State n) :
    S.actual ⊆ (l.foldl (fun S o => step a b S o.1 o.2.1 o.2.2) S).actual := by
  induction l generalizing S with
  | nil => exact Subset.rfl
  | cons o l ih => exact (actual_step_mono a b S o.1 o.2.1 o.2.2).trans (ih _)

lemma run_append {n : ℕ} (a b : ℝ) (l k : List (Edge n × ℝ × Bool)) :
    run a b (l ++ k) = k.foldl (fun S o => step a b S o.1 o.2.1 o.2.2) (run a b l) := by
  simp [run, List.foldl_append]

lemma run_take_mono {n : ℕ} (a b : ℝ) (l : List (Edge n × ℝ × Bool)) (j k : ℕ) (hjk : j ≤ k) :
    (run a b (l.take j)).actual ⊆ (run a b (l.take k)).actual := by
  have h : l.take k = l.take j ++ (l.take k).drop j := by
    calc
      l.take k = (l.take k).take j ++ (l.take k).drop j := (List.take_append_drop j (l.take k)).symm
      _ = l.take j ++ (l.take k).drop j := by rw [List.take_take, min_eq_left hjk]
  rw [h, run_append]
  exact fold_actual_mono _ _ _ _

lemma step_actual_seen {n : ℕ} (a b : ℝ) (S : State n) (e : Edge n) (t : ℝ) (c : Bool) :
    (step a b S e t c).actual ⊆ insert e S.actual := by
  classical
  unfold step
  split_ifs <;> simp_all

lemma run_seen_aux {n : ℕ} (a b : ℝ) (S : State n) (l : List (Edge n × ℝ × Bool)) :
    (l.foldl (fun S o => step a b S o.1 o.2.1 o.2.2) S).actual ⊆ S.actual ∪ (l.map Prod.fst).toFinset := by
  classical
  induction l generalizing S with
  | nil => simp
  | cons o l ih =>
    exact (ih _).trans (by
      intro e he
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at *
      rcases he with he | he
      · have := step_actual_seen a b S o.1 o.2.1 o.2.2 he
        simp only [Finset.mem_insert] at this
        tauto
      · tauto)

lemma run_seen {n : ℕ} (a b : ℝ) (l : List (Edge n × ℝ × Bool)) :
    (run a b l).actual ⊆ (l.map Prod.fst).toFinset := by
  simpa [run, initial] using run_seen_aux a b (initial n) l

lemma covered_mono {n : ℕ} {F H : EdgeSet n} (h : F ⊆ H) : covered F ⊆ covered H := by
  classical
  intro v hv
  simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with ⟨e,he,hv⟩
  exact ⟨e,h he,hv⟩

lemma free_of_subset {n : ℕ} {F H : EdgeSet n} {e : Edge n} (h : F ⊆ H) (hf : free H e) : free F e := by
  intro v hv hm
  exact hf v hv (covered_mono h hm)

lemma matching_insert {n : ℕ} {F : EdgeSet n} {e : Edge n} (hF : IsMatching F)
    (he : ¬ e.IsDiag) (hf : free F e) : IsMatching (insert e F) := by
  classical
  constructor
  · intro f h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact he
    · exact hF.1 f h
  · intro f hfs g hgs hfg v hv hvg
    rcases Finset.mem_insert.mp hfs with rfl | hfF
    · rcases Finset.mem_insert.mp hgs with rfl | hgF
      · exact hfg rfl
      · exact hf v hv (by simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨g,hgF,hvg⟩)
    · rcases Finset.mem_insert.mp hgs with rfl | hgF
      · exact hf v hvg (by simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨f,hfF,hv⟩)
      · exact hF.2 f hfF g hgF hfg v hv hvg

lemma step_subset_shadow {n : ℕ} (a b : ℝ) (S : State n) (e : Edge n) (t : ℝ) (c : Bool)
    (ht : t < b) (hS : S.actual ⊆ S.shadow) :
    (step a b S e t c).actual ⊆ (step a b S e t c).shadow := by
  classical
  unfold step
  split_ifs <;> simp_all [Finset.insert_subset_insert]
  exact hS.trans (Finset.subset_insert _ _)

lemma step_matching {n : ℕ} (a b : ℝ) (hab : a ≤ b) (S : State n)
    (e : Edge n) (t : ℝ) (c : Bool)
    (hS : IsMatching S.actual) (he : ¬ e.IsDiag) (hsub : t < b → S.actual ⊆ S.shadow) :
    IsMatching (step a b S e t c).actual := by
  classical
  unfold step
  split_ifs
  all_goals first
    | exact hS
    | apply matching_insert hS he
      first
      | exact free_of_subset (hsub (by linarith)) (by assumption)
      | exact (by aesop)

lemma safe_fold {n : ℕ} (a b : ℝ) (hab : a ≤ b) (l : List (Edge n × ℝ × Bool))
    (hl : (l.map (fun o => o.2.1)).Pairwise (· ≤ ·))
    (he : ∀ o ∈ l, ¬ o.1.IsDiag) (S : State n) (hS : IsMatching S.actual)
    (hsub : (∃ o ∈ l, o.2.1 < b) → S.actual ⊆ S.shadow) :
    IsMatching (l.foldl (fun S o => step a b S o.1 o.2.1 o.2.2) S).actual := by
  induction l generalizing S with
  | nil => exact hS
  | cons o l ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hl
    apply ih hl.2 (fun x hx => he x (List.mem_cons_of_mem _ hx))
    · exact step_matching a b hab S o.1 o.2.1 o.2.2 hS (he o (by simp))
        (fun ht => hsub ⟨o,by simp,ht⟩)
    · rintro ⟨x,hx,hxb⟩
      have ht : o.2.1 < b := lt_of_le_of_lt (hl.1 x hx) hxb
      exact step_subset_shadow a b S o.1 o.2.1 o.2.2 ht (hsub ⟨o,by simp,ht⟩)

lemma run_matching {n : ℕ} (a b : ℝ) (hab : a ≤ b) (l : List (Edge n × ℝ × Bool))
    (hl : (l.map (fun o => o.2.1)).Pairwise (· ≤ ·))
    (he : ∀ o ∈ l, ¬ o.1.IsDiag) : IsMatching (run a b l).actual := by
  apply safe_fold a b hab l hl he (initial n)
  · simp [IsMatching,initial]
  · simp [initial]

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma covered_insert {n : ℕ} (A : EdgeSet n) (e : Edge n) :
    covered (insert e A) = covered A ∪ e.toFinset := by
  ext v
  simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_union, Sym2.mem_toFinset]
  aesop

lemma free_insert_iff {n : ℕ} (A : EdgeSet n) (e f : Edge n) :
    free (insert f A) e ↔ free A e ∧ ∀ v, v ∈ e → v ∉ f := by
  simp only [free, covered_insert, Finset.mem_union, Sym2.mem_toFinset, not_or]
  aesop

lemma matching_meeting_bound {n : ℕ} (M : EdgeSet n) (hM : IsMatching M) (f : Edge n)
    (S : EdgeSet n) (hSM : S ⊆ M) (hS : ∀ e ∈ S, ∃ v, v ∈ e ∧ v ∈ f) :
    S.card ≤ 2 := by
  choose vert hvert using fun e : S => hS e.val e.property
  let v : S → f.toFinset := fun e => ⟨vert e, Sym2.mem_toFinset.mpr (hvert e).2⟩
  have hinj : Function.Injective v := by
    intro e g heg
    apply Subtype.ext
    by_contra hne
    exact hM.2 e.val (hSM e.property) g.val (hSM g.property) hne (vert e)
      (hvert e).1 (by have heq := congrArg Subtype.val heg; change vert e = vert g at heq; exact heq.symm ▸ (hvert g).1)
  have hh : S.card ≤ f.toFinset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective v hinj
  exact hh.trans (by rw [Sym2.card_toFinset]; split_ifs <;> omega)

lemma unmatched_step_bound {n : ℕ} (M : EdgeSet n) (hM : IsMatching M) (A : EdgeSet n) (f : Edge n) :
    (M.filter (free A)).card + (if f ∈ M then 1 else 0) ≤
      (M.filter (free (insert f A))).card + 2 := by
  let X := M.filter (free A)
  let Y := M.filter (free (insert f A))
  have hYX : Y ⊆ X := by
    intro e he
    obtain ⟨he,hfree⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he,(free_insert_iff A e f).mp hfree |>.1⟩
  let S := X \ Y
  have hSM : S ⊆ M := (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  have hS : ∀ e ∈ S, ∃ v, v ∈ e ∧ v ∈ f := by
    intro e he
    obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp he
    have hx' := Finset.mem_filter.mp hx
    have hnot : ¬ free (insert f A) e := by
      intro hh; exact hy (Finset.mem_filter.mpr ⟨hx'.1,hh⟩)
    rw [free_insert_iff] at hnot
    push_neg at hnot
    exact hnot hx'.2
  have hcard : X.card = Y.card + S.card := by
    have : S.card + Y.card = X.card := Finset.card_sdiff_add_card_eq_card hYX
    omega
  by_cases hf : f ∈ M
  · have hsub : S ⊆ {f} := by
      intro e he
      have heM := hSM he
      obtain ⟨v,hve,hvf⟩ := hS e he
      by_cases heq : e = f
      · simp [heq]
      · exact False.elim (hM.2 e heM f hf heq v hve hvf)
    have hs1 : S.card ≤ 1 := by simpa using Finset.card_le_card hsub
    simp only [hf,↓reduceIte]
    change X.card + 1 ≤ Y.card + 2
    omega
  · have hs2 := matching_meeting_bound M hM f S hSM hS
    simp only [hf,↓reduceIte,add_zero]
    change X.card ≤ Y.card + 2
    omega

lemma unmatched_extension_bound {n : ℕ} (M : EdgeSet n) (hM : IsMatching M) (A F : EdgeSet n) :
    (M.filter (free A)).card + (M ∩ F).card ≤
      (M.filter (free (A ∪ F))).card + 2*F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert f F hf ih =>
    have hstep := unmatched_step_bound M hM (A ∪ F) f
    have hu : A ∪ insert f F = insert f (A ∪ F) := by ext e; simp
    rw [hu, Finset.card_insert_of_notMem hf]
    by_cases hfM : f ∈ M
    · have hnot : f ∉ M ∩ F := by simp [hf]
      have hi : M ∩ insert f F = insert f (M ∩ F) := by ext e; simp [hfM]
      rw [hi,Finset.card_insert_of_notMem hnot]
      simp only [hfM,↓reduceIte] at hstep
      omega
    · have hi : M ∩ insert f F = M ∩ F := by ext e; simp; aesop
      rw [hi]
      simp only [hfM,↓reduceIte,add_zero] at hstep
      omega

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

/-- Covered vertices of a greedy state either agree, or differ by the new vertex and
one moving endpoint. The moving endpoint can be present on either side. -/
def CoverCoupling {n : ℕ} (z : Fin n) (C D : Finset (Fin n)) : Prop :=
  C = D ∨ ∃ u, (C = insert z (insert u D) ∧ u ∉ D) ∨ (C = insert z (D.erase u) ∧ u ∈ D)

lemma cover_coupling_step {n : ℕ} (z x y : Fin n) (hxy : x ≠ y)
    (C D : Finset (Fin n)) (hz : z ∉ D) (h : CoverCoupling z C D) :
    CoverCoupling z (if x ∉ C ∧ y ∉ C then insert x (insert y C) else C)
      (if z ≠ x ∧ z ≠ y ∧ x ∉ D ∧ y ∉ D then insert x (insert y D) else D) := by
  rcases h with hCD | ⟨u,(⟨rfl,hu⟩ | ⟨rfl,hu⟩)⟩
  · subst C
    by_cases hf : x ∉ D ∧ y ∉ D
    · rw [if_pos hf]
      by_cases hzx : z = x
      · subst x
        simp only [ne_self_iff_false,false_and,↓reduceIte]
        right
        exact ⟨y,Or.inl ⟨rfl,hf.2⟩⟩
      · by_cases hzy : z = y
        · subst y
          simp only [ne_self_iff_false,false_and,and_false,↓reduceIte]
          right
          refine ⟨x,Or.inl ⟨?_,hf.1⟩⟩
          ext v; simp only [Finset.mem_insert]; tauto
        · rw [if_pos ⟨hzx,hzy,hf⟩]
          exact Or.inl rfl
    · have hn : ¬ (z ≠ x ∧ z ≠ y ∧ x ∉ D ∧ y ∉ D) := fun hh => hf hh.2.2
      rw [if_neg hf,if_neg hn]
      exact Or.inl rfl
  · by_cases hf : x ∉ insert z (insert u D) ∧ y ∉ insert z (insert u D)
    · have hx : x ≠ z ∧ x ≠ u ∧ x ∉ D := by simpa only [Finset.mem_insert,not_or] using hf.1
      have hy : y ≠ z ∧ y ≠ u ∧ y ∉ D := by simpa only [Finset.mem_insert,not_or] using hf.2
      have hg : z ≠ x ∧ z ≠ y ∧ x ∉ D ∧ y ∉ D := ⟨hx.1.symm,hy.1.symm,hx.2.2,hy.2.2⟩
      rw [if_pos hf,if_pos hg]
      right
      refine ⟨u,Or.inl ⟨?_,?_⟩⟩
      · ext v; simp only [Finset.mem_insert]; tauto
      · simp only [Finset.mem_insert,not_or]
        exact ⟨hx.2.1.symm,hy.2.1.symm,hu⟩
    · by_cases hg : z ≠ x ∧ z ≠ y ∧ x ∉ D ∧ y ∉ D
      · rw [if_neg hf,if_pos hg]
        have hxu : x = u ∨ y = u := by
          by_contra hn
          push_neg at hn
          apply hf
          simp only [Finset.mem_insert,not_or]
          exact ⟨⟨hg.1.symm,hn.1,hg.2.2.1⟩,⟨hg.2.1.symm,hn.2,hg.2.2.2⟩⟩
        rcases hxu with rfl | rfl
        · right
          refine ⟨y,Or.inr ⟨?_,by simp⟩⟩
          ext v
          simp only [Finset.mem_insert,Finset.mem_erase]
          grind
        · right
          refine ⟨x,Or.inr ⟨?_,by simp⟩⟩
          ext v
          simp only [Finset.mem_insert,Finset.mem_erase]
          grind
      · rw [if_neg hf,if_neg hg]
        exact Or.inr ⟨u,Or.inl ⟨rfl,hu⟩⟩
  · by_cases hf : x ∉ insert z (D.erase u) ∧ y ∉ insert z (D.erase u)
    · by_cases hg : z ≠ x ∧ z ≠ y ∧ x ∉ D ∧ y ∉ D
      · rw [if_pos hf,if_pos hg]
        right
        refine ⟨u,Or.inr ⟨?_,by simp [hu]⟩⟩
        ext v
        simp only [Finset.mem_insert,Finset.mem_erase]
        grind
      · rw [if_pos hf,if_neg hg]
        have hxz : x ≠ z := fun hh => hf.1 (by simp [hh])
        have hyz : y ≠ z := fun hh => hf.2 (by simp [hh])
        have hxu : x = u ∨ y = u := by
          by_contra hn
          push_neg at hn
          apply hg
          refine ⟨hxz.symm,hyz.symm,?_,?_⟩
          · intro hxD
            exact hf.1 (by simp [hxD,hn.1])
          · intro hyD
            exact hf.2 (by simp [hyD,hn.2])
        rcases hxu with rfl | rfl
        · right
          refine ⟨y,Or.inl ⟨?_,?_⟩⟩
          · ext v; simp only [Finset.mem_insert,Finset.mem_erase]; grind
          · intro hyD
            exact hf.2 (by simp [hyD,hxy.symm])
        · right
          refine ⟨x,Or.inl ⟨?_,?_⟩⟩
          · ext v; simp only [Finset.mem_insert,Finset.mem_erase]; grind
          · intro hxD
            exact hf.1 (by simp [hxD,hxy])
    · have hn : ¬ (z ≠ x ∧ z ≠ y ∧ x ∉ D ∧ y ∉ D) := by
        intro hg
        apply hf
        constructor
        · simp only [Finset.mem_insert,Finset.mem_erase,not_or,not_and]
          exact ⟨hg.1.symm,fun _ => hg.2.2.1⟩
        · simp only [Finset.mem_insert,Finset.mem_erase,not_or,not_and]
          exact ⟨hg.2.1.symm,fun _ => hg.2.2.2⟩
      rw [if_neg hf,if_neg hn]
      exact Or.inr ⟨u,Or.inr ⟨rfl,hu⟩⟩

lemma covered_greedy_pair {n : ℕ} (F : EdgeSet n) (x y : Fin n) :
    covered (if free F s(x,y) then insert s(x,y) F else F) =
      if x ∉ covered F ∧ y ∉ covered F then insert x (insert y (covered F)) else covered F := by
  have hf : free F s(x,y) ↔ x ∉ covered F ∧ y ∉ covered F := by
    simp only [free,Sym2.mem_iff]
    aesop
  by_cases h : free F s(x,y)
  · rw [if_pos h,if_pos (hf.mp h),covered_insert,Sym2.toFinset_mk_eq]
    ext v; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
  · rw [if_neg h,if_neg (fun hh => h (hf.mpr hh))]

lemma covered_deleted_pair {n : ℕ} (F : EdgeSet n) (z x y : Fin n) :
    covered (if z ∉ s(x,y) then (if free F s(x,y) then insert s(x,y) F else F) else F) =
      if z ≠ x ∧ z ≠ y ∧ x ∉ covered F ∧ y ∉ covered F then insert x (insert y (covered F)) else covered F := by
  by_cases hz : z ∉ s(x,y)
  · rw [if_pos hz,covered_greedy_pair]
    have hzx : z ≠ x ∧ z ≠ y := by simpa only [Sym2.mem_iff,not_or] using hz
    simp [hzx.1,hzx.2]
  · rw [if_neg hz]
    have hn : ¬ (z ≠ x ∧ z ≠ y ∧ x ∉ covered F ∧ y ∉ covered F) := by
      intro hh
      exact hz (by simpa only [Sym2.mem_iff,not_or] using And.intro hh.1 hh.2.1)
    rw [if_neg hn]

lemma greedy_fold_coupling {n : ℕ} (z : Fin n) (l : List (Edge n))
    (hl : ∀ e ∈ l, ¬ e.IsDiag) (F H : EdgeSet n) (hz : z ∉ covered H)
    (hc : CoverCoupling z (covered F) (covered H)) :
    CoverCoupling z
      (covered (l.foldl (fun F e => if free F e then insert e F else F) F))
      (covered ((l.filter (fun e => z ∉ e)).foldl (fun H e => if free H e then insert e H else H) H)) := by
  induction l generalizing F H with
  | nil => exact hc
  | cons e l ih =>
    let F' := if free F e then insert e F else F
    let H' := if z ∉ e then (if free H e then insert e H else H) else H
    have hz' : z ∉ covered H' := by
      dsimp only [H']
      by_cases hze : z ∉ e
      · rw [if_pos hze]
        by_cases hfree : free H e
        · rw [if_pos hfree,covered_insert]
          simpa only [Finset.mem_union,Sym2.mem_toFinset,not_or] using And.intro hz hze
        · rw [if_neg hfree]; exact hz
      · rw [if_neg hze]; exact hz
    have hc' : CoverCoupling z (covered F') (covered H') := by
      induction e using Sym2.inductionOn with
      | hf x y =>
        have hxy : x ≠ y := by simpa only [Sym2.isDiag_iff_proj_eq] using hl s(x,y) (by simp)
        dsimp [F',H']
        rw [covered_greedy_pair,covered_deleted_pair]
        exact cover_coupling_step z x y hxy (covered F) (covered H) hz hc
    have ht := ih (fun f hf => hl f (List.mem_cons_of_mem _ hf)) F' H' hz' hc'
    by_cases hze : z ∉ e
    · simpa [List.filter_cons,F',H',hze] using ht
    · have hmem : z ∈ e := not_not.mp hze
      simpa [List.filter_cons,F',H',hmem] using ht

lemma greedy_coupling {n : ℕ} (z : Fin n) (l : List (Edge n)) (hl : ∀ e ∈ l, ¬ e.IsDiag) :
    CoverCoupling z (covered (greedy l)) (covered (greedy (l.filter (fun e => z ∉ e)))) := by
  exact greedy_fold_coupling z l hl ∅ ∅ (by simp [covered]) (Or.inl rfl)

end
end FengLiYangMatching.General
open MeasureTheory Finset
open scoped BigOperators
namespace FengLiYangMatching.General
noncomputable section

lemma sort_fiber_measurable {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurableSet {f : Fin m → ℝ | Tuple.sort f = σ} := by
  have heq : {f : Fin m → ℝ | Tuple.sort f = σ} =
      {f | (∀ i j, i ≤ j → f (σ i) ≤ f (σ j)) ∧
        ∀ i j, i < j → f (σ i) = f (σ j) → σ i < σ j} := by
    ext f
    simp only [Set.mem_setOf_eq, eq_comm (a:=Tuple.sort f), Tuple.eq_sort_iff, Monotone, Function.comp_apply]
  rw [heq]
  change MeasurableSet ({f : Fin m → ℝ | ∀ i j, i ≤ j → f (σ i) ≤ f (σ j)} ∩
    {f | ∀ i j, i < j → f (σ i) = f (σ j) → σ i < σ j})
  apply MeasurableSet.inter
  · simp only [Set.setOf_forall, Set.ofPred_forall]
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    apply MeasurableSet.iInter; intro hij
    exact measurableSet_le (show Measurable (fun f : Fin m → ℝ => f (σ i)) from measurable_pi_apply _)
      (show Measurable (fun f : Fin m → ℝ => f (σ j)) from measurable_pi_apply _)
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    apply MeasurableSet.iInter; intro hij
    by_cases hs : σ i < σ j
    · simp only [hs, implies_true, Set.setOf_true, MeasurableSet.univ]
    · simpa only [hs, imp_false, Set.compl_setOf] using
        (measurableSet_eq_fun
          (show Measurable (fun f : Fin m → ℝ => f (σ i)) from measurable_pi_apply _)
          (show Measurable (fun f : Fin m → ℝ => f (σ j)) from measurable_pi_apply _)).compl

instance {n : ℕ} : Fintype (State n) :=
  Fintype.ofInjective (fun S : State n => (S.actual,S.shadow,S.reserved)) (by
    intro S T h; cases S; cases T; cases h; rfl)

instance {n : ℕ} : MeasurableSpace (State n) := ⊤
instance {n : ℕ} : MeasurableSingletonClass (State n) := ⟨fun _ => MeasurableSet.of_discrete⟩

lemma measurable_step {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (a b : ℝ) (e : Edge n)
    {S : Ω → State n} {t : Ω → ℝ} {c : Ω → Bool}
    (hS : Measurable S) (ht : Measurable t) (hc : Measurable c) :
    Measurable (fun w => step a b (S w) e (t w) (c w)) := by
  classical
  let reserve : State n × Bool → State n := fun z =>
    if free z.1.shadow e then
      if z.2 then ⟨z.1.actual, insert e z.1.shadow, z.1.reserved ∪ covered {e}⟩
      else ⟨insert e z.1.actual, insert e z.1.shadow, z.1.reserved⟩
    else z.1
  let retain : State n → State n := fun z =>
    if free z.shadow e then ⟨insert e z.actual, insert e z.shadow, z.reserved⟩ else z
  let recover : State n → State n := fun z =>
    if free z.actual e ∧ ¬ (∀ v, v ∈ e → v ∈ z.reserved) then
      ⟨insert e z.actual, z.shadow, z.reserved⟩ else z
  have h0 := (measurable_of_finite reserve).comp (hS.prodMk hc)
  have h1 := (measurable_of_finite retain).comp hS
  have h2 := (measurable_of_finite recover).comp hS
  exact h0.ite (measurableSet_lt ht measurable_const)
    (h1.ite (measurableSet_lt ht measurable_const) h2)

lemma measurable_fixed_fold {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℝ) (l : List G.edgeSet)
    (S : Sample G → State n) (hS : Measurable S) :
    Measurable (fun w => (l.map (fun e => (e.val,w.1 e,w.2 e))).foldl
      (fun S o => step a b S o.1 o.2.1 o.2.2) (S w)) := by
  induction l generalizing S with
  | nil => exact hS
  | cons e l ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    exact measurable_step a b e.val hS ((measurable_pi_apply e).comp measurable_fst)
      ((measurable_pi_apply e).comp measurable_snd)

lemma measurable_execution {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℝ) :
    Measurable (execution G a b) := by
  classical
  letI : MeasurableSpace (Equiv.Perm (Fin (Fintype.card G.edgeSet))) := ⊤
  letI : MeasurableSingletonClass (Equiv.Perm (Fin (Fintype.card G.edgeSet))) := ⟨fun _ => trivial⟩
  let enum := (Fintype.equivFin G.edgeSet).symm
  have hsort : Measurable (fun t : Times G => Tuple.sort (t ∘ enum)) := by
    apply measurable_to_countable'
    intro σ
    exact (sort_fiber_measurable σ).preimage (measurable_pi_iff.mpr fun i => measurable_pi_apply (enum i))
  let exec : Equiv.Perm (Fin (Fintype.card G.edgeSet)) × Sample G → State n := fun z =>
    run a b ((List.ofFn (z.1.trans enum)).map fun e => (e.val,z.2.1 e,z.2.2 e))
  have hexec : Measurable exec := by
    apply measurable_from_prod_countable_right
    intro σ
    exact measurable_fixed_fold G a b (List.ofFn (σ.trans enum)) (fun _ => initial n) measurable_const
  exact hexec.comp ((hsort.comp measurable_fst).prodMk measurable_id)

lemma measurable_ALG {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℝ) : Measurable (ALG G a b) :=
  (measurable_of_finite (fun S : State n => (S.actual.card : ℝ))).comp (measurable_execution G a b)

lemma integrable_ALG {n : ℕ} (G : SimpleGraph (Fin n)) (a b p : ℝ) :
    Integrable (ALG G a b) (sampleLaw G p) := by
  classical
  haveI : IsFiniteMeasure (arrivalLaw G) := by
    unfold arrivalLaw RandomOrderCRS.arrivalTimeLaw
    infer_instance
  haveI : IsFiniteMeasure (coinLaw G p) := by
    unfold coinLaw RandomOrderCRS.survivalLaw
    infer_instance
  haveI : IsFiniteMeasure (sampleLaw G p) := by unfold sampleLaw; infer_instance
  apply Integrable.of_bound (measurable_ALG G a b).aestronglyMeasurable (Fintype.card (Edge n))
  apply Filter.Eventually.of_forall
  intro w
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold ALG; positivity)]
  change ((execution G a b w).actual.card : ℝ) ≤ _
  exact_mod_cast Finset.card_le_univ (execution G a b w).actual

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma foldl_filter_eq {α β : Type*} (l : List α) (p : α → Bool) (f : β → α → β) (s : β) :
    (l.filter p).foldl f s = l.foldl (fun s e => if p e then f s e else s) s := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    by_cases h : p e
    · simp [h,ih]
    · simp [h,ih]

lemma shadowAt_fold {n : ℕ} (G : SimpleGraph (Fin n)) (t : Times G) (u : ℝ) :
    shadowAt G t u = (orderedEdges G t).foldl (fun F e =>
      if t e < u then (if free F e.val then insert e.val F else F) else F) ∅ := by
  unfold shadowAt greedy
  rw [List.foldl_map,foldl_filter_eq]
  simp only [decide_eq_true_eq]

lemma measurable_shadow_fold {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (G : SimpleGraph (Fin n)) (l : List G.edgeSet) (t : Ω → Times G) (u : Ω → ℝ)
    (ht : Measurable t) (hu : Measurable u) (S : Ω → EdgeSet n) (hS : Measurable S) :
    Measurable (fun w => l.foldl (fun F e =>
      if t w e < u w then (if free F e.val then insert e.val F else F) else F) (S w)) := by
  induction l generalizing S with
  | nil => exact hS
  | cons e l ih =>
    simp only [List.foldl_cons]
    apply ih
    exact ((measurable_of_finite (fun F : EdgeSet n => if free F e.val then insert e.val F else F)).comp hS).ite
      (measurableSet_lt ((measurable_pi_apply e).comp ht) hu) hS

lemma measurable_shadowAt_joint {n : ℕ} (G : SimpleGraph (Fin n)) :
    Measurable (fun z : Times G × ℝ => shadowAt G z.1 z.2) := by
  letI : MeasurableSpace (Equiv.Perm (Fin (Fintype.card G.edgeSet))) := ⊤
  letI : MeasurableSingletonClass (Equiv.Perm (Fin (Fintype.card G.edgeSet))) := ⟨fun _ => trivial⟩
  let enum := (Fintype.equivFin G.edgeSet).symm
  have hsort : Measurable (fun t : Times G => Tuple.sort (t ∘ enum)) := by
    apply measurable_to_countable'
    intro σ
    exact (sort_fiber_measurable σ).preimage (measurable_pi_iff.mpr fun i => measurable_pi_apply (enum i))
  let exec : Equiv.Perm (Fin (Fintype.card G.edgeSet)) × (Times G × ℝ) → EdgeSet n := fun z =>
    (List.ofFn (z.1.trans enum)).foldl (fun F e =>
      if z.2.1 e < z.2.2 then (if free F e.val then insert e.val F else F) else F) ∅
  have hexec : Measurable exec := by
    apply measurable_from_prod_countable_right
    intro σ
    exact measurable_shadow_fold G (List.ofFn (σ.trans enum)) Prod.fst Prod.snd
      measurable_fst measurable_snd (fun _ => ∅) measurable_const
  have hh := hexec.comp ((hsort.comp measurable_fst).prodMk measurable_id)
  change Measurable (fun z : Times G × ℝ => (orderedEdges G z.1).foldl (fun F e =>
      if z.1 e < z.2 then (if free F e.val then insert e.val F else F) else F) ∅) at hh
  simpa only [←shadowAt_fold] using hh

lemma measurable_survival_event {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    MeasurableSet {z : Times G × ℝ | ∀ v ∈ A, v ∉ covered (shadowAt G z.1 z.2)} := by
  have h : MeasurableSet {F : EdgeSet n | ∀ v ∈ A, v ∉ covered F} := MeasurableSet.of_discrete
  exact h.preimage (measurable_shadowAt_joint G)

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma greedy_snoc {n : ℕ} (l : List (Edge n)) (e : Edge n) :
    greedy (l ++ [e]) = if free (greedy l) e then insert e (greedy l) else greedy l := by
  classical
  unfold greedy
  rw [List.foldl_append]
  rfl

lemma greedy_fold_mono {n : ℕ} (l : List (Edge n)) (F : EdgeSet n) :
    F ⊆ l.foldl (fun F e => if free F e then insert e F else F) F := by
  classical
  induction l generalizing F with
  | nil => exact Subset.rfl
  | cons e l ih =>
    simp only [List.foldl_cons]
    exact (show F ⊆ (if free F e then insert e F else F) by split_ifs <;> simp).trans (ih _)

lemma greedy_prefix_mono {n : ℕ} {l k : List (Edge n)} (h : l.IsPrefix k) : greedy l ⊆ greedy k := by
  obtain ⟨r,rfl⟩ := h
  simpa only [greedy,List.foldl_append] using greedy_fold_mono r (greedy l)

lemma filter_lt_prefix {α : Type*} (l : List α) (f : α → ℝ)
    (hl : l.Pairwise (fun x y => f x ≤ f y)) (a b : ℝ) (hab : a ≤ b) :
    (l.filter fun e => f e < a).IsPrefix (l.filter fun e => f e < b) := by
  classical
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hx : f x < a
    · have hxb : f x < b := lt_of_lt_of_le hx hab
      simp only [List.filter_cons, decide_eq_true_eq, hx, hxb, ↓reduceIte]
      obtain ⟨r,hr⟩ := ih hl.2
      exact ⟨r, by simpa only [List.cons_append] using congrArg (List.cons x) hr⟩
    · have hall : (x::l).filter (fun e => f e < a) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact not_lt.mpr (le_trans (not_lt.mp hx) (hl.1 y hy))
      rw [hall]
      exact List.nil_prefix

lemma ordered_monotone {n : ℕ} (G : SimpleGraph (Fin n)) (t : Times G) :
    (orderedEdges G t).Pairwise (fun e f => t e ≤ t f) := by
  classical
  have hm : Monotone (fun i => t (RandomOrderCRS.arrivalOrder G t i)) :=
    Tuple.monotone_sort (t ∘ (Fintype.equivFin G.edgeSet).symm)
  have hh : ((orderedEdges G t).map t).Pairwise (· ≤ ·) := by
    simpa only [orderedEdges,List.map_ofFn,Function.comp_def] using hm.sortedLE_ofFn.pairwise
  exact List.pairwise_map.mp hh

lemma shadowAt_mono {n : ℕ} (G : SimpleGraph (Fin n)) (t : Times G) (a b : ℝ) (hab : a ≤ b) :
    shadowAt G t a ⊆ shadowAt G t b := by
  classical
  apply greedy_prefix_mono
  exact (filter_lt_prefix (orderedEdges G t) t (ordered_monotone G t) a b hab).map Subtype.val

lemma filter_lt_index {α : Type*} (l : List α) (f : α → ℝ)
    (hl : l.Pairwise (fun x y => f x < f y)) (i : ℕ) (hi : i < l.length) :
    (l.filter fun x => f x < f l[i]) = l.take i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero,List.take_zero]
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lt_irrefl _
      · exact not_lt.mpr (le_of_lt (hl.1 y hy))
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have hx : f x < f l[i] := hl.1 _ (List.getElem_mem hi')
      simp only [List.getElem_cons_succ,List.filter_cons,decide_eq_true_eq,hx,↓reduceIte,List.take_succ_cons]
      rw [ih hl.2 i hi']

lemma index_mem_take_iff {α : Type*} (l : List α) (hn : l.Nodup) (i : Fin l.length) (j : ℕ) :
    l[i.val] ∈ l.take j ↔ i.val < j := by
  constructor
  · intro hm
    obtain ⟨k,hk,hke⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_take] at hke
    have hh := hn.getElem_inj_iff.mp hke
    have hkj : k < j := lt_of_lt_of_le hk (List.length_take_le j l)
    omega
  · intro hij
    have hh : i.val < (l.take j).length := by simp only [List.length_take]; omega
    have hm := List.getElem_mem hh
    simpa only [List.getElem_take] using hm

end
end FengLiYangMatching.General
open MeasureTheory Finset
namespace FengLiYangMatching.General
noncomputable section

lemma arrival_probability {n : ℕ} (G : SimpleGraph (Fin n)) : IsProbabilityMeasure (arrivalLaw G) := by
  classical
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
  unfold arrivalLaw RandomOrderCRS.arrivalTimeLaw
  infer_instance

lemma survival_zero {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : survival G A 0 = 1 := by
  classical
  haveI := arrival_probability G
  have hpos : ∀ᵐ t ∂arrivalLaw G, ∀ e, 0 ≤ t e := by
    unfold arrivalLaw RandomOrderCRS.arrivalTimeLaw
    exact ae_all_iff.mpr fun e => Measure.tendsto_eval_ae_ae.eventually
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hx.1)
  unfold survival Measure.real
  have he : ∀ᵐ t ∂arrivalLaw G, (t ∈ {t : Times G | ∀ v ∈ A, v ∉ covered (shadowAt G t 0)}) ↔ t ∈ (Set.univ : Set (Times G)) := by
    filter_upwards [hpos] with t ht
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    have hshadow : shadowAt G t 0 = ∅ := by
      unfold shadowAt
      have : (orderedEdges G t).filter (fun e => t e < 0) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simpa only [decide_eq_true_eq] using not_lt.mpr (ht e)
      rw [this]
      simp [greedy]
    simp [hshadow,covered]
  rw [measure_congr (s := {t : Times G | ∀ v ∈ A, v ∉ covered (shadowAt G t 0)})
    (t := Set.univ) (by
      filter_upwards [he] with t ht
      exact propext ht)]
  simp

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma survival_antitone {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    Antitone (survival G A) := by
  haveI := arrival_probability G
  intro a b hab
  apply measureReal_mono (h₂ := by finiteness)
  intro t ht v hv hcovered
  exact ht v hv (covered_mono (shadowAt_mono G t a b hab) hcovered)

lemma measurable_survival {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    Measurable (survival G A) := (survival_antitone G A).measurable

lemma survival_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (t : ℝ) :
    0 ≤ survival G A t ∧ survival G A t ≤ 1 := by
  haveI := arrival_probability G
  exact ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩

lemma intervalIntegrable_survival {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a b : ℝ) :
    IntervalIntegrable (survival G A) volume a b :=
  (survival_antitone G A).intervalIntegrable

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma mem_orderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) (t : Times G) (e : G.edgeSet) :
    e ∈ orderedEdges G t := by
  exact List.mem_ofFn.mpr ((RandomOrderCRS.arrivalOrder G t).surjective e)

lemma orderedEdges_nodup {n : ℕ} (G : SimpleGraph (Fin n)) (t : Times G) :
    (orderedEdges G t).Nodup :=
  List.nodup_ofFn.mpr (RandomOrderCRS.arrivalOrder G t).injective

lemma prefix_mem {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ) (u : ℝ) (e : Edge n) :
    e ∈ (((orderedEdges G (fun f => T f.val)).filter (fun f => T f.val < u)).map Subtype.val) ↔
      e ∈ G.edgeSet ∧ T e < u := by
  constructor
  · rintro h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact ⟨f.property, (List.mem_filter.mp hf).2 |> of_decide_eq_true⟩
  · rintro ⟨he,ht⟩
    apply List.mem_map.mpr
    exact ⟨⟨e,he⟩, List.mem_filter.mpr ⟨mem_orderedEdges G _ _, by simpa using ht⟩, rfl⟩

lemma prefix_pairwise {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ) (u : ℝ) :
    (((orderedEdges G (fun f => T f.val)).filter (fun f => T f.val < u)).map Subtype.val).Pairwise
      (fun e f => T e ≤ T f) := by
  exact List.pairwise_map.mpr ((ordered_monotone G (fun f => T f.val)).filter _)

lemma shadowAt_eq_of_prefix {n : ℕ} (G H : SimpleGraph (Fin n)) (T : Edge n → ℝ) (u : ℝ)
    (hT : Set.InjOn T (G.edgeSet ∪ H.edgeSet))
    (hp : ∀ e, (e ∈ G.edgeSet ∧ T e < u) ↔ (e ∈ H.edgeSet ∧ T e < u)) :
    shadowAt G (fun e => T e.val) u = shadowAt H (fun e => T e.val) u := by
  unfold shadowAt
  congr 1
  let lG := (((orderedEdges G (fun f => T f.val)).filter (fun f => T f.val < u)).map Subtype.val)
  let lH := (((orderedEdges H (fun f => T f.val)).filter (fun f => T f.val < u)).map Subtype.val)
  have hnodupG : lG.Nodup := ((orderedEdges_nodup G _).filter _).map Subtype.val_injective
  have hnodupH : lH.Nodup := ((orderedEdges_nodup H _).filter _).map Subtype.val_injective
  have hperm : lG.Perm lH := (List.perm_ext_iff_of_nodup hnodupG hnodupH).mpr (by
    intro e
    rw [prefix_mem,prefix_mem]
    exact hp e)
  apply List.Perm.eq_of_pairwise (le := fun e f => T e ≤ T f) ?_
    (prefix_pairwise G T u) (prefix_pairwise H T u) hperm
  intro e f he hf hef hfe
  exact hT (Or.inl ((prefix_mem G T u e).mp he).1)
    (Or.inr ((prefix_mem H T u f).mp hf).1) (le_antisymm hef hfe)

lemma shadowAt_delete_prefix {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ) (e : Edge n)
    (hT : Set.InjOn T G.edgeSet) (u : ℝ) (hu : u ≤ T e) :
    shadowAt G (fun f => T f.val) u = shadowAt (G.deleteEdges {e}) (fun f => T f.val) u := by
  apply shadowAt_eq_of_prefix
  · apply hT.mono
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact Set.union_subset (Set.Subset.refl _) Set.sdiff_subset
  · intro f
    rw [SimpleGraph.edgeSet_deleteEdges]
    simp only [Set.mem_sdiff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf,ht⟩
      refine ⟨⟨hf,?_⟩,ht⟩
      intro hfe
      subst f
      linarith
    · tauto

lemma ordered_values_strict {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ)
    (hT : Set.InjOn T G.edgeSet) :
    ((orderedEdges G (fun e => T e.val)).map Subtype.val).Pairwise (fun e f => T e < T f) := by
  let l := (orderedEdges G (fun e => T e.val)).map Subtype.val
  have hn : l.Nodup := (orderedEdges_nodup G _).map Subtype.val_injective
  have hm : l.Pairwise (fun e f => T e ≤ T f) := List.pairwise_map.mpr (ordered_monotone G _)
  apply List.Pairwise.imp_of_mem ?_ (hm.and (List.nodup_iff_pairwise_ne.mp hn))
  intro e f he hf hh
  apply lt_of_le_of_ne hh.1
  intro heq
  obtain ⟨ee,hee,rfl⟩ := List.mem_map.mp he
  obtain ⟨ff,hff,rfl⟩ := List.mem_map.mp hf
  exact hh.2 (hT ee.property ff.property heq)

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

def vacant {n : ℕ} (A : Finset (Fin n)) (F : EdgeSet n) : Prop :=
  ∀ v ∈ A, v ∉ covered F

lemma vacant_insert_iff {n : ℕ} (A : Finset (Fin n)) (F : EdgeSet n) (e : Edge n) :
    vacant A (insert e F) ↔ vacant A F ∧ ¬ (∃ v ∈ A, v ∈ e) := by
  simp only [vacant,covered_insert,Finset.mem_union,Sym2.mem_toFinset]
  aesop

lemma vacant_drop {n : ℕ} (A : Finset (Fin n)) (F : EdgeSet n) (e : Edge n) :
    (if vacant A F then (1:ℝ) else 0) -
      (if vacant A (if free F e then insert e F else F) then (1:ℝ) else 0) =
    if vacant A F ∧ free F e ∧ (∃ v ∈ A, v ∈ e) then (1:ℝ) else 0 := by
  by_cases hf : free F e <;> by_cases hv : vacant A F <;> by_cases he : ∃ v ∈ A, v ∈ e <;>
    simp [hf,hv,he,vacant_insert_iff]

lemma vacant_telescope {n : ℕ} (A : Finset (Fin n)) (l : List (Edge n)) :
    (if vacant A (greedy []) then (1:ℝ) else 0) =
      (if vacant A (greedy l) then (1:ℝ) else 0) +
        ∑ i ∈ Finset.range l.length,
          ((if vacant A (greedy (l.take i)) then (1:ℝ) else 0) -
            (if vacant A (greedy (l.take (i+1))) then (1:ℝ) else 0)) := by
  rw [Finset.sum_range_sub']
  simp only [List.take_zero,List.take_length]
  ring
  rfl

lemma covered_singleton {n : ℕ} (e : Edge n) : covered {e} = e.toFinset := by
  ext v
  simp [covered]

lemma vacant_union_edge {n : ℕ} (A : Finset (Fin n)) (F : EdgeSet n) (e : Edge n) :
    vacant (A ∪ covered {e}) F ↔ vacant A F ∧ free F e := by
  simp only [vacant,free,covered_singleton,Finset.mem_union,Sym2.mem_toFinset]
  aesop

lemma vacant_index_drop {n : ℕ} (A : Finset (Fin n)) (l : List (Edge n)) (i : Fin l.length) :
    (if vacant A (greedy (l.take i.val)) then (1:ℝ) else 0) -
      (if vacant A (greedy (l.take (i.val+1))) then (1:ℝ) else 0) =
    if (∃ v ∈ A, v ∈ l[i.val]) ∧ vacant (A ∪ covered {l[i.val]}) (greedy (l.take i.val))
      then (1:ℝ) else 0 := by
  rw [List.take_succ_eq_append_getElem i.isLt,greedy_snoc,vacant_drop,vacant_union_edge]
  congr 1
  apply propext
  tauto

lemma vacant_first_hit {n : ℕ} (A : Finset (Fin n)) (l : List (Edge n)) (j : ℕ) (hj : j ≤ l.length) :
    (if vacant A (greedy (l.take j)) then (1:ℝ) else 0) =
      (if vacant A (greedy l) then (1:ℝ) else 0) + ∑ i : Fin l.length,
        if j ≤ i.val then
          (if (∃ v ∈ A, v ∈ l[i.val]) ∧ vacant (A ∪ covered {l[i.val]}) (greedy (l.take i.val))
            then (1:ℝ) else 0) else 0 := by
  let f : ℕ → ℝ := fun i => if vacant A (greedy (l.take (max i j))) then 1 else 0
  have ht := Finset.sum_range_sub' f l.length
  have hfin : (∑ i : Fin l.length, (f i.val - f (i.val+1))) =
      (∑ i ∈ Finset.range l.length, (f i - f (i+1))) := by
    exact Fin.sum_univ_eq_sum_range (fun z : ℕ => f z - f (z+1)) l.length
  have hterms : (∑ i : Fin l.length, (f i.val - f (i.val+1))) =
      ∑ i : Fin l.length,
        if j ≤ i.val then
          (if (∃ v ∈ A, v ∈ l[i.val]) ∧ vacant (A ∪ covered {l[i.val]}) (greedy (l.take i.val))
            then (1:ℝ) else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hji : j ≤ i.val
    · simp only [f,max_eq_left hji,max_eq_left (show j ≤ i.val+1 by omega),hji,↓reduceIte]
      exact vacant_index_drop A l i
    · simp only [f,max_eq_right (show i.val ≤ j by omega),max_eq_right (show i.val+1 ≤ j by omega),hji,↓reduceIte,sub_self]
  rw [hfin] at hterms
  rw [←hterms,ht]
  simp only [f,Nat.zero_max,max_eq_left hj,List.take_length]
  ring

lemma shadowAt_values {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ) (u : ℝ) :
    shadowAt G (fun e => T e.val) u =
      greedy (((orderedEdges G (fun e => T e.val)).map Subtype.val).filter fun e => T e < u) := by
  simp only [shadowAt,List.filter_map,Function.comp_def]

set_option maxHeartbeats 1200000 in
lemma first_hit_graph {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ)
    (hT : Set.InjOn T G.edgeSet) (h1 : ∀ e ∈ G.edgeSet, T e < 1)
    (A : Finset (Fin n)) (u : ℝ) (hu : u ≤ 1) :
    (if vacant A (shadowAt G (fun e => T e.val) u) then (1:ℝ) else 0) =
      (if vacant A (shadowAt G (fun e => T e.val) 1) then (1:ℝ) else 0) +
        ∑ e : G.edgeSet, if u ≤ T e.val ∧ (∃ v ∈ A, v ∈ e.val) ∧
          vacant (A ∪ covered {e.val}) (shadowAt (G.deleteEdges {e.val}) (fun f => T f.val) (T e.val))
          then (1:ℝ) else 0 := by
  let l := (orderedEdges G (fun e => T e.val)).map Subtype.val
  have hnd : l.Nodup := (orderedEdges_nodup G _).map Subtype.val_injective
  have hmono : l.Pairwise (fun e f => T e ≤ T f) := by
    exact List.pairwise_map.mpr (ordered_monotone G _)
  have hlt : l.Pairwise (fun e f => T e < T f) := by
    apply List.Pairwise.imp_of_mem ?_ (hmono.and (List.nodup_iff_pairwise_ne.mp hnd))
    intro e f he hf hh
    apply lt_of_le_of_ne hh.1
    intro heq
    obtain ⟨ee,hee,rfl⟩ := List.mem_map.mp he
    obtain ⟨ff,hff,rfl⟩ := List.mem_map.mp hf
    exact hh.2 (hT ee.property ff.property heq)
  have hall : l.filter (fun e => T e < 1) = l := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨ee,hee,rfl⟩ := List.mem_map.mp he
    simpa only [decide_eq_true_eq] using h1 _ ee.property
  have hpref := filter_lt_prefix l T hmono u 1 hu
  rw [hall] at hpref
  let j := (l.filter (fun e => T e < u)).length
  have hj : j ≤ l.length := List.length_filter_le _ _
  have hp : l.filter (fun e => T e < u) = l.take j := by
    obtain ⟨r,hr⟩ := hpref
    calc
      l.filter (fun e => T e < u) = ((l.filter (fun e => T e < u)) ++ r).take j := by dsimp [j]; simp
      _ = l.take j := congrArg (List.take j) hr
  have hjiff (i : Fin l.length) : j ≤ i.val ↔ u ≤ T l[i.val] := by
    have hm : T l[i.val] < u ↔ l[i.val] ∈ l.take j := by
      rw [←hp]
      simp only [List.mem_filter,decide_eq_true_eq,List.getElem_mem,true_and]
    rw [index_mem_take_iff l hnd i j] at hm
    simpa only [not_lt] using (not_congr hm).symm
  have hindex (i : Fin l.length) :
      greedy (l.take i.val) = shadowAt G (fun e => T e.val) (T l[i.val]) := by
    rw [shadowAt_values,filter_lt_index l T hlt i.val i.isLt]
  have ht := vacant_first_hit A l j hj
  have hv1 : greedy l = shadowAt G (fun e => T e.val) 1 := by rw [shadowAt_values,hall]
  rw [←hp,←shadowAt_values,hv1] at ht
  have hsum : (∑ i : Fin l.length, if j ≤ i.val then
      (if (∃ v ∈ A, v ∈ l[i.val]) ∧ vacant (A ∪ covered {l[i.val]}) (greedy (l.take i.val))
        then (1:ℝ) else 0) else 0) =
      ∑ i : Fin l.length, if u ≤ T l[i.val] ∧ (∃ v ∈ A, v ∈ l[i.val]) ∧
        vacant (A ∪ covered {l[i.val]}) (shadowAt (G.deleteEdges {l[i.val]}) (fun f => T f.val) (T l[i.val]))
        then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [hjiff,hindex,shadowAt_delete_prefix G T l[i.val] hT _ (le_refl _)]
    by_cases hc : u ≤ T l[i.val] <;> simp only [hc,↓reduceIte,true_and,false_and] <;> rfl
  rw [hsum] at ht
  convert ht using 1
  symm
  congr 1
  let score : Edge n → ℝ := fun e => if u ≤ T e ∧ (∃ v ∈ A, v ∈ e) ∧
      vacant (A ∪ covered {e}) (shadowAt (G.deleteEdges {e}) (fun f => T f.val) (T e)) then 1 else 0
  change (∑ i : Fin l.length, score l[i.val]) = ∑ e : G.edgeSet, score e.val
  have hlen : l.length = Fintype.card G.edgeSet := by simp [l,orderedEdges]
  let q : Fin l.length ≃ G.edgeSet := (finCongr hlen).trans (RandomOrderCRS.arrivalOrder G (fun e => T e.val))
  have hq (i : Fin l.length) : l[i.val] = (q i).val := by
    simp [q,l,orderedEdges]
    rfl
  calc
    (∑ i : Fin l.length, score l[i.val]) = ∑ i : Fin l.length, score (q i).val := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hq]
    _ = _ := q.sum_comp (fun e : G.edgeSet => score e.val)

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

private def remainingEdgeEquiv {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) :
    (G.deleteEdges {e.val}).edgeSet ≃ {f : G.edgeSet // f ≠ e} where
  toFun f := ⟨⟨f.val, by
    have h := f.property
    simp only [SimpleGraph.edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_singleton_iff] at h
    exact h.1⟩, by
      intro hfe
      have hv := congrArg Subtype.val hfe
      have h := f.property
      simp only [SimpleGraph.edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_singleton_iff] at h
      exact h.2 (by simpa using hv)⟩
  invFun f := ⟨f.val.val, by
    rw [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨f.val.property,?_⟩
    simpa only [Set.mem_singleton_iff] using (show f.val.val ≠ e.val from fun h => f.property (Subtype.ext h))⟩
  left_inv f := rfl
  right_inv f := rfl

def restrictTimes {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) (t : Times G) :
    Times (G.deleteEdges {e.val}) := fun f => t ((remainingEdgeEquiv G e f).val)

lemma edge_product_preserving {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) :
    MeasurePreserving (fun t : Times G => (t e, restrictTimes G e t)) (arrivalLaw G)
      ((volume.restrict (Set.Icc (0:ℝ) 1)).prod (arrivalLaw (G.deleteEdges {e.val}))) := by
  letI : Fintype {f : G.edgeSet // f = e} := Subtype.fintype _
  let μ : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
  haveI : IsProbabilityMeasure μ := ⟨by dsimp [μ]; simp⟩
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ : G.edgeSet => μ) (fun f => f = e)
  have hfirst := measurePreserving_eval (fun _ : {f : G.edgeSet // f = e} => μ) (⟨e,rfl⟩ : {f : G.edgeSet // f = e})
  have hrest := measurePreserving_piCongrLeft (fun _ : (G.deleteEdges {e.val}).edgeSet => μ) (remainingEdgeEquiv G e).symm
  convert! (hfirst.prod hrest).comp hs using 1
  all_goals first
    | (ext t; rfl)
    | (unfold arrivalLaw RandomOrderCRS.arrivalTimeLaw; congr 2; exact Subsingleton.elim _ _)

lemma vacancy_integral {n : ℕ} (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) (s : ℝ) :
    (∫ t, (if vacant A (shadowAt J t s) then (1:ℝ) else 0) ∂arrivalLaw J) = survival J A s := by
  have hmap : Measurable (fun t : Times J => (t,s)) := measurable_id.prodMk measurable_const
  have hset0 := (measurable_survival_event J A).preimage hmap
  have hset : MeasurableSet {t : Times J | vacant A (shadowAt J t s)} := by
    simpa only [Set.preimage_setOf_eq,vacant] using hset0
  change _ = (arrivalLaw J).real {t : Times J | vacant A (shadowAt J t s)}
  simpa only [Set.indicator_apply,Pi.one_apply,Set.mem_ofPred_eq] using integral_indicator_one hset

set_option maxHeartbeats 200000 in

lemma edge_vacancy_integral {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet)
    (A : Finset (Fin n)) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∫ t, (if u ≤ t e ∧ vacant (A ∪ covered {e.val})
      (shadowAt (G.deleteEdges {e.val}) (restrictTimes G e t) (t e)) then (1:ℝ) else 0) ∂arrivalLaw G) =
      ∫ s in u..(1:ℝ), survival (G.deleteEdges {e.val}) (A ∪ covered {e.val}) s := by
  let J := G.deleteEdges {e.val}
  let D := A ∪ covered {e.val}
  let μ : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
  haveI : IsProbabilityMeasure μ := ⟨by dsimp [μ]; simp⟩
  haveI := arrival_probability J
  let H : ℝ × Times J → ℝ := fun z => if u ≤ z.1 ∧ vacant D (shadowAt J z.2 z.1) then 1 else 0
  have hle : MeasurableSet {z : ℝ × Times J | u ≤ z.1} :=
    measurableSet_le (show Measurable (fun _ : ℝ × Times J => u) from measurable_const) measurable_fst
  have hswap : Measurable (fun z : ℝ × Times J => (z.2,z.1)) := measurable_swap
  have hevent0 := (measurable_survival_event J D).preimage hswap
  have hevent : MeasurableSet {z : ℝ × Times J | vacant D (shadowAt J z.2 z.1)} := by
    simpa only [Set.preimage_setOf_eq,vacant] using hevent0
  have hset : MeasurableSet {z : ℝ × Times J | u ≤ z.1 ∧ vacant D (shadowAt J z.2 z.1)} := hle.inter hevent
  have hm : Measurable H := measurable_const.ite hset measurable_const
  have hi : Integrable H (μ.prod (arrivalLaw J)) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by dsimp [H]; split_ifs <;> norm_num
  have hp := edge_product_preserving G e
  have hmap := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable H ((arrivalLaw G).map (fun t => (t e,restrictTimes G e t))) by
      rw [hp.map_eq]; exact hm.aestronglyMeasurable)
  rw [hp.map_eq] at hmap
  calc
    _ = ∫ z, H z ∂μ.prod (arrivalLaw J) := hmap.symm
    _ = ∫ s, ∫ r, H (s,r) ∂arrivalLaw J ∂μ := integral_prod H hi
    _ = ∫ s, (if u ≤ s then survival J D s else 0) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro s
      by_cases hs : u ≤ s
      · simp only [H,hs,true_and,↓reduceIte]
        exact vacancy_integral J D s
      · simp [H,hs]
    _ = _ := by
      change (∫ s, (Set.Ici u).indicator (survival J D) s ∂μ) = _
      rw [integral_indicator measurableSet_Ici]
      change (∫ s in Set.Ici u, survival J D s ∂volume.restrict (Set.Icc (0:ℝ) 1)) = _
      rw [Measure.restrict_restrict measurableSet_Ici]
      have he : Set.Ici u ∩ Set.Icc (0:ℝ) 1 = Set.Icc u 1 := by
        ext s
        simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Icc]
        constructor
        · intro h; exact ⟨h.1,h.2.2⟩
        · intro h; exact ⟨h.1,le_trans hu0 h.1,h.2⟩
      rw [he,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hu1]

lemma restrictTimes_from_global {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) (T : Edge n → ℝ) :
    restrictTimes G e (fun f => T f.val) = (fun f => T f.val) := rfl

lemma integrable_vacancy {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : ℝ) :
    Integrable (fun t => if vacant A (shadowAt G t u) then (1:ℝ) else 0) (arrivalLaw G) := by
  haveI := arrival_probability G
  have hm : Measurable (fun t : Times G => (t,u)) := measurable_id.prodMk measurable_const
  have hs0 := (measurable_survival_event G A).preimage hm
  have hs : MeasurableSet {t : Times G | vacant A (shadowAt G t u)} := by
    simpa only [Set.preimage_setOf_eq,vacant] using hs0
  convert! (integrable_const (μ := arrivalLaw G) (1:ℝ)).indicator hs using 1 <;>
    (ext t; simp only [Set.indicator_apply,Set.mem_ofPred_eq])

lemma integrable_edge_vacancy {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet)
    (A : Finset (Fin n)) (u : ℝ) :
    Integrable (fun t => if u ≤ t e ∧ vacant (A ∪ covered {e.val})
      (shadowAt (G.deleteEdges {e.val}) (restrictTimes G e t) (t e)) then (1:ℝ) else 0) (arrivalLaw G) := by
  haveI := arrival_probability G
  have hp := (edge_product_preserving G e).measurable
  have hm : Measurable (fun t : Times G => (restrictTimes G e t,t e)) := hp.snd.prodMk hp.fst
  have hs0 := (measurable_survival_event (G.deleteEdges {e.val}) (A ∪ covered {e.val})).preimage hm
  have hv : MeasurableSet {t : Times G | vacant (A ∪ covered {e.val})
      (shadowAt (G.deleteEdges {e.val}) (restrictTimes G e t) (t e))} := by
    simpa only [Set.preimage_setOf_eq,vacant] using hs0
  have hl : MeasurableSet {t : Times G | u ≤ t e} :=
    measurableSet_le (show Measurable (fun _ : Times G => u) from measurable_const) hp.fst
  have hs : MeasurableSet {t : Times G | u ≤ t e ∧ vacant (A ∪ covered {e.val})
      (shadowAt (G.deleteEdges {e.val}) (restrictTimes G e t) (t e))} := hl.inter hv
  convert! (integrable_const (μ := arrivalLaw G) (1:ℝ)).indicator hs using 1 <;>
    (ext t; simp only [Set.indicator_apply,Set.mem_ofPred_eq])

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma not_free_insert_self {n : ℕ} (F : EdgeSet n) (e : Edge n) : ¬ free (insert e F) e := by
  intro hf
  have hv := Sym2.out_fst_mem e
  exact hf _ hv (by rw [covered_insert]; exact Finset.mem_union_right _ (Sym2.mem_toFinset.mpr hv))

lemma greedy_fold_blocks {n : ℕ} (l : List (Edge n)) (F : EdgeSet n) (e : Edge n) (he : e ∈ l) :
    ¬ free (l.foldl (fun F e => if free F e then insert e F else F) F) e := by
  induction l generalizing F with
  | nil => simp at he
  | cons f l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | he
    · intro hfree
      have hh := free_of_subset (greedy_fold_mono l (if free F e then insert e F else F)) hfree
      by_cases hf : free F e
      · exact not_free_insert_self F e (by simpa only [hf,↓reduceIte] using hh)
      · exact hf (by simpa only [hf,↓reduceIte] using hh)
    · exact ih _ he

lemma greedy_blocks_seen {n : ℕ} (l : List (Edge n)) (e : Edge n) (he : e ∈ l) :
    ¬ free (greedy l) e := greedy_fold_blocks l ∅ e he

lemma free_shadow_implies_time {n : ℕ} (G : SimpleGraph (Fin n)) (t : Times G) (u : ℝ)
    (e : G.edgeSet) (he : free (shadowAt G t u) e.val) : u ≤ t e := by
  by_contra h
  have ht : t e < u := lt_of_not_ge h
  have hmem : e.val ∈ ((orderedEdges G t).filter (fun f => t f < u)).map Subtype.val := by
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem_orderedEdges G t e,by simpa using ht⟩,rfl⟩
  exact greedy_blocks_seen _ _ hmem he

lemma free_shadow_delete_iff {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ)
    (hT : Set.InjOn T G.edgeSet) (u : ℝ) (e : G.edgeSet) :
    free (shadowAt G (fun f => T f.val) u) e.val ↔
      u ≤ T e.val ∧ free (shadowAt (G.deleteEdges {e.val}) (fun f => T f.val) u) e.val := by
  constructor
  · intro hf
    have ht := free_shadow_implies_time G (fun f => T f.val) u e hf
    refine ⟨ht,?_⟩
    rwa [←shadowAt_delete_prefix G T e.val hT u ht]
  · rintro ⟨ht,hf⟩
    rwa [shadowAt_delete_prefix G T e.val hT u ht]

lemma vacant_endpoints_iff {n : ℕ} (F : EdgeSet n) (e : Edge n) :
    vacant (covered {e}) F ↔ free F e := by
  simp only [vacant,free,covered_singleton,Sym2.mem_toFinset]

lemma greedy_fold_seen {n : ℕ} (l : List (Edge n)) (F : EdgeSet n) :
    l.foldl (fun F e => if free F e then insert e F else F) F ⊆ F ∪ l.toFinset := by
  induction l generalizing F with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons]
    apply (ih (if free F e then insert e F else F)).trans
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · by_cases he : free F e
      · simp only [he,↓reduceIte,Finset.mem_insert] at hg
        rcases hg with rfl | hg
        · simp
        · simp [hg]
      · simp only [he,↓reduceIte] at hg
        simp [hg]
    · simp only [List.toFinset_cons,Finset.mem_union,Finset.mem_insert]
      exact Or.inr (Or.inr hg)

lemma greedy_seen {n : ℕ} (l : List (Edge n)) : greedy l ⊆ l.toFinset := by
  simpa only [greedy,Finset.empty_union] using greedy_fold_seen l ∅

lemma greedy_mem_split {n : ℕ} (before after : List (Edge n)) (e : Edge n)
    (hpre : e ∉ before) (hpost : e ∉ after) :
    e ∈ greedy (before ++ e::after) ↔ free (greedy before) e := by
  have heq : greedy (before ++ e::after) =
      after.foldl (fun F f => if free F f then insert f F else F)
        (if free (greedy before) e then insert e (greedy before) else greedy before) := by
    unfold greedy
    rw [List.foldl_append]
    rfl
  rw [heq]
  by_cases hf : free (greedy before) e
  · simp only [hf,↓reduceIte,iff_true]
    exact greedy_fold_mono after (insert e (greedy before)) (Finset.mem_insert_self _ _)
  · simp only [hf,↓reduceIte,iff_false]
    intro hm
    rcases Finset.mem_union.mp (greedy_fold_seen after (greedy before) hm) with hm | hm
    · exact hpre (List.mem_toFinset.mp (greedy_seen before hm))
    · exact hpost (List.mem_toFinset.mp hm)

lemma greedy_mem_index {n : ℕ} (l : List (Edge n)) (hn : l.Nodup) (i : Fin l.length) :
    l[i.val] ∈ greedy l ↔ free (greedy (l.take i.val)) l[i.val] := by
  have hs : l.take i.val ++ l[i.val] :: l.drop (i.val+1) = l := by
    rw [←List.singleton_append,←List.append_assoc,←List.take_succ_eq_append_getElem i.isLt,List.take_append_drop]
  have hn' : (l.take i.val ++ l[i.val] :: l.drop (i.val+1)).Nodup := by rw [hs]; exact hn
  have hpre : l[i.val] ∉ l.take i.val := by
    intro hm
    exact (List.nodup_append.mp hn').2.2 _ hm _ (List.mem_cons_self) rfl
  have hpost : l[i.val] ∉ l.drop (i.val+1) := (List.nodup_cons.mp (List.nodup_append.mp hn').2.1).1
  have hh := greedy_mem_split (l.take i.val) (l.drop (i.val+1)) l[i.val] hpre hpost
  rwa [hs] at hh

set_option maxHeartbeats 500000 in
lemma shadow_member_iff {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ)
    (hT : Set.InjOn T G.edgeSet) (u : ℝ) (e : G.edgeSet) :
    e.val ∈ shadowAt G (fun f => T f.val) u ↔
      T e.val < u ∧ free (shadowAt (G.deleteEdges {e.val}) (fun f => T f.val) (T e.val)) e.val := by
  let full := (orderedEdges G (fun f => T f.val)).map Subtype.val
  let l := full.filter (fun f => T f < u)
  have hshadow : shadowAt G (fun f => T f.val) u = greedy l := shadowAt_values G T u
  have hnd : l.Nodup := ((orderedEdges_nodup G _).map Subtype.val_injective).filter _
  have hstrict : l.Pairwise (fun f g => T f < T g) := (ordered_values_strict G T hT).filter _
  by_cases ht : T e.val < u
  · have heMem : e.val ∈ l := by
      apply List.mem_filter.mpr
      refine ⟨?_, by simpa using ht⟩
      exact List.mem_map.mpr ⟨e,mem_orderedEdges G _ e,rfl⟩
    obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp heMem
    have hprefix : greedy (l.take i) = shadowAt G (fun f => T f.val) (T e.val) := by
      have htime : T l[i] = T e.val := congrArg T hie
      rw [shadowAt_values,←filter_lt_index l T hstrict i hi,htime]
      have hfilter : l.filter (fun f => T f < T e.val) = full.filter (fun f => T f < T e.val) := by
        dsimp [l]
        rw [List.filter_filter]
        congr 1
        funext f
        by_cases hf : T f < T e.val
        · have hfu : T f < u := lt_trans hf ht
          simp [hf,hfu]
        · simp [hf]
      rw [hfilter]
    rw [hshadow]
    have hh := greedy_mem_index l hnd ⟨i,hi⟩
    simp only [hie,hprefix] at hh
    rw [shadowAt_delete_prefix G T e.val hT (T e.val) (le_refl _)] at hh
    simpa only [ht,true_and] using hh
  · rw [hshadow]
    simp only [ht,false_and,iff_false]
    intro hm
    have heInput := List.mem_toFinset.mp (greedy_seen l hm)
    exact ht (of_decide_eq_true (List.mem_filter.mp heInput).2)

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma filter_lt_initial_prefix {α : Type*} (l : List α) (T : α → ℝ)
    (hl : l.Pairwise (fun x y => T x ≤ T y)) (a : ℝ) :
    (l.filter fun e => T e < a).IsPrefix l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hx : T x < a
    · simp only [List.filter_cons,decide_eq_true_eq,hx,↓reduceIte]
      obtain ⟨r,hr⟩ := ih hl.2
      exact ⟨r,by simpa only [List.cons_append] using congrArg (List.cons x) hr⟩
    · have hn : (x::l).filter (fun e => T e < a) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact not_lt.mpr (le_trans (not_lt.mp hx) (hl.1 y hy))
      rw [hn]
      exact List.nil_prefix

lemma greedy_filter_time {n : ℕ} (l : List (Edge n)) (T : Edge n → ℝ)
    (hl : l.Pairwise (fun x y => T x ≤ T y)) (a : ℝ) :
    greedy (l.filter fun e => T e < a) = (greedy l).filter (fun e => T e < a) := by
  let before := l.filter (fun e => T e < a)
  obtain ⟨after,hs⟩ := filter_lt_initial_prefix l T hl a
  have hb : before.filter (fun e => T e < a) = before := by dsimp [before]; simp
  have hfilter := congrArg (List.filter (fun e => T e < a)) hs
  change (before ++ after).filter (fun e => T e < a) = before at hfilter
  rw [List.filter_append,hb] at hfilter
  have hn : after.filter (fun e => T e < a) = [] := List.append_cancel_left (as := before) (by simpa only [List.append_nil] using hfilter)
  have ha : ∀ e ∈ after, ¬ T e < a := by
    intro e he
    simpa only [decide_eq_true_eq] using List.filter_eq_nil_iff.mp hn e he
  have hprefix : before.IsPrefix l := ⟨after,hs⟩
  have hfold : greedy l = after.foldl (fun F e => if free F e then insert e F else F) (greedy before) := by
    calc
      greedy l = greedy (before ++ after) := congrArg greedy hs.symm
      _ = _ := by unfold greedy; rw [List.foldl_append]
  ext e
  rw [Finset.mem_filter]
  constructor
  · intro he
    refine ⟨greedy_prefix_mono hprefix he,?_⟩
    have hm := List.mem_toFinset.mp (greedy_seen before he)
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · rintro ⟨he,ht⟩
    rw [hfold] at he
    rcases Finset.mem_union.mp (greedy_fold_seen after (greedy before) he) with he | he
    · exact he
    · exact False.elim (ha e (List.mem_toFinset.mp he) ht)

lemma shadowAt_filter_time {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ)
    (a b : ℝ) (hab : a ≤ b) :
    shadowAt G (fun e => T e.val) a =
      (shadowAt G (fun e => T e.val) b).filter (fun e => T e < a) := by
  let full := (orderedEdges G (fun e => T e.val)).map Subtype.val
  have hm : full.Pairwise (fun e f => T e ≤ T f) := List.pairwise_map.mpr (ordered_monotone G _)
  have hh := greedy_filter_time (full.filter (fun e => T e < b)) T (hm.filter _) a
  have hf : (full.filter (fun e => T e < b)).filter (fun e => T e < a) = full.filter (fun e => T e < a) := by
    rw [List.filter_filter]
    congr 1
    funext e
    by_cases he : T e < a
    · have hb : T e < b := lt_of_lt_of_le he hab
      simp [he,hb]
    · simp [he]
  rw [hf] at hh
  simpa only [shadowAt_values] using hh

lemma shadowAt_subset_graph {n : ℕ} (G : SimpleGraph (Fin n)) (t : Times G) (u : ℝ) :
    shadowAt G t u ⊆ graphEdges G := by
  intro e he
  have hm := List.mem_toFinset.mp (greedy_seen _ he)
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
  simpa [graphEdges] using f.property

lemma early_history_eq {n : ℕ} (G : SimpleGraph (Fin n)) (t : Times G) (a b : ℝ) (hab : a ≤ b) :
    early a (history G b t) = shadowAt G t a := by
  let T : Edge n → ℝ := fun e => if h : e ∈ G.edgeSet then t ⟨e,h⟩ else 0
  have hcoords (e : G.edgeSet) : T e.val = t e := by simp [T,e.property]
  have hTG : (fun e : G.edgeSet => T e.val) = t := funext hcoords
  have htime (e : Edge n) (he : e ∈ shadowAt G t b) : (history G b t).time e = T e := by
    have heG : e ∈ G.edgeSet := by simpa [graphEdges] using shadowAt_subset_graph G t b he
    simp [history,History.time,heG,he,T]
  have hearly : early a (history G b t) = (shadowAt G t b).filter (fun e => T e < a) := by
    change ((shadowAt G t b).filter (fun e => (history G b t).time e < a)) = _
    apply Finset.filter_congr
    intro e he
    rw [htime e he]
  rw [hearly]
  have hh := shadowAt_filter_time G T a b hab
  rw [hTG] at hh
  exact hh.symm

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma greedy_fold_remove_unselected {n : ℕ} (l : List (Edge n)) (F : EdgeSet n) (e : Edge n)
    (he : e ∉ l.foldl (fun F f => if free F f then insert f F else F) F) :
    l.foldl (fun F f => if free F f then insert f F else F) F =
      (l.filter (fun f => f ≠ e)).foldl (fun F f => if free F f then insert f F else F) F := by
  induction l generalizing F with
  | nil => rfl
  | cons f l ih =>
    by_cases hfe : f = e
    · subst f
      have hf : ¬ free F e := by
        intro hf
        apply he
        simp only [List.foldl_cons,hf,↓reduceIte]
        exact greedy_fold_mono l (insert e F) (Finset.mem_insert_self _ _)
      simp only [List.foldl_cons,hf,↓reduceIte] at he ⊢
      simpa only [List.filter_cons,ne_self_iff_false,decide_false,Bool.false_eq_true,↓reduceIte] using ih F he
    · have he' : e ∉ l.foldl (fun F f => if free F f then insert f F else F) (if free F f then insert f F else F) := he
      have hh := ih _ he'
      simpa [List.filter_cons,hfe] using hh

lemma greedy_remove_unselected {n : ℕ} (l : List (Edge n)) (e : Edge n) (he : e ∉ greedy l) :
    greedy l = greedy (l.filter (fun f => f ≠ e)) :=
  greedy_fold_remove_unselected l ∅ e he

lemma deleted_prefix_eq {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ)
    (hT : Set.InjOn T G.edgeSet) (e : Edge n) (b : ℝ) :
    ((((orderedEdges G (fun f => T f.val)).filter (fun f => T f.val < b)).map Subtype.val).filter (fun f => f ≠ e)) =
      (((orderedEdges (G.deleteEdges {e}) (fun f => T f.val)).filter (fun f => T f.val < b)).map Subtype.val) := by
  let lG := (((orderedEdges G (fun f => T f.val)).filter (fun f => T f.val < b)).map Subtype.val).filter (fun f => f ≠ e)
  let lH := ((orderedEdges (G.deleteEdges {e}) (fun f => T f.val)).filter (fun f => T f.val < b)).map Subtype.val
  have hnG : lG.Nodup := (((orderedEdges_nodup G _).filter _).map Subtype.val_injective).filter _
  have hnH : lH.Nodup := ((orderedEdges_nodup (G.deleteEdges {e}) _).filter _).map Subtype.val_injective
  have hmem (f : Edge n) : f ∈ lG ↔ f ∈ lH := by
    dsimp only [lG,lH]
    rw [List.mem_filter,prefix_mem,prefix_mem,SimpleGraph.edgeSet_deleteEdges]
    simp only [decide_eq_true_eq,Set.mem_sdiff,Set.mem_singleton_iff]
    tauto
  have hp : lG.Perm lH := (List.perm_ext_iff_of_nodup hnG hnH).mpr hmem
  apply List.Perm.eq_of_pairwise (le:=fun f g => T f ≤ T g) ?_
    ((prefix_pairwise G T b).filter _) (prefix_pairwise (G.deleteEdges {e}) T b) hp
  intro f g hf hg hfg hgf
  apply hT
  · exact ((prefix_mem G T b f).mp (List.mem_filter.mp hf).1).1
  · have hh := (prefix_mem (G.deleteEdges {e}) T b g).mp hg
    have hgg := hh.1
    rw [SimpleGraph.edgeSet_deleteEdges] at hgg
    exact hgg.1
  · exact le_antisymm hfg hgf

lemma shadowAt_delete_unselected {n : ℕ} (G : SimpleGraph (Fin n)) (T : Edge n → ℝ)
    (hT : Set.InjOn T G.edgeSet) (e : Edge n) (b : ℝ)
    (he : e ∉ shadowAt G (fun f => T f.val) b) :
    shadowAt G (fun f => T f.val) b = shadowAt (G.deleteEdges {e}) (fun f => T f.val) b := by
  unfold shadowAt at he ⊢
  rw [greedy_remove_unselected _ e he,deleted_prefix_eq G T hT e b]

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
open scoped BigOperators
namespace FengLiYangMatching.General
noncomputable section

lemma greedy_cover_delete_eq {n : ℕ} (x : Fin n) (l : List (Edge n)) (hl : ∀ e ∈ l, ¬ e.IsDiag)
    (hx : x ∉ covered (greedy l)) : covered (greedy l) = covered (greedy (l.filter (fun e => x ∉ e))) := by
  rcases greedy_coupling x l hl with hh | ⟨u,(⟨hh,hu⟩ | ⟨hh,hu⟩)⟩
  · exact hh
  · exact (hx (by rw [hh]; simp)).elim
  · exact (hx (by rw [hh]; simp)).elim

lemma count_singleton {n : ℕ} (x : Fin n) (F : EdgeSet n) :
    count {x} F = if x ∈ covered F then 1 else 0 := by
  by_cases hx : x ∈ covered F <;> simp [count,Finset.singleton_inter,hx]

lemma count_nonneg {n : ℕ} (A : Finset (Fin n)) (F : EdgeSet n) : 0 ≤ count A F := by unfold count; positivity

lemma filter_endpoint_deletion {n : ℕ} (x : Fin n) (σ : List (Edge n)) (B F : EdgeSet n)
    (hB : ∀ e ∈ B, x ∉ e) (hF : ∀ e ∈ F, x ∈ e) :
    ((σ.filter (fun e => e ∈ B ∨ e ∈ F)).filter (fun e => x ∉ e)) = σ.filter (fun e => e ∈ B) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  by_cases hb : e ∈ B
  · have hx := hB e hb
    simp [hb,hx]
  · by_cases hf : e ∈ F
    · have hx := hF e hf
      simp [hb,hf,hx]
    · simp [hb,hf]

lemma filter_reference_deletion {n : ℕ} (σ : List (Edge n)) (B F : EdgeSet n) (ref : Edge n)
    (hb : ref ∉ B) (hf : ref ∉ F) :
    ((σ.filter (fun e => e ∈ B ∨ e ∈ insert ref F)).filter (fun e => e ≠ ref)) =
      σ.filter (fun e => e ∈ B ∨ e ∈ F) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  by_cases hr : e = ref
  · subst e; simp [hb,hf]
  · simp [hr]

lemma one_reference_coin_bound {n : ℕ} (x y : Fin n) (hxy : x ≠ y)
    (σ : List (Edge n)) (hσ : ∀ e ∈ σ, ¬ e.IsDiag) (href : s(x,y) ∈ σ)
    (B F : EdgeSet n) (hB : ∀ e ∈ B, x ∉ e) (hF : ∀ e ∈ F, x ∈ e)
    (hnot : s(x,y) ∉ F) (q : ℝ) (hq : 3/5 ≤ q) (hq1 : q ≤ 1) :
    q*(3*count {x} (greedy (σ.filter (fun e => e ∈ B ∨ e ∈ insert s(x,y) F)))+
      2*count {y} (greedy (σ.filter (fun e => e ∈ B ∨ e ∈ insert s(x,y) F))))+
    (1-q)*(3*count {x} (greedy (σ.filter (fun e => e ∈ B ∨ e ∈ F)))+
      2*count {y} (greedy (σ.filter (fun e => e ∈ B ∨ e ∈ F))))+
    count {y} (greedy (σ.filter (fun e => e ∈ B))) ≥ 3 := by
  let l := σ.filter (fun e => e ∈ B ∨ e ∈ insert s(x,y) F)
  let l0 := σ.filter (fun e => e ∈ B ∨ e ∈ F)
  let base := σ.filter (fun e => e ∈ B)
  let C := greedy l
  let C0 := greedy l0
  let M := greedy base
  have hl : ∀ e ∈ l, ¬ e.IsDiag := fun e he => hσ e (List.mem_of_mem_filter he)
  have hl0 : ∀ e ∈ l0, ¬ e.IsDiag := fun e he => hσ e (List.mem_of_mem_filter he)
  have hplusF : ∀ e ∈ insert s(x,y) F, x ∈ e := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · simp
    · exact hF e he
  have hdel : l.filter (fun e => x ∉ e) = base := filter_endpoint_deletion x σ B _ hB hplusF
  have hdel0 : l0.filter (fun e => x ∉ e) = base := filter_endpoint_deletion x σ B F hB hF
  have hsame (hx : x ∉ covered C) : covered C = covered M := by
    have hh := greedy_cover_delete_eq x l hl hx
    rw [hdel] at hh
    exact hh
  have hsame0 (hx : x ∉ covered C0) : covered C0 = covered M := by
    have hh := greedy_cover_delete_eq x l0 hl0 hx
    rw [hdel0] at hh
    exact hh
  have hrefB : s(x,y) ∉ B := fun he => hB _ he (by simp)
  have hremove : l.filter (fun e => e ≠ s(x,y)) = l0 := filter_reference_deletion σ B F s(x,y) hrefB hnot
  have hunchanged (he : s(x,y) ∉ C) : C = C0 := by
    have hh := greedy_remove_unselected l s(x,y) he
    rw [hremove] at hh
    exact hh
  have hxmono : x ∈ covered C0 → x ∈ covered C := by
    intro hx0
    by_contra hx
    have he : s(x,y) ∉ C := fun he => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s(x,y),he,by simp⟩)
    exact hx (hunchanged he ▸ hx0)
  have hfreeboth (hx : x ∉ covered C0) (hy : y ∉ covered M) : x ∈ covered C ∧ y ∈ covered C := by
    have hy0 : y ∉ covered C0 := by rw [hsame0 hx]; exact hy
    have he : s(x,y) ∈ C := by
      by_contra he
      have hCC := hunchanged he
      have hblock := greedy_blocks_seen l s(x,y) (List.mem_filter.mpr ⟨href,by simp⟩)
      apply hblock
      change free C s(x,y)
      rw [hCC]
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,s(x,y),he,by simp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,s(x,y),he,by simp⟩⟩
  change q*(3*count {x} C+2*count {y} C)+(1-q)*(3*count {x} C0+2*count {y} C0)+count {y} M ≥ 3
  simp only [count_singleton]
  by_cases hyM : y ∈ covered M
  · by_cases hx : x ∈ covered C <;> by_cases hx0 : x ∈ covered C0
    · split_ifs <;> nlinarith
    · have hy0 : y ∈ covered C0 := by rw [hsame0 hx0]; exact hyM
      simp only [hx,hx0,hyM,hy0,↓reduceIte]
      split_ifs <;> nlinarith
    · exact (hx (hxmono hx0)).elim
    · have hy : y ∈ covered C := by rw [hsame hx]; exact hyM
      have hy0 : y ∈ covered C0 := by rw [hsame0 hx0]; exact hyM
      simp only [hx,hx0,hyM,hy,hy0,↓reduceIte]
      ring_nf
      norm_num
  · by_cases hx0 : x ∈ covered C0
    · have hx := hxmono hx0
      simp only [hx,hx0,hyM,↓reduceIte]
      split_ifs <;> nlinarith
    · obtain ⟨hx,hy⟩ := hfreeboth hx0 hyM
      have hy0 : y ∉ covered C0 := by rw [hsame0 hx0]; exact hyM
      simp only [hx,hy,hx0,hy0,hyM,↓reduceIte]
      linarith

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma greedy_fold_skip_unselected {n : ℕ} (l : List (Edge n)) (F : EdgeSet n) (P : Edge n → Prop)
    [DecidablePred P]
    (h : ∀ e ∈ l, P e → e ∉ l.foldl (fun F e => if free F e then insert e F else F) F) :
    l.foldl (fun F e => if free F e then insert e F else F) F =
      (l.filter (fun e => ¬P e)).foldl (fun F e => if free F e then insert e F else F) F := by
  induction l generalizing F with
  | nil => rfl
  | cons e l ih =>
    by_cases hP : P e
    · have hf : ¬free F e := by
        intro hf
        apply h e List.mem_cons_self hP
        simp only [List.foldl_cons,hf,↓reduceIte]
        exact greedy_fold_mono l (insert e F) (Finset.mem_insert_self _ _)
      have hh := ih F (fun f hf' hPf => by
        have hh := h f (List.mem_cons_of_mem _ hf') hPf
        simpa only [List.foldl_cons,hf,↓reduceIte] using hh)
      simpa [List.filter_cons,hP,hf] using hh
    · have hh := ih (if free F e then insert e F else F) (fun f hf hPf => h f (List.mem_cons_of_mem _ hf) hPf)
      simpa [List.filter_cons,hP] using hh

lemma greedy_skip_unselected {n : ℕ} (l : List (Edge n)) (P : Edge n → Prop) [DecidablePred P]
    (h : ∀ e ∈ l, P e → e ∉ greedy l) : greedy l = greedy (l.filter (fun e => ¬P e)) :=
  greedy_fold_skip_unselected l ∅ P h

lemma greedy_no_selected_extras {n : ℕ} (σ : List (Edge n)) (B F : EdgeSet n) (X : Finset (Fin n))
    (hF : ∀ e ∈ F, ∃ x ∈ X, x ∈ e)
    (hX : ∀ x ∈ X, x ∉ covered (greedy (σ.filter (fun e => e ∈ B ∨ e ∈ F)))) :
    greedy (σ.filter (fun e => e ∈ B ∨ e ∈ F)) = greedy (σ.filter (fun e => e ∈ B)) := by
  have hh := greedy_skip_unselected (σ.filter (fun e => e ∈ B ∨ e ∈ F)) (fun e => e ∉ B) (by
    intro e he hnB heC
    have hmem := of_decide_eq_true (List.mem_filter.mp he).2
    have heF : e ∈ F := hmem.resolve_left hnB
    obtain ⟨x,hx,hxe⟩ := hF e heF
    exact hX x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,heC,hxe⟩))
  rw [hh]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  by_cases hB : e ∈ B <;> simp [hB]

lemma localRun_no_endpoints {n : ℕ} (d : Local n) (hd : d.Valid) (σ : List (Edge n))
    (r : EdgeSet n) (hr : r ⊆ d.potential)
    (h1 : d.x1 ∉ covered (localRun d σ r)) (h2 : d.x2 ∉ covered (localRun d σ r)) :
    localRun d σ r = baseRun d σ := by
  apply greedy_no_selected_extras σ d.base r {d.x1,d.x2}
  · intro e he
    obtain ⟨x,hx,y,hy,hxy⟩ := hd.2.2.2.2.2.2 e (hr he)
    exact ⟨x,hx,by rw [hxy]; simp⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h1
    · exact Finset.mem_singleton.mp hx ▸ h2

lemma greedy_insert_unchanged {n : ℕ} (σ : List (Edge n)) (B F : EdgeSet n) (e : Edge n)
    (heB : e ∉ B) (heF : e ∉ F) (he : e ∉ greedy (σ.filter (fun f => f ∈ B ∨ f ∈ insert e F))) :
    greedy (σ.filter (fun f => f ∈ B ∨ f ∈ insert e F)) = greedy (σ.filter (fun f => f ∈ B ∨ f ∈ F)) := by
  rw [greedy_remove_unselected _ e he,filter_reference_deletion σ B F e heB heF]

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
open scoped BigOperators
namespace FengLiYangMatching.General
noncomputable section

lemma greedy_fold_avoids {n : ℕ} (z : Fin n) (l : List (Edge n))
    (hl : ∀ e ∈ l, z ∉ e) (F : EdgeSet n) (hz : z ∉ covered F) :
    z ∉ covered (l.foldl (fun F e => if free F e then insert e F else F) F) := by
  induction l generalizing F with
  | nil => exact hz
  | cons e l ih =>
    simp only [List.foldl_cons]
    apply ih (fun f hf => hl f (List.mem_cons_of_mem _ hf))
    by_cases he : free F e
    · rw [if_pos he,covered_insert]
      simpa only [Finset.mem_union,Sym2.mem_toFinset,not_or] using And.intro hz (hl e (by simp))
    · rw [if_neg he]; exact hz

lemma greedy_avoids_deleted {n : ℕ} (z : Fin n) (l : List (Edge n)) :
    z ∉ covered (greedy (l.filter (fun e => z ∉ e))) := by
  apply greedy_fold_avoids z (l.filter (fun e => z ∉ e)) _ ∅ (by simp [covered])
  intro e he
  simpa only [decide_eq_true_eq] using (List.mem_filter.mp he).2

lemma coupling_weight_monotone {n : ℕ} (z : Fin n) (C D : Finset (Fin n))
    (hz : z ∉ D) (hc : CoverCoupling z C D) (ω : Fin n → ℝ)
    (hω : ∀ v, 0 ≤ ω v) (hmax : ∀ v, ω v ≤ ω z) :
    (∑ v ∈ D, ω v) ≤ ∑ v ∈ C, ω v := by
  rcases hc with rfl | ⟨u,(⟨rfl,hu⟩ | ⟨rfl,hu⟩)⟩
  · exact le_rfl
  · by_cases hzu : z = u
    · subst z
      rw [Finset.insert_idem,Finset.sum_insert hu]
      linarith [hω u]
    · rw [Finset.sum_insert (by simp [hzu,hz]),Finset.sum_insert hu]
      linarith [hω u,hω z]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_erase,not_and] using (fun _ => hz))]
    have hh := Finset.sum_erase_add (f:=ω) D hu
    linarith [hmax u]

lemma greedy_weight_monotone {n : ℕ} (z : Fin n) (l : List (Edge n))
    (hl : ∀ e ∈ l, ¬ e.IsDiag) (ω : Fin n → ℝ)
    (hω : ∀ v, 0 ≤ ω v) (hmax : ∀ v, ω v ≤ ω z) :
    (∑ v ∈ covered (greedy (l.filter (fun e => z ∉ e))), ω v) ≤
      ∑ v ∈ covered (greedy l), ω v :=
  coupling_weight_monotone z _ _ (greedy_avoids_deleted z l) (greedy_coupling z l hl) ω hω hmax

lemma weighted_cover_count {n : ℕ} (A B C : Finset (Fin n)) :
    (∑ v ∈ C, ((3:ℝ)*(if v ∈ A then 1 else 0) + 2*(if v ∈ B then 1 else 0))) =
      3*((A ∩ C).card:ℝ)+2*((B ∩ C).card:ℝ) := by
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  have hsum (F : Finset (Fin n)) : (∑ v ∈ C, (if v ∈ F then (1:ℝ) else 0)) = ((F ∩ C).card:ℝ) := by
    have hn : (∑ v ∈ C, if v ∈ F then (1:ℕ) else 0) = (F ∩ C).card := by
      rw [←Finset.card_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter,Finset.mem_inter]
      tauto
    exact_mod_cast hn
  rw [hsum,hsum]

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
open scoped BigOperators
namespace FengLiYangMatching.General
noncomputable section

lemma local_edges_loopless {n : ℕ} (d : Local n) (hd : d.Valid) (r : EdgeSet n) (hr : r ⊆ d.potential)
    (e : Edge n) (he : e ∈ d.base ∨ e ∈ r) : ¬ e.IsDiag := by
  rcases hd with ⟨hx,hbase,hx1Y,hx2Y,hmarks,hcard,hpot⟩
  rcases he with he | he
  · exact (hbase e he).1
  · obtain ⟨x,hx,y,hy,rfl⟩ := hpot e (hr he)
    rw [Sym2.mk_isDiag_iff]
    intro hxy
    rcases Finset.mem_insert.mp hx with hxeq | hxeq
    · exact hx1Y (hxeq ▸ (hxy.symm ▸ hy))
    · have hxeq' : x = d.x2 := Finset.mem_singleton.mp hxeq
      exact hx2Y (hxeq' ▸ (hxy.symm ▸ hy))

lemma local_delete_run {n : ℕ} (d : Local n) (σ : List (Edge n)) (r : EdgeSet n) :
    oneRun d σ r = greedy ((σ.filter (fun e => e ∈ d.base ∨ e ∈ r)).filter (fun e => d.x2 ∉ e)) := by
  unfold oneRun
  congr 1
  rw [List.filter_filter]
  congr 1
  funext e
  by_cases he : e ∈ d.base ∨ e ∈ r <;> by_cases hz : d.x2 ∈ e <;> simp [he,hz]

lemma local_comparison {n : ℕ} (d : Local n) (hd : d.Valid)
    (σ : List (Edge n)) (r : EdgeSet n) (hr : r ⊆ d.potential) :
    3*N d σ r+2*R d σ r ≥ 3*N1 d σ r+2*R1 d σ r := by
  let l := σ.filter (fun e => e ∈ d.base ∨ e ∈ r)
  let A : Finset (Fin n) := {d.x1,d.x2}
  let ω : Fin n → ℝ := fun v => 3*(if v ∈ A then 1 else 0)+2*(if v ∈ d.marked then 1 else 0)
  have hdis : Disjoint A d.marked := by
    rw [Finset.disjoint_left]
    intro v hv hvm
    have hvY := hd.2.2.2.2.1 hvm
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hd.2.2.1 hvY
    · exact hd.2.2.2.1 (Finset.mem_singleton.mp hv ▸ hvY)
  have hbound (v : Fin n) : 0 ≤ ω v ∧ ω v ≤ 3 := by
    dsimp only [ω]
    by_cases hA : v ∈ A
    · have hB : v ∉ d.marked := fun h => Finset.disjoint_left.mp hdis hA h
      norm_num [hA,hB]
    · by_cases hB : v ∈ d.marked <;> norm_num [hA,hB]
  have hwz : ω d.x2 = 3 := by
    have hn : d.x2 ∉ d.marked := fun h => Finset.disjoint_left.mp hdis (by simp [A]) h
    simp [ω,A,hn]
  have hweight := greedy_weight_monotone d.x2 l
    (fun e he => local_edges_loopless d hd r hr e (of_decide_eq_true (List.mem_filter.mp he).2)) ω
    (fun v => (hbound v).1) (fun v => by rw [hwz]; exact (hbound v).2)
  rw [weighted_cover_count A d.marked,weighted_cover_count A d.marked] at hweight
  have hsmall : greedy (l.filter (fun e => d.x2 ∉ e)) = oneRun d σ r := (local_delete_run d σ r).symm
  have hbig : greedy l = localRun d σ r := rfl
  rw [hsmall,hbig] at hweight
  have hz : d.x2 ∉ covered (oneRun d σ r) := by
    rw [←hsmall]
    exact greedy_avoids_deleted d.x2 l
  have hpair : A ∩ covered (oneRun d σ r) = {d.x1} ∩ covered (oneRun d σ r) := by
    ext v
    simp only [A,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hv,hvc⟩
      rcases hv with hv | rfl
      · exact ⟨hv,hvc⟩
      · exact (hz hvc).elim
    · rintro ⟨rfl,hvc⟩
      exact ⟨Or.inl rfl,hvc⟩
  rw [hpair] at hweight
  exact hweight

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

lemma local_order_loopless {n : ℕ} (d : Local n) (hd : d.Valid) (σ : List (Edge n))
    (hσ : σ.Perm (d.base ∪ d.potential).toList) : ∀ e ∈ σ, ¬ e.IsDiag := by
  intro e he
  have hm := Finset.mem_toList.mp (hσ.mem_iff.mp he)
  exact local_edges_loopless d hd d.potential (Finset.Subset.refl _) e (Finset.mem_union.mp hm)

lemma oneRun_filtered {n : ℕ} (d : Local n) (σ : List (Edge n)) (r : EdgeSet n) :
    oneRun d σ r = greedy ((σ.filter (fun e => d.x2 ∉ e)).filter
      (fun e => e ∈ d.base ∨ e ∈ r.filter (fun e => d.x2 ∉ e))) := by
  unfold oneRun
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  by_cases hx : d.x2 ∈ e <;> by_cases hb : e ∈ d.base <;> by_cases hr : e ∈ r <;> simp [hx,hb,hr]

lemma baseRun_filtered {n : ℕ} (d : Local n) (hd : d.Valid) (σ : List (Edge n)) :
    baseRun d σ = greedy ((σ.filter (fun e => d.x2 ∉ e)).filter (fun e => e ∈ d.base)) := by
  unfold baseRun
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  by_cases hb : e ∈ d.base
  · have hx := (hd.2.1 e hb).2.2
    simp [hb,hx]
  · simp [hb]

lemma single_reference_full_coin_bound {n : ℕ} (d : Local n) (hd : d.Valid)
    (σ : List (Edge n)) (hσ : σ.Perm (d.base ∪ d.potential).toList)
    (y : Fin n) (hy : y ∈ d.Y) (href : s(d.x1,y) ∈ d.potential)
    (r : EdgeSet n) (hr : r ⊆ d.potential) (hnot : s(d.x1,y) ∉ r)
    (q : ℝ) (hq : 5/8 ≤ q) (hq1 : q ≤ 1) :
    q*(3*N d σ (insert s(d.x1,y) r)+2*count {y} (localRun d σ (insert s(d.x1,y) r)))+
    (1-q)*(3*N d σ r+2*count {y} (localRun d σ r))+count {y} (baseRun d σ) ≥ 3 := by
  let σ' := σ.filter (fun e => d.x2 ∉ e)
  let F := r.filter (fun e => d.x2 ∉ e)
  have hxy : d.x1 ≠ y := fun hh => hd.2.2.1 (hh ▸ hy)
  have hx2y : d.x2 ≠ y := fun hh => hd.2.2.2.1 (hh ▸ hy)
  have hx2ref : d.x2 ∉ s(d.x1,y) := by
    simp only [Sym2.mem_iff,not_or]
    exact ⟨hd.1.symm,hx2y⟩
  have hrefσ : s(d.x1,y) ∈ σ' := by
    apply List.mem_filter.mpr
    refine ⟨hσ.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_union_right _ href)),?_⟩
    simpa only [decide_eq_true_eq] using hx2ref
  have hB : ∀ e ∈ d.base, d.x1 ∉ e := fun e he => (hd.2.1 e he).2.1
  have hF : ∀ e ∈ F, d.x1 ∈ e := by
    intro e he
    obtain ⟨her,heNot⟩ := Finset.mem_filter.mp he
    obtain ⟨x,hx,z,hz,rfl⟩ := hd.2.2.2.2.2.2 e (hr her)
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · have hx' : x = d.x2 := Finset.mem_singleton.mp hx
      exact (heNot (by simp [hx'])).elim
  have hFnot : s(d.x1,y) ∉ F := fun hh => hnot (Finset.mem_filter.mp hh).1
  have hloop : ∀ e ∈ σ', ¬ e.IsDiag := fun e he => local_order_loopless d hd σ hσ e (List.mem_of_mem_filter he)
  have hcore := one_reference_coin_bound d.x1 y hxy σ' hloop hrefσ d.base F hB hF hFnot q (by linarith) hq1
  have hplus : (insert s(d.x1,y) r).filter (fun e => d.x2 ∉ e) = insert s(d.x1,y) F := by
    simp only [Finset.filter_insert,hx2ref,not_false_eq_true,↓reduceIte,F]
  have heq0 : greedy (σ'.filter (fun e => e ∈ d.base ∨ e ∈ F)) = oneRun d σ r :=
    (oneRun_filtered d σ r).symm
  have heqplus : greedy (σ'.filter (fun e => e ∈ d.base ∨ e ∈ insert s(d.x1,y) F)) = oneRun d σ (insert s(d.x1,y) r) := by
    rw [←hplus]
    exact (oneRun_filtered d σ _).symm
  have heqB : greedy (σ'.filter (fun e => e ∈ d.base)) = baseRun d σ := (baseRun_filtered d hd σ).symm
  rw [heq0,heqplus,heqB] at hcore
  let d' : Local n := {d with marked := {y}}
  have hd' : d'.Valid := by
    refine ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,?_,?_,hd.2.2.2.2.2.2⟩
    · intro v hv; exact Finset.mem_singleton.mp hv ▸ hy
    · simp [d']
  have hrplus : insert s(d.x1,y) r ⊆ d.potential := Finset.insert_subset_iff.mpr ⟨href,hr⟩
  have hcmp := local_comparison d' hd' σ r hr
  have hcmpplus := local_comparison d' hd' σ (insert s(d.x1,y) r) hrplus
  change 3*N d σ r+2*count {y} (localRun d σ r) ≥
    3*count {d.x1} (oneRun d σ r)+2*count {y} (oneRun d σ r) at hcmp
  change 3*N d σ (insert s(d.x1,y) r)+2*count {y} (localRun d σ (insert s(d.x1,y) r)) ≥
    3*count {d.x1} (oneRun d σ (insert s(d.x1,y) r))+2*count {y} (oneRun d σ (insert s(d.x1,y) r)) at hcmpplus
  have hp := mul_le_mul_of_nonneg_left hcmpplus (show 0 ≤ q by linarith)
  have hm := mul_le_mul_of_nonneg_left hcmp (show 0 ≤ 1-q by linarith)
  linarith

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
namespace FengLiYangMatching.General
noncomputable section

def swapLocal {n : ℕ} (d : Local n) : Local n := {d with x1 := d.x2,x2 := d.x1}

lemma swapLocal_valid {n : ℕ} (d : Local n) (hd : d.Valid) : (swapLocal d).Valid := by
  refine ⟨hd.1.symm,?_,hd.2.2.2.1,hd.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2.1,?_⟩
  · intro e he
    have hh := hd.2.1 e he
    exact ⟨hh.1,hh.2.2,hh.2.1⟩
  · intro e he
    obtain ⟨x,hx,y,hy,hxy⟩ := hd.2.2.2.2.2.2 e he
    refine ⟨x,?_,y,hy,hxy⟩
    simpa only [swapLocal,Finset.pair_comm] using hx

lemma N_swapLocal {n : ℕ} (d : Local n) (σ : List (Edge n)) (r : EdgeSet n) :
    N (swapLocal d) σ r = N d σ r := by
  change count {d.x2,d.x1} (localRun d σ r) = count {d.x1,d.x2} (localRun d σ r)
  exact congrArg (fun A => count A (localRun d σ r)) (Finset.pair_comm _ _)

lemma single_reference_any_coin_bound {n : ℕ} (d : Local n) (hd : d.Valid)
    (σ : List (Edge n)) (hσ : σ.Perm (d.base ∪ d.potential).toList)
    (x y : Fin n) (hx : x ∈ ({d.x1,d.x2} : Finset (Fin n))) (hy : y ∈ d.Y) (href : s(x,y) ∈ d.potential)
    (r : EdgeSet n) (hr : r ⊆ d.potential) (hnot : s(x,y) ∉ r)
    (q : ℝ) (hq : 5/8 ≤ q) (hq1 : q ≤ 1) :
    q*(3*N d σ (insert s(x,y) r)+2*count {y} (localRun d σ (insert s(x,y) r)))+
    (1-q)*(3*N d σ r+2*count {y} (localRun d σ r))+count {y} (baseRun d σ) ≥ 3 := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact single_reference_full_coin_bound d hd σ hσ y hy href r hr hnot q hq hq1
  · have hx' : x = d.x2 := Finset.mem_singleton.mp hx
    subst x
    have hh := single_reference_full_coin_bound (swapLocal d) (swapLocal_valid d hd) σ hσ y hy href r hr hnot q hq hq1
    rw [N_swapLocal,N_swapLocal] at hh
    convert! hh using 1

end
end FengLiYangMatching.General
open Finset Classical
open scoped BigOperators
namespace FengLiYangMatching.General
noncomputable section

def bernWeight {α : Type*} [DecidableEq α] (E : Finset α) (q : ℝ) (r : Finset α) : ℝ :=
  ∏ e ∈ E, if e ∈ r then q else 1-q

lemma bernWeight_nonneg {α : Type*} [DecidableEq α] (E : Finset α) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (r : Finset α) : 0 ≤ bernWeight E q r := by
  apply Finset.prod_nonneg
  intro e he
  split_ifs <;> linarith

lemma bernWeight_insert_selected {α : Type*} [DecidableEq α] (E : Finset α) (e : α) (he : e ∉ E)
    (q : ℝ) (r : Finset α) : bernWeight (insert e E) q (insert e r) = q*bernWeight E q r := by
  unfold bernWeight
  rw [Finset.prod_insert he]
  simp only [Finset.mem_insert_self,↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro f hf
  have hfe : f ≠ e := fun h => he (h ▸ hf)
  simp only [Finset.mem_insert,hfe,false_or]

lemma bernWeight_insert_unselected {α : Type*} [DecidableEq α] (E : Finset α) (e : α) (he : e ∉ E)
    (q : ℝ) (r : Finset α) (hr : r ⊆ E) : bernWeight (insert e E) q r = (1-q)*bernWeight E q r := by
  unfold bernWeight
  rw [Finset.prod_insert he,if_neg (fun h => he (hr h))]

lemma bernoulli_sum_insert {α : Type*} [DecidableEq α] (E : Finset α) (e : α) (he : e ∉ E)
    (q : ℝ) (f : Finset α → ℝ) :
    (∑ r ∈ (insert e E).powerset, bernWeight (insert e E) q r*f r) =
      ∑ r ∈ E.powerset, bernWeight E q r*(q*f (insert e r)+(1-q)*f r) := by
  have hdis : Disjoint E.powerset (E.powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro r hr hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi
    exact he ((Finset.mem_powerset.mp hr) (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (fun r : Finset α => insert e r) (↑E.powerset : Set (Finset α)) := by
    intro r hr s hs h
    have h' := congrArg (fun r : Finset α => r.erase e) h
    have her : e ∉ r := fun hh => he (Finset.mem_powerset.mp hr hh)
    have hes : e ∉ s := fun hh => he (Finset.mem_powerset.mp hs hh)
    simpa only [Finset.erase_insert her,Finset.erase_insert hes] using h'
  rw [Finset.powerset_insert,Finset.sum_union hdis,Finset.sum_image hinj]
  have hfalse : (∑ r ∈ E.powerset, bernWeight (insert e E) q r*f r) =
      ∑ r ∈ E.powerset, (1-q)*bernWeight E q r*f r := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [bernWeight_insert_unselected E e he q r (Finset.mem_powerset.mp hr)]
  have htrue : (∑ r ∈ E.powerset, bernWeight (insert e E) q (insert e r)*f (insert e r)) =
      ∑ r ∈ E.powerset, q*bernWeight E q r*f (insert e r) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [bernWeight_insert_selected E e he]
  rw [hfalse,htrue,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  ring

lemma bernoulli_weights_sum {α : Type*} [DecidableEq α] (E : Finset α) (q : ℝ) :
    (∑ r ∈ E.powerset, bernWeight E q r) = 1 := by
  induction E using Finset.induction_on with
  | empty => simp [bernWeight]
  | @insert e E he ih =>
    have hh := bernoulli_sum_insert E e he q (fun _ => 1)
    simpa only [mul_one,sub_add_cancel,one_mul] using hh.trans (by simpa only [add_sub_cancel, mul_one] using ih)

lemma bernoulli_single_coin_bound {α : Type*} [DecidableEq α] (E : Finset α) (e : α) (he : e ∈ E)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Finset α → ℝ) (K : ℝ)
    (hbound : ∀ r ⊆ E.erase e, q*f (insert e r)+(1-q)*f r ≥ K) :
    (∑ r ∈ E.powerset, bernWeight E q r*f r) ≥ K := by
  have hh := bernoulli_sum_insert (E.erase e) e (Finset.notMem_erase e E) q f
  rw [Finset.insert_erase he] at hh
  rw [hh]
  calc
    K = ∑ r ∈ (E.erase e).powerset, bernWeight (E.erase e) q r*K := by rw [←Finset.sum_mul,bernoulli_weights_sum,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left
      (hbound r (Finset.mem_powerset.mp hr)) (bernWeight_nonneg _ q hq0 hq1 r))

lemma bernoulli_const_bound {α : Type*} [DecidableEq α] (E : Finset α)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Finset α → ℝ) (K : ℝ)
    (hbound : ∀ r ⊆ E, K ≤ f r) : K ≤ ∑ r ∈ E.powerset, bernWeight E q r*f r := by
  calc
    K = ∑ r ∈ E.powerset, bernWeight E q r*K := by rw [←Finset.sum_mul,bernoulli_weights_sum,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left
      (hbound r (Finset.mem_powerset.mp hr)) (bernWeight_nonneg E q hq0 hq1 r))

lemma bernoulli_add_const {α : Type*} [DecidableEq α] (E : Finset α)
    (q : ℝ) (f : Finset α → ℝ) (K : ℝ) :
    (∑ r ∈ E.powerset, bernWeight E q r*(f r+K)) = (∑ r ∈ E.powerset, bernWeight E q r*f r)+K := by
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,bernoulli_weights_sum,one_mul]

lemma bernoulli_nonempty_bound {α : Type*} [DecidableEq α] (E : Finset α)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Finset α → ℝ) (K : ℝ)
    (hf0 : f ∅ = 0) (hbound : ∀ r ⊆ E, r ≠ ∅ → K ≤ f r) :
    K*(1-(1-q)^E.card) ≤ ∑ r ∈ E.powerset, bernWeight E q r*f r := by
  have hempty : (∅ : Finset α) ∈ E.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hw := Finset.sum_erase_add (f:=fun r => bernWeight E q r) E.powerset hempty
  rw [bernoulli_weights_sum] at hw
  have hf := Finset.sum_erase_add (f:=fun r => bernWeight E q r*f r) E.powerset hempty
  rw [hf0,mul_zero,add_zero] at hf
  have hsum := Finset.sum_le_sum (s:=E.powerset.erase ∅) (fun r hr =>
    mul_le_mul_of_nonneg_left
      (hbound r (Finset.mem_powerset.mp (Finset.mem_erase.mp hr).2) (Finset.mem_erase.mp hr).1)
      (bernWeight_nonneg E q hq0 hq1 r))
  rw [←Finset.sum_mul,hf] at hsum
  have hweight : bernWeight E q ∅ = (1-q)^E.card := by simp [bernWeight]
  rw [hweight] at hw
  have hmass : (∑ x ∈ E.powerset.erase ∅, bernWeight E q x) = 1-(1-q)^E.card := eq_sub_of_add_eq hw
  rw [hmass] at hsum
  simpa only [mul_comm] using hsum

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
open scoped BigOperators
namespace FengLiYangMatching.General
noncomputable section

lemma orders_nonempty {n : ℕ} (d : Local n) : (orders d).Nonempty := by
  refine ⟨(d.base ∪ d.potential).toList,?_⟩
  simpa only [orders,List.mem_toFinset,List.mem_permutations] using (List.Perm.refl (d.base ∪ d.potential).toList)

lemma order_mem_perm {n : ℕ} (d : Local n) (σ : List (Edge n)) (hσ : σ ∈ orders d) :
    σ.Perm (d.base ∪ d.potential).toList := by simpa only [orders,List.mem_toFinset,List.mem_permutations] using hσ

lemma markedMean_add {n : ℕ} (d : Local n) (q : ℝ) (fixed : EdgeSet n)
    (f g : List (Edge n) → EdgeSet n → ℝ) :
    markedMean d q fixed (fun σ r => f σ r+g σ r) = markedMean d q fixed f+markedMean d q fixed g := by
  unfold markedMean
  simp only [mul_add,Finset.sum_add_distrib,add_div]

lemma markedMean_mono {n : ℕ} (d : Local n) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (fixed : EdgeSet n)
    (f g : List (Edge n) → EdgeSet n → ℝ) (hfg : ∀ σ r, f σ r ≤ g σ r) :
    markedMean d q fixed f ≤ markedMean d q fixed g := by
  unfold markedMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro σ hσ
  apply Finset.sum_le_sum
  intro r hr
  exact mul_le_mul_of_nonneg_left (hfg σ (fixed ∪ r)) (bernWeight_nonneg (markedPotential d) q hq0 hq1 r)

lemma markedMean_baseline {n : ℕ} (d : Local n) (q : ℝ) (fixed : EdgeSet n) (y : Fin n) :
    markedMean d q fixed (fun σ r => count {y} (baseRun d σ)) = mu d y := by
  unfold markedMean mu
  congr 1
  apply Finset.sum_congr rfl
  intro σ hσ
  change (∑ r ∈ (markedPotential d).powerset, bernWeight (markedPotential d) q r * count {y} (baseRun d σ)) = _
  rw [←Finset.sum_mul,bernoulli_weights_sum,one_mul]

lemma markedMean_one_reference {n : ℕ} (d : Local n) (hd : d.Valid) (fixed : EdgeSet n)
    (hfixed : fixed ⊆ d.potential) (hmarked : Disjoint fixed (markedPotential d))
    (q : ℝ) (hq : 5/8 ≤ q) (hq1 : q ≤ 1) (x y : Fin n)
    (hx : x ∈ ({d.x1,d.x2} : Finset (Fin n))) (hy : y ∈ d.marked) (href : s(x,y) ∈ d.potential) :
    markedMean d q fixed (fun σ r => 3*N d σ r+2*count {y} (localRun d σ r)+count {y} (baseRun d σ)) ≥ 3 := by
  let E := markedPotential d
  have hrefE : s(x,y) ∈ E := Finset.mem_filter.mpr ⟨href,y,hy,by simp⟩
  have hY : y ∈ d.Y := hd.2.2.2.2.1 hy
  have hinner (σ : List (Edge n)) (hσ : σ ∈ orders d) :
      (∑ r ∈ E.powerset, bernWeight E q r*(3*N d σ (fixed ∪ r)+
        2*count {y} (localRun d σ (fixed ∪ r))+count {y} (baseRun d σ))) ≥ 3 := by
    apply bernoulli_single_coin_bound E s(x,y) hrefE q (by linarith) hq1
    intro r hr
    have hrE : r ⊆ E := hr.trans (Finset.erase_subset _ _)
    have hF : fixed ∪ r ⊆ d.potential := Finset.union_subset hfixed (hrE.trans (Finset.filter_subset _ _))
    have hnotF : s(x,y) ∉ fixed ∪ r := by
      intro hh
      rcases Finset.mem_union.mp hh with hh | hh
      · exact Finset.disjoint_left.mp hmarked hh hrefE
      · exact (Finset.mem_erase.mp (hr hh)).1 rfl
    have hh := single_reference_any_coin_bound d hd σ (order_mem_perm d σ hσ) x y hx hY href
      (fixed ∪ r) hF hnotF q hq hq1
    simp only [Finset.union_insert] at *
    nlinarith
  have hsum := Finset.sum_le_sum (s:=orders d) (fun σ hσ => hinner σ hσ)
  have hpos : (0:ℝ) < (orders d).card := by exact_mod_cast Finset.card_pos.mpr (orders_nonempty d)
  change (∑ σ ∈ orders d, ∑ r ∈ E.powerset, bernWeight E q r*(3*N d σ (fixed ∪ r)+
      2*count {y} (localRun d σ (fixed ∪ r))+count {y} (baseRun d σ))) / (orders d).card ≥ 3
  apply (le_div_iff₀ hpos).mpr
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using hsum

lemma count_union {n : ℕ} (A B : Finset (Fin n)) (hd : Disjoint A B) (F : EdgeSet n) :
    count (A ∪ B) F = count A F+count B F := by
  unfold count
  rw [Finset.union_inter_distrib_right,Finset.card_union_of_disjoint]
  · simp only [Nat.cast_add]
  · rw [Finset.disjoint_left]
    intro v hv hv'
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv').1

lemma two_reference_weak_bound {n : ℕ} (d : Local n) (hd : d.Valid) (fixed : EdgeSet n)
    (hfixed : fixed ⊆ d.potential) (hmarked : Disjoint fixed (markedPotential d))
    (q : ℝ) (hq : 5/8 ≤ q) (hq1 : q ≤ 1) (yi yj : Fin n) (hne : yi ≠ yj)
    (hmarks : d.marked = {yi,yj}) (hedge : ∃ x ∈ ({d.x1,d.x2} : Finset (Fin n)), s(x,yi) ∈ d.potential) :
    markedMean d q fixed (fun σ r => 3*N d σ r+2*R d σ r+K d σ) ≥ 3+mu d yj := by
  obtain ⟨x,hx,href⟩ := hedge
  have hyi : yi ∈ d.marked := by rw [hmarks]; simp
  have hlow := markedMean_one_reference d hd fixed hfixed hmarked q hq hq1 x yi hx hyi href
  let f : List (Edge n) → EdgeSet n → ℝ := fun σ r => 3*N d σ r+2*count {yi} (localRun d σ r)+count {yi} (baseRun d σ)
  let g : List (Edge n) → EdgeSet n → ℝ := fun σ r => count {yj} (baseRun d σ)
  have hpair (F : EdgeSet n) : count d.marked F = count {yi} F+count {yj} F := by
    rw [hmarks]
    simpa only [Finset.singleton_union] using count_union {yi} {yj} (by simp [hne]) F
  have hm := markedMean_mono d q (by linarith) hq1 fixed (fun σ r => f σ r+g σ r)
    (fun σ r => 3*N d σ r+2*R d σ r+K d σ) (fun σ r => by
      dsimp only [f,g,R,K]
      rw [hpair,hpair]
      linarith [count_nonneg {yj} (localRun d σ r)])
  rw [markedMean_add,markedMean_baseline] at hm
  linarith

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
open scoped BigOperators
namespace FengLiYangMatching.General
noncomputable section

lemma localRun_union_unselected {n : ℕ} (d : Local n) (σ : List (Edge n)) (F r : EdgeSet n)
    (hrB : Disjoint r d.base) (hrF : Disjoint r F)
    (hnot : ∀ e ∈ r, e ∉ localRun d σ (F ∪ r)) : localRun d σ (F ∪ r) = localRun d σ F := by
  let l := σ.filter (fun e => e ∈ d.base ∨ e ∈ F ∪ r)
  have hh := greedy_skip_unselected l (fun e => e ∈ r) (fun e he her => hnot e her)
  change greedy l = localRun d σ F
  rw [hh]
  unfold localRun
  dsimp only [l]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  by_cases her : e ∈ r
  · have heb : e ∉ d.base := fun h => Finset.disjoint_left.mp hrB her h
    have hef : e ∉ F := fun h => Finset.disjoint_left.mp hrF her h
    simp [her,heb,hef]
  · simp [her]

lemma count_ge_one {n : ℕ} (A : Finset (Fin n)) (F : EdgeSet n) (v : Fin n)
    (hvA : v ∈ A) (hvF : v ∈ covered F) : (1:ℝ) ≤ count A F := by
  unfold count
  exact_mod_cast (Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨hvA,hvF⟩⟩ : 0 < (A ∩ covered F).card)

lemma N_pair {n : ℕ} (d : Local n) (hd : d.Valid) (σ : List (Edge n)) (r : EdgeSet n) :
    N d σ r = count {d.x1} (localRun d σ r)+count {d.x2} (localRun d σ r) := by
  simpa only [N,Finset.singleton_union] using count_union {d.x1} {d.x2} (by simp [hd.1]) (localRun d σ r)

lemma selected_reference_score {n : ℕ} (d : Local n) (σ : List (Edge n)) (r : EdgeSet n)
    (x y : Fin n) (hx : x ∈ ({d.x1,d.x2} : Finset (Fin n))) (he : s(x,y) ∈ localRun d σ r) :
    (5:ℝ) ≤ 3*N d σ r+2*count {y} (localRun d σ r) := by
  have hxCov : x ∈ covered (localRun d σ r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,s(x,y),he,by simp⟩
  have hyCov : y ∈ covered (localRun d σ r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,s(x,y),he,by simp⟩
  have hN := count_ge_one {d.x1,d.x2} (localRun d σ r) x hx hxCov
  rw [count_singleton,if_pos hyCov]
  change 1 ≤ N d σ r at hN
  linarith

lemma retained_reference_blocks {n : ℕ} (d : Local n) (σ : List (Edge n)) (F r : EdgeSet n)
    (x y : Fin n) (hrefσ : s(x,y) ∈ σ) (href : s(x,y) ∈ r)
    (hx : x ∉ covered (localRun d σ F)) (hy : y ∉ covered (localRun d σ F)) :
    localRun d σ (F ∪ r) ≠ localRun d σ F := by
  intro hh
  have hseen : s(x,y) ∈ σ.filter (fun e => e ∈ d.base ∨ e ∈ F ∪ r) :=
    List.mem_filter.mpr ⟨hrefσ,by simp [href]⟩
  have hb := greedy_blocks_seen _ _ hseen
  apply hb
  change free (localRun d σ (F ∪ r)) s(x,y)
  rw [hh]
  intro v hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
open scoped BigOperators
namespace FengLiYangMatching.General
noncomputable section

lemma two_reference_pointwise {n : ℕ} (d : Local n) (hd : d.Valid)
    (σ : List (Edge n)) (hσ : σ.Perm (d.base ∪ d.potential).toList)
    (y : Fin n) (hy : y ∈ d.Y) (href1 : s(d.x1,y) ∈ d.potential) (href2 : s(d.x2,y) ∈ d.potential)
    (F : EdgeSet n) (hF : F ⊆ d.potential)
    (hdis : Disjoint F ({s(d.x1,y),s(d.x2,y)} : EdgeSet n))
    (q : ℝ) (hq : 5/8 ≤ q) (hq1 : q ≤ 1) :
    (∑ r ∈ ({s(d.x1,y),s(d.x2,y)} : EdgeSet n).powerset,
      bernWeight {s(d.x1,y),s(d.x2,y)} q r*(3*N d σ (F ∪ r)+2*count {y} (localRun d σ (F ∪ r))+
        2*count {y} (baseRun d σ))) ≥ 4 := by
  let E : EdgeSet n := {s(d.x1,y),s(d.x2,y)}
  let C0 := localRun d σ F
  let S : EdgeSet n → ℝ := fun r => 3*N d σ (F ∪ r)+2*count {y} (localRun d σ (F ∪ r))
  let K := count {y} (baseRun d σ)
  have hq0 : 0 ≤ q := by linarith
  have hE : E ⊆ d.potential := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact href1
    · exact Finset.mem_singleton.mp he ▸ href2
  have href (x : Fin n) (hx : x ∈ ({d.x1,d.x2} : Finset (Fin n))) : s(x,y) ∈ E := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [E]
    · have hh := Finset.mem_singleton.mp hx; subst x; simp [E]
  have hEc (e : Edge n) (he : e ∈ E) : ∃ x ∈ ({d.x1,d.x2} : Finset (Fin n)), e = s(x,y) := by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨d.x1,by simp,rfl⟩
    · exact ⟨d.x2,by simp,Finset.mem_singleton.mp he⟩
  have hpot (r : EdgeSet n) (hr : r ⊆ E) : F ∪ r ⊆ d.potential := Finset.union_subset hF (hr.trans hE)
  have hEB : Disjoint E d.base := by
    rw [Finset.disjoint_left]
    intro e he hb
    obtain ⟨x,hx,rfl⟩ := hEc e he
    have hnx : x ∉ s(x,y) := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hd.2.1 _ hb).2.1
      · exact Finset.mem_singleton.mp hx ▸ (hd.2.1 _ hb).2.2
    exact hnx (by simp)
  have hscoreEq (r : EdgeSet n) (heq : localRun d σ (F ∪ r) = C0) : S r = S ∅ := by
    dsimp only [S,N]
    simp only [Finset.union_empty,heq]
    rfl
  have hnew (r : EdgeSet n) (hr : r ⊆ E) : localRun d σ (F ∪ r) = C0 ∨ 5 ≤ S r := by
    by_cases hh : ∃ e ∈ r, e ∈ localRun d σ (F ∪ r)
    · obtain ⟨e,he,heC⟩ := hh
      obtain ⟨x,hx,rfl⟩ := hEc e (hr he)
      exact Or.inr (selected_reference_score d σ (F ∪ r) x y hx heC)
    · left
      apply localRun_union_unselected d σ F r
      · exact hEB.mono_left hr
      · exact hdis.symm.mono_left hr
      · intro e he heC; exact hh ⟨e,he,heC⟩
  have hforce (r : EdgeSet n) (hr : r ⊆ E) (x : Fin n) (hx : x ∈ ({d.x1,d.x2} : Finset (Fin n)))
      (he : s(x,y) ∈ r) (hx0 : x ∉ covered C0) (hy0 : y ∉ covered C0) : 5 ≤ S r := by
    rcases hnew r hr with hh | hh
    · have heσ : s(x,y) ∈ σ := hσ.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_union_right _ (hE (hr he))))
      exact (retained_reference_blocks d σ F r x y heσ he hx0 hy0 hh).elim
    · exact hh
  have hs0 : S ∅ = 3*((if d.x1 ∈ covered C0 then (1:ℝ) else 0)+
      (if d.x2 ∈ covered C0 then 1 else 0))+2*(if y ∈ covered C0 then 1 else 0) := by
    dsimp only [S]
    rw [Finset.union_empty,N_pair d hd σ F,count_singleton,count_singleton,count_singleton]
  change (∑ r ∈ E.powerset, bernWeight E q r*(S r+2*K)) ≥ 4
  by_cases hk : y ∈ covered (baseRun d σ)
  · have hK : K = 1 := by simp only [K,count_singleton,hk,↓reduceIte]
    apply bernoulli_const_bound E q hq0 hq1 _ 4
    intro r hr
    by_cases h1 : d.x1 ∈ covered (localRun d σ (F ∪ r))
    · have hn := count_ge_one {d.x1,d.x2} (localRun d σ (F ∪ r)) d.x1 (by simp) h1
      have hyN := count_nonneg {y} (localRun d σ (F ∪ r))
      change 1 ≤ N d σ (F ∪ r) at hn
      dsimp only [S]; rw [hK]; linarith
    · by_cases h2 : d.x2 ∈ covered (localRun d σ (F ∪ r))
      · have hn := count_ge_one {d.x1,d.x2} (localRun d σ (F ∪ r)) d.x2 (by simp) h2
        have hyN := count_nonneg {y} (localRun d σ (F ∪ r))
        change 1 ≤ N d σ (F ∪ r) at hn
        dsimp only [S]; rw [hK]; linarith
      · have hsame := localRun_no_endpoints d hd σ (F ∪ r) (hpot r hr) h1 h2
        have hyC : y ∈ covered (localRun d σ (F ∪ r)) := by rw [hsame]; exact hk
        have hn : 0 ≤ N d σ (F ∪ r) := count_nonneg _ _
        dsimp only [S]; rw [hK,count_singleton,if_pos hyC]; linarith
  · have hK : K = 0 := by simp only [K,count_singleton,hk,↓reduceIte]
    simp only [hK,mul_zero,add_zero]
    have hhigh (h0 : 5 ≤ S ∅) : (4:ℝ) ≤ ∑ r ∈ E.powerset, bernWeight E q r*S r := by
      have hh := bernoulli_const_bound E q hq0 hq1 S 5 (fun r hr => by
        rcases hnew r hr with hh | hh
        · rw [hscoreEq r hh]; exact h0
        · exact hh)
      linarith
    have hlow (x : Fin n) (hx : x ∈ ({d.x1,d.x2} : Finset (Fin n)))
        (hx0 : x ∉ covered C0) (hy0 : y ∉ covered C0) (h0 : S ∅ = 3) :
        (4:ℝ) ≤ ∑ r ∈ E.powerset, bernWeight E q r*S r := by
      apply bernoulli_single_coin_bound E s(x,y) (href x hx) q hq0 hq1 S 4
      intro r hr
      have hrE : r ⊆ E := hr.trans (Finset.erase_subset _ _)
      have hplus := hforce (insert s(x,y) r) (Finset.insert_subset_iff.mpr ⟨href x hx,hrE⟩)
        x hx (Finset.mem_insert_self _ _) hx0 hy0
      have hz : 3 ≤ S r := by
        rcases hnew r hrE with hh | hh
        · rw [hscoreEq r hh,h0]
        · linarith
      have hp := mul_le_mul_of_nonneg_left hplus hq0
      have hm := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1-q by linarith)
      linarith
    by_cases h1 : d.x1 ∈ covered C0
    · by_cases h2 : d.x2 ∈ covered C0
      · apply hhigh
        rw [hs0]
        simp only [h1,h2,↓reduceIte]
        split_ifs <;> norm_num
      · by_cases hy0 : y ∈ covered C0
        · apply hhigh
          rw [hs0]
          norm_num [h1,h2,hy0]
        · apply hlow d.x2 (by simp) h2 hy0
          rw [hs0]
          norm_num [h1,h2,hy0]
    · by_cases h2 : d.x2 ∈ covered C0
      · by_cases hy0 : y ∈ covered C0
        · apply hhigh
          rw [hs0]
          norm_num [h1,h2,hy0]
        · apply hlow d.x1 (by simp) h1 hy0
          rw [hs0]
          norm_num [h1,h2,hy0]
      · have hsame := localRun_no_endpoints d hd σ F hF h1 h2
        have hy0 : y ∉ covered C0 := by
          change y ∉ covered (localRun d σ F)
          rw [hsame]
          exact hk
        have h0 : S ∅ = 0 := by rw [hs0]; norm_num [h1,h2,hy0]
        have hbound : ∀ r ⊆ E, r ≠ ∅ → (5:ℝ) ≤ S r := by
          intro r hr hn
          obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hn
          obtain ⟨x,hx,hex⟩ := hEc e (hr he)
          have hx0 : x ∉ covered C0 := by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h1
            · exact Finset.mem_singleton.mp hx ▸ h2
          apply hforce r hr x hx
          · exact hex ▸ he
          · exact hx0
          · exact hy0
        have hh := bernoulli_nonempty_bound E q hq0 hq1 S 5 h0 hbound
        have hne : s(d.x1,y) ≠ s(d.x2,y) := by
          intro he
          rcases Sym2.eq_iff.mp he with he | he
          · exact hd.1 he.1
          · exact hd.1 (he.1.trans he.2)
        have hcard : E.card = 2 := by simp [E,hne]
        rw [hcard] at hh
        have hquad : 0 ≤ (q-5/8)*(1-q) := mul_nonneg (by linarith) (by linarith)
        nlinarith

end
end FengLiYangMatching.General
open MeasureTheory Finset Classical
open scoped BigOperators
namespace FengLiYangMatching.General
noncomputable section

lemma markedPotential_shared {n : ℕ} (d : Local n) (hd : d.Valid)
    (y1 y2 : Fin n) (hmarks : d.marked = {y1,y2})
    (honly : ∀ x ∈ ({d.x1,d.x2} : Finset (Fin n)), ∀ y ∈ ({y1,y2} : Finset (Fin n)),
      s(x,y) ∈ d.potential ↔ y = y2) :
    markedPotential d = {s(d.x1,y2),s(d.x2,y2)} := by
  have hy2 : y2 ∈ d.marked := by rw [hmarks]; simp
  have href1 : s(d.x1,y2) ∈ d.potential := (honly d.x1 (by simp) y2 (by simp)).mpr rfl
  have href2 : s(d.x2,y2) ∈ d.potential := (honly d.x2 (by simp) y2 (by simp)).mpr rfl
  ext e
  constructor
  · intro he
    obtain ⟨he,y,hy,hye⟩ := Finset.mem_filter.mp he
    obtain ⟨x,hx,z,hz,rfl⟩ := hd.2.2.2.2.2.2 e he
    have hxNotY : x ∉ d.Y := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hd.2.2.1
      · exact Finset.mem_singleton.mp hx ▸ hd.2.2.2.1
    have hyY := hd.2.2.2.2.1 hy
    have hyz : y = z := by
      rcases Sym2.mem_iff.mp hye with hyx | hyz
      · exact (hxNotY (hyx ▸ hyY)).elim
      · exact hyz
    have hzM : z ∈ ({y1,y2} : Finset (Fin n)) := by rw [←hmarks]; exact hyz ▸ hy
    have hz2 : z = y2 := (honly x hx z hzM).mp he
    rw [hz2]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simp [Finset.mem_singleton.mp hx]
  · intro he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_filter.mpr ⟨href1,y2,hy2,by simp⟩
    · have he' := Finset.mem_singleton.mp he
      subst e
      exact Finset.mem_filter.mpr ⟨href2,y2,hy2,by simp⟩

lemma shared_reference_core {n : ℕ} (d : Local n) (hd : d.Valid) (fixed : EdgeSet n)
    (hfixed : fixed ⊆ d.potential) (hmarked : Disjoint fixed (markedPotential d))
    (q : ℝ) (hq : 5/8 ≤ q) (hq1 : q ≤ 1) (y1 y2 : Fin n) (hmarks : d.marked = {y1,y2})
    (honly : ∀ x ∈ ({d.x1,d.x2} : Finset (Fin n)), ∀ y ∈ ({y1,y2} : Finset (Fin n)),
      s(x,y) ∈ d.potential ↔ y = y2) :
    markedMean d q fixed (fun σ r => 3*N d σ r+2*count {y2} (localRun d σ r)+2*count {y2} (baseRun d σ)) ≥ 4 := by
  have hE := markedPotential_shared d hd y1 y2 hmarks honly
  have hy2 : y2 ∈ d.Y := hd.2.2.2.2.1 (by rw [hmarks]; simp)
  have href1 : s(d.x1,y2) ∈ d.potential := (honly d.x1 (by simp) y2 (by simp)).mpr rfl
  have href2 : s(d.x2,y2) ∈ d.potential := (honly d.x2 (by simp) y2 (by simp)).mpr rfl
  have hdis : Disjoint fixed ({s(d.x1,y2),s(d.x2,y2)} : EdgeSet n) := by rw [←hE]; exact hmarked
  have hsum := Finset.sum_le_sum (s:=orders d) (fun σ hσ => two_reference_pointwise d hd σ (order_mem_perm d σ hσ)
    y2 hy2 href1 href2 fixed hfixed hdis q hq hq1)
  have hpos : (0:ℝ) < (orders d).card := by exact_mod_cast Finset.card_pos.mpr (orders_nonempty d)
  unfold markedMean
  rw [hE]
  change (∑ σ ∈ orders d, ∑ r ∈ ({s(d.x1,y2),s(d.x2,y2)} : EdgeSet n).powerset,
    bernWeight {s(d.x1,y2),s(d.x2,y2)} q r*(3*N d σ (fixed ∪ r)+
      2*count {y2} (localRun d σ (fixed ∪ r))+2*count {y2} (baseRun d σ))) / (orders d).card ≥ 4
  apply (le_div_iff₀ hpos).mpr
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using hsum

lemma shared_two_reference_bound {n : ℕ} (d : Local n) (hd : d.Valid) (fixed : EdgeSet n)
    (hfixed : fixed ⊆ d.potential) (hmarked : Disjoint fixed (markedPotential d))
    (q : ℝ) (hq : 5/8 ≤ q) (hq1 : q ≤ 1) (y1 y2 : Fin n) (hne : y1 ≠ y2) (hmarks : d.marked = {y1,y2})
    (honly : ∀ x ∈ ({d.x1,d.x2} : Finset (Fin n)), ∀ y ∈ ({y1,y2} : Finset (Fin n)),
      s(x,y) ∈ d.potential ↔ y = y2) :
    markedMean d q fixed (fun σ r => 3*N d σ r+2*R d σ r+K d σ) ≥ 4+mu d y1-mu d y2 := by
  have hcore := shared_reference_core d hd fixed hfixed hmarked q hq hq1 y1 y2 hmarks honly
  let f : List (Edge n) → EdgeSet n → ℝ := fun σ r => 3*N d σ r+2*count {y2} (localRun d σ r)+2*count {y2} (baseRun d σ)
  let g : List (Edge n) → EdgeSet n → ℝ := fun σ r => count {y1} (baseRun d σ)
  have hpair (F : EdgeSet n) : count d.marked F = count {y1} F+count {y2} F := by
    rw [hmarks]
    simpa only [Finset.singleton_union] using count_union {y1} {y2} (by simp [hne]) F
  have hmono := markedMean_mono d q (by linarith) hq1 fixed (fun σ r => f σ r+g σ r)
    (fun σ r => 3*N d σ r+2*R d σ r+K d σ+count {y2} (baseRun d σ)) (fun σ r => by
      dsimp only [f,g,R,K]
      rw [hpair,hpair]
      linarith [count_nonneg {y1} (localRun d σ r)])
  rw [markedMean_add d q fixed f g,
    markedMean_add d q fixed (fun σ r => 3*N d σ r+2*R d σ r+K d σ) (fun σ r => count {y2} (baseRun d σ)),
    markedMean_baseline,markedMean_baseline] at hmono
  linarith

end
end FengLiYangMatching.General

open FengLiYangMatching.General
theorem solution {n : ℕ} (d : Local n) (hd : d.Valid) (a b p : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3/8)
    (hp0 : 0 ≤ p) (hp2 : p ≤ 2/3)
    (fixed : EdgeSet n) (hfixed : fixed ⊆ d.potential)
    (hmarked : Disjoint fixed (markedPotential d))
    (q : ℝ) (hq : 5/8 ≤ q) (hq1 : q ≤ 1)
    (y1 y2 : Fin n) (hne : y1 ≠ y2) (hmarks : d.marked = {y1,y2})
    (honly : ∀ x ∈ ({d.x1,d.x2} : Finset (Fin n)),
      ∀ y ∈ ({y1,y2} : Finset (Fin n)), s(x,y) ∈ d.potential ↔ y = y2) :
    markedMean d q fixed (fun σ r => 3 * N d σ r + 2 * R d σ r + K d σ)
      ≥ 4 + mu d y1 - mu d y2 := by
  exact shared_two_reference_bound d hd fixed hfixed hmarked q hq hq1 y1 y2 hne hmarks honly

