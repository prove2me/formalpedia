-- Prove2me | solution 1 for BorgersOpenQuestion.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:44:37.788069+00:00
-- url     : https://prove2.me/submissions/75f1285f-c5f2-45e1-82b7-0105b28e7b56

import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

open BorgersOpenQuestion
universe w
section
variable {I : Type*} {Z : Type w} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

private noncomputable def blend (p : Set.Ioo (0:ℝ) 1) (y l : Lottery Z) : Lottery Z :=
  ⟨fun z => p.val*y.val z + (1-p.val)*l.val z, fun z => by
     have := p.property.1; have := p.property.2; have := y.property.1 z; have := l.property.1 z
     positivity,
   by change (∑ z, (p.val * y.val z + (1-p.val)*l.val z)) = 1
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,y.property.2,l.property.2]; ring⟩

private lemma euBlend (p : Set.Ioo (0:ℝ) 1) (y l : Lottery Z) (v : Z → ℝ) :
    expectedUtility v (blend p y l) = p.val * expectedUtility v y + (1-p.val)*expectedUtility v l := by
  change (∑ z, (p.val * y.val z + (1-p.val)*l.val z)*v z) = _
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,expectedUtility]
  rfl

private noncomputable def avg [Nonempty I] (v : I → Lottery Z) : Lottery Z :=
  ⟨fun z => (∑ j, (v j).val z) / Fintype.card I,fun z => by
    apply div_nonneg (Finset.sum_nonneg fun j _ => (v j).property.1 z) (by positivity),
   by change (∑ z, (∑ j, (v j).val z) / (Fintype.card I : ℝ)) = 1
      rw [← Finset.sum_div, Finset.sum_comm]
      simp [fun j => (v j).property.2, Fintype.card_ne_zero]⟩

private lemma euAvg [Nonempty I] (y : I → Lottery Z) (v : Z → ℝ) :
    expectedUtility v (avg y) = (∑ j, expectedUtility v (y j)) / Fintype.card I := by
  change (∑ z, ((∑ j, (y j).val z) / (Fintype.card I : ℝ))*v z) = _
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div,Finset.sum_comm]
  rfl

private lemma avgPure [Nonempty I] (z : Z) : avg (fun _ : I => dirac z) = dirac z := by
  ext x
  change (∑ _ : I, (dirac z).val x) / (Fintype.card I : ℝ) = _
  simp [Fintype.card_ne_zero]
  rfl

private lemma euPure {Z : Type*} [Fintype Z] [DecidableEq Z] (v : Z → ℝ) (z : Z) :
    expectedUtility v (dirac z) = v z := by
  classical
  simp [expectedUtility, dirac, Pi.single_apply, ite_mul]

private lemma euMax {Z : Type*} [Fintype Z] (v : Z → ℝ) (z : Z) (h : ∀ x, v x ≤ v z)
    (y : Lottery Z) : expectedUtility v y ≤ v z := by
  calc
    _ ≤ ∑ x, y.val x * v z := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (y.property.1 x)
    _ = _ := by rw [← Finset.sum_mul, y.property.2, one_mul]

private abbrev ContestAction (Z : Type w) := Z × Option (Z × Set.Ioo (0:ℝ) 1)

private noncomputable def part (l : Lottery Z) (base : Lottery Z) (o : Option (Z × Set.Ioo (0:ℝ) 1)) : Lottery Z :=
  match o with
  | none => base
  | some (z,p) => blend p l (dirac z)

private noncomputable def game [Nonempty I] (l : Lottery Z) (γ : (I → Z) → Lottery Z) (s : I → ContestAction Z) :=
  avg (fun j => part l (γ (fun k => (s k).1)) (s j).2)

private lemma improves [Nonempty I] (l : Lottery Z) (γ : (I → Z) → Lottery Z) (u : I → Z → ℝ)
    (i : I) (a : ContestAction Z) (t : Z)
    (hl : expectedUtility (u i) l < u i t)
    (bad : ∀ r : I → Z, expectedUtility (u i) (part l (γ (Function.update r i a.1)) a.2) < u i t) :
    StrictlyDominatedOn (game l γ) u (fun _ => Set.univ) i a := by
  classical
  let V (r : I → Z) := expectedUtility (u i) (part l (γ (Function.update r i a.1)) a.2)
  letI : Nonempty Z := ⟨t⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ V (Finset.univ_nonempty)
  let m := max (V r) (expectedUtility (u i) l)
  have hm : m < u i t := max_lt (bad r) hl
  let p := (u i t - m) / (2*(u i t - expectedUtility (u i) l))
  have pos : 0 < 2*(u i t - expectedUtility (u i) l) := by linarith
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨div_pos (sub_pos.mpr hm) pos,(div_lt_one pos).mpr ?_⟩
    have := le_max_right (V r) (expectedUtility (u i) l)
    dsimp [m] at *; linarith
  let d : ContestAction Z := (a.1,some (t,⟨p,hp⟩))
  refine ⟨d, ?_⟩
  intro s _
  let labels := Function.update (fun k => (s k).1) i a.1
  have same (b : ContestAction Z) (h : b.1 = a.1) :
      (fun k => (Function.update s i b k).1) = labels := by
    funext k; by_cases e : k = i <;> simp [labels,Function.update,h,e]
  simp only [game,euAvg, same a rfl,same d rfl]
  apply div_lt_div_of_pos_right _ (by exact_mod_cast Fintype.card_pos)
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      change V (fun k => (s k).1) ≤ expectedUtility (u i) (blend ⟨p,hp⟩ l (dirac t))
      rw [euBlend,euPure]
      have hmul := (div_mul_cancel₀ (u i t - m) pos.ne')
      change p * (2*(u i t - expectedUtility (u i) l)) = _ at hmul
      have hvm : V (fun k => (s k).1) ≤ m := (hr _ (Finset.mem_univ _)).trans (le_max_left _ _)
      nlinarith
    · simp [Function.update_of_ne h]
  · refine ⟨i,Finset.mem_univ _, ?_⟩
    simp only [Function.update_self]
    change V (fun k => (s k).1) < expectedUtility (u i) (blend ⟨p,hp⟩ l (dirac t))
    rw [euBlend,euPure]
    have hmul := (div_mul_cancel₀ (u i t - m) pos.ne')
    change p * (2*(u i t - expectedUtility (u i) l)) = _ at hmul
    have hvm : V (fun k => (s k).1) ≤ m := (hr _ (Finset.mem_univ _)).trans (le_max_left _ _)
    nlinarith
end
section
variable {I : Type*} {Z : Type w} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z] [Nonempty I]

private lemma normalOut {l : Lottery Z} {γ : (I → Z) → Lottery Z} {s : I → ContestAction Z} {z : Z}
    (hn : ∀ j, (s j).2 = none) (hout : γ (fun k => (s k).1) = dirac z) :
    game l γ s = dirac z := by
  unfold game; simp only [hn,part,hout]; exact avgPure z

private lemma normalSurv {l : Lottery Z} {γ : (I → Z) → Lottery Z} {u : I → Z → ℝ} (i : I) (t : Z)
    (top : ∀ x, u i x ≤ u i t) (constant : γ (fun _ => t) = dirac t) :
    (t,none) ∈ udk (game l γ) u 1 i := by
  let s : I → ContestAction Z := fun _ => (t,none)
  refine ⟨trivial, ?_⟩
  rintro ⟨b,hb⟩
  have H := hb s (fun _ _ => trivial)
  have eq : Function.update s i (t,none) = s := Function.update_eq_self i s
  rw [eq,normalOut (fun _ => rfl) constant,euPure] at H
  exact H.not_ge (euMax _ _ top _)

private lemma finiteTop (R : Z → Z → Prop) (hr : ProcNetStab.IsWeakOrder R) [Nonempty Z] :
    ∃ z, ∀ x, R z x := by
  classical
  have aux (s : Finset Z) (hn : s.Nonempty) : ∃ z ∈ s, ∀ x ∈ s, R z x := by
    induction s using Finset.induction_on with
    | empty => simp at hn
    | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨t,ht,H⟩ := ih hs
        rcases hr.1 a t with h | h
        · exact ⟨a,Finset.mem_insert_self ..,fun x hx => (Finset.mem_insert.mp hx).elim
            (fun e => by subst x; exact or_self_iff.mp (hr.1 a a)) (fun h' => hr.2 _ _ _ h (H _ h'))⟩
        · exact ⟨t,Finset.mem_insert_of_mem ht,fun x hx => (Finset.mem_insert.mp hx).elim
            (fun e => e ▸ h) (H x)⟩
      · have he := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s; exact ⟨a,by simp,by simpa using or_self_iff.mp (hr.1 a a)⟩
  obtain ⟨z,_,hz⟩ := aux Finset.univ Finset.univ_nonempty
  exact ⟨z,fun x => hz x (Finset.mem_univ _)⟩

end
theorem solution {I : Type*} {Z : Type w} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    (θbar : I → Z → Z → Prop) (hθbar : θbar ∈ strictDomain I Z)
    (f : (I → Z → Z → Prop) → Z)
    (hf : ∀ θ ∈ unaDomain I Z ∩ strictDomain I Z, ∀ (i : I) (z : Z), θ i (f θ) z)
    (hcommon : ∀ t : Z, (∀ (i : I) (z : Z), θbar i t z) → f θbar = t) :
    ∃ (S : I → Type w) (g : ((i : I) → S i) → Lottery Z),
      UDImplements ((unaDomain I Z ∩ strictDomain I Z) ∪ {θbar})
        (repUnion ((unaDomain I Z ∩ strictDomain I Z) ∪ {θbar})) f g := by
  classical
  haveI : Nontrivial Z := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Z
  let half : Set.Ioo (0:ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
  let l := blend half (dirac x) (dirac y)
  choose τ hτ using fun i => finiteTop (θbar i) (hθbar.1 i)
  let F := f θbar
  let G (i : I) (z r : Z) := r = z ∨ z = F ∧ r = τ i
  let Box (r : I → Z) (z : Z) := ∀ i, G i z (r i)
  have uniq (r : I → Z) (z w : Z) (hz : Box r z) (hw : Box r w) : z = w := by
    have aux (t : Z) (hn : t ≠ F) (H : Box r t) (H' : Box r F) : False := by
      apply hn
      have ht (i : I) : r i = t := (H i).resolve_right fun k => hn k.1
      have eq (i : I) : t = τ i := by
        rcases H' i with h | h
        · exact (hn ((ht i).symm.trans h)).elim
        · exact (ht i).symm.trans h.2
      exact (hcommon t (fun i z => eq i ▸ hτ i z)).symm
    by_cases e : z = F
    · subst z
      by_contra h; exact aux w (Ne.symm h) hw hz
    by_cases d : w = F
    · subst w; exact (aux z e hz hw).elim
    let i := Classical.choice (inferInstance : Nonempty I)
    exact ((hz i).resolve_right fun k => e k.1).symm.trans ((hw i).resolve_right fun k => d k.1)
  let γ (r : I → Z) := if h : ∃ z, Box r z then dirac h.choose else l
  have onBox (r : I → Z) (z : Z) (h : Box r z) : γ r = dirac z := by
    have ex : ∃ z, Box r z := ⟨z,h⟩
    simp [γ, ex, uniq r _ z ex.choose_spec h]
  refine ⟨fun _ => ContestAction Z, game l γ, ?_⟩
  intro θ hθ u hu
  have setting : ∃ t : I → Z, (∀ i z, z ≠ t i → u i z < u i (t i)) ∧
      ∀ r : I → Z, (∀ i, G i (t i) (r i)) → Box r (f θ) := by
    rcases hθ with h | h
    · exact ⟨fun _ => f θ,fun i z hn => lt_of_not_ge fun H =>
        hn (h.2.2 _ _ i ((hu.2 _ _ _).mpr H) (hf θ h i z)), fun _ H => H⟩
    · have he : θ = θbar := h
      subst θ
      refine ⟨τ,fun i z hn => lt_of_not_ge fun H =>
        hn (hθbar.2 _ _ i ((hu.2 _ _ _).mpr H) (hτ i z)), ?_⟩
      intro r H i
      exact Or.inr ⟨rfl,(H i).elim id And.right⟩
  obtain ⟨t,top,box⟩ := setting
  have weak (i : I) (z : Z) : u i z ≤ u i (t i) := by
    by_cases h : z = t i
    · rw [h]
    · exact (top i z h).le
  have low (i : I) : expectedUtility (u i) l < u i (t i) := by
    rw [show l = blend half (dirac x) (dirac y) from rfl,euBlend,euPure,euPure]
    change 1/2 * u i x + (1-1/2)*u i y < _
    by_cases h : x = t i
    · have hy : y ≠ t i := h ▸ hxy.symm
      linarith [top i y hy, weak i x]
    · linarith [top i x h,weak i y]
  have safe (i : I) (a : ContestAction Z) (hs : a ∈ udk (game l γ) u 1 i) :
      a.2 = none ∧ G i (t i) a.1 := by
    have nd := hs.2
    cases a with
    | mk label mode =>
      cases mode with
      | some p =>
        apply False.elim
        apply nd
        apply improves l γ u i _ (t i) (low i)
        intro r
        change expectedUtility (u i) (blend p.2 l (dirac p.1)) < _
        rw [euBlend,euPure]
        have sm := mul_lt_mul_of_pos_left (low i) p.2.property.1
        have le := mul_le_mul_of_nonneg_left (weak i p.1) (sub_nonneg.mpr p.2.property.2.le)
        linarith
      | none =>
        refine ⟨rfl, ?_⟩
        by_contra bad
        apply nd
        apply improves l γ u i _ (t i) (low i)
        intro r
        let r' := Function.update r i label
        change expectedUtility (u i) (γ r') < _
        by_cases H : ∃ z, Box r' z
        · obtain ⟨z,hz⟩ := H
          rw [onBox _ _ hz,euPure]
          apply top
          rintro rfl
          exact bad (by simpa [r'] using hz i)
        · simpa [γ,H] using low i
  apply Set.Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact normalOut (fun i => (safe i _ (hs i trivial)).1)
      (onBox _ _ (box _ fun i => (safe i _ (hs i trivial)).2))
  · let s : I → ContestAction Z := fun i => (t i,none)
    have good (i : I) : G i (t i) (t i) := Or.inl rfl
    exact Set.singleton_subset_iff.mpr ⟨s, fun i _ => normalSurv i (t i) (weak i)
      (onBox _ _ (fun _ => Or.inl rfl)), normalOut (fun _ => rfl) (onBox _ _ (box t good))⟩
