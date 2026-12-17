-- Prove2me | solution 1 for MmsApsXos.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:01:53.091546+00:00
-- url     : https://prove2.me/submissions/0162e875-b99b-40c5-ac9a-4a2ef844783a

import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite
open Finset MmsApsXos
set_option linter.unusedSectionVars false
variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
private abbrev lefts (M : Finset (U × W)) := M.image Prod.fst
private abbrev rights (M : Finset (U × W)) := M.image Prod.snd
variable (E : U → W → Prop) [∀ u w, Decidable (E u w)]
private abbrev nb (B : Finset W) (u : U) := B.filter (E u)
private abbrev ng (A : Finset U) (B : Finset W) := A.biUnion (nb E B)
private lemma cards {M : Finset (U × W)} (h : IsMatching E M) :
    (lefts M).card = M.card ∧ (rights M).card = M.card :=
  ⟨card_image_of_injOn (fun p hp q hq => h.2.1 p hp q hq),
   card_image_of_injOn (fun p hp q hq => h.2.2 p hp q hq)⟩
private lemma perfect_self {M : Finset (U × W)} (h : IsMatching E M) :
    IsPerfectMatchingBetween E (lefts M) (rights M) M :=
  ⟨h,fun p hp => ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩,
   fun _ h => mem_image.mp h,fun _ h => mem_image.mp h⟩
private lemma rect (A : Finset U) (B : Finset W) :
    ∃ M, IsMatching E M ∧ lefts M ⊆ A ∧ rights M ⊆ B ∧
      ∀ u ∈ A, ∀ w ∈ B, E u w → u ∈ lefts M ∨ w ∈ rights M := by
  classical
  let T := (A ×ˢ B).powerset.filter (IsMatching E)
  have empty : (∅ : Finset (U × W)) ∈ T := by simp [T, IsMatching]
  obtain ⟨M, hM, hm⟩ := exists_max_image T Finset.card ⟨_,empty⟩
  obtain ⟨hsub, h⟩ := mem_filter.mp hM
  have s := mem_powerset.mp hsub
  refine ⟨M,h,?_,?_,?_⟩
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact (mem_product.mp (s hp)).1
  · intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact (mem_product.mp (s hp)).2
  · intro u hu w hw he
    by_contra! bad
    have lut : ∀ p ∈ M, p.1 ≠ u := fun p hp hh => bad.1 (mem_image.mpr ⟨p,hp,hh⟩)
    have rut : ∀ p ∈ M, p.2 ≠ w := fun p hp hh => bad.2 (mem_image.mpr ⟨p,hp,hh⟩)
    have hi : insert (u,w) M ∈ T := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset (mem_product.mpr ⟨hu,hw⟩) s),?_,?_,?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl|hp
        exact he
        exact h.1 p hp
      all_goals
        intro p hp q hq eq
        rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
        · rfl
        · first | exact False.elim (lut q hq eq.symm) | exact False.elim (rut q hq eq.symm)
        · first | exact False.elim (lut p hp eq) | exact False.elim (rut p hp eq)
        · first | exact h.2.1 p hp q hq eq | exact h.2.2 p hp q hq eq
    have hm' := hm _ hi
    rw [card_insert_of_notMem (fun hp => lut _ hp rfl)] at hm'
    omega

private lemma join_matchings {M N : Finset (U × W)} (hM : IsMatching E M) (hN : IsMatching E N)
    (hl : Disjoint (lefts M) (lefts N)) (hr : Disjoint (rights M) (rights N)) :
    IsMatching E (M ∪ N) := by
  refine ⟨fun p hp => (mem_union.mp hp).elim (hM.1 p) (hN.1 p),?_,?_⟩
  all_goals
    intro p hp q hq eq
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · first | exact hM.2.1 _ hp _ hq eq | exact hM.2.2 _ hp _ hq eq
    · first
      | exact False.elim ((disjoint_left.mp hl) (mem_image_of_mem _ hp) (eq ▸ mem_image_of_mem _ hq))
      | exact False.elim ((disjoint_left.mp hr) (mem_image_of_mem _ hp) (eq ▸ mem_image_of_mem _ hq))
    · first
      | exact False.elim ((disjoint_left.mp hl) (mem_image_of_mem _ hq) (eq.symm ▸ mem_image_of_mem _ hp))
      | exact False.elim ((disjoint_left.mp hr) (mem_image_of_mem _ hq) (eq.symm ▸ mem_image_of_mem _ hp))
    · first | exact hN.2.1 _ hp _ hq eq | exact hN.2.2 _ hp _ hq eq

private lemma hallOn (A : Finset U) (B : Finset W)
    (hh : ∀ D ⊆ A, D.card ≤ (ng E D B).card) :
    ∃ M, IsMatching E M ∧ lefts M = A ∧ rights M ⊆ B := by
  classical
  let F : A → Finset W := fun x => nb E B x.val
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion F).card := by
    intro s
    let D := s.image Subtype.val
    have sub : D ⊆ A := by
      intro x hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact u.property
    calc s.card = D.card := (card_image_of_injective _ Subtype.val_injective).symm
         _ ≤ _ := (hh D sub).trans (card_le_card (by
                    intro w hw
                    obtain ⟨x,hx,hw⟩ := mem_biUnion.mp hw
                    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
                    exact mem_biUnion.mpr ⟨i,hi,hw⟩))
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  let g : A → U × W := fun u => (u.val,f u)
  let M := univ.image g
  refine ⟨M,⟨?_,?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp (he u)).2
  · intro p hp q hq eq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hq
    exact congrArg g (Subtype.ext eq)
  · intro p hp q hq eq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hq
    exact congrArg g (hf eq)
  · ext u
    simp [M, g, image_image]
  · intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp (he u)).1

private lemma nb_delete (S B : Finset W) (u : U) :
    (nb E B u).card ≤ (nb E (B \ S) u).card + S.card := by
  apply (card_le_card ?_).trans (card_union_le _ S)
  intro w hw
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  by_cases hs : w ∈ S
  · exact mem_union_right _ hs
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw,hs⟩,he⟩)

private lemma extend_rect (M : Finset (U × W)) (hm : IsMatching E M) (A : Finset U)
    (ha : lefts M ⊆ A) :
    ∃ N, IsMatching E N ∧ lefts M ⊆ lefts N ∧ rights M ⊆ rights N ∧ lefts N ⊆ A ∧
      ∀ u ∈ A, ∀ w, E u w → u ∈ lefts N ∨ w ∈ rights N := by
  classical
  obtain ⟨K,hK,hl,hr,hmax⟩ := rect E (A \ lefts M) (univ \ rights M)
  have hdl : Disjoint (lefts M) (lefts K) := disjoint_left.mpr fun _ hm hk => (mem_sdiff.mp (hl hk)).2 hm
  have hdr : Disjoint (rights M) (rights K) := disjoint_left.mpr fun _ hm hk => (mem_sdiff.mp (hr hk)).2 hm
  refine ⟨M ∪ K,join_matchings E hm hK hdl hdr,?_,?_,?_,?_⟩ <;> simp only [lefts,rights,image_union]
  · exact subset_union_left
  · exact subset_union_left
  · exact union_subset ha (hl.trans sdiff_subset)
  · intro u hu w he
    by_cases hl' : u ∈ lefts M
    · exact Or.inl (mem_union_left _ hl')
    by_cases hr' : w ∈ rights M
    · exact Or.inr (mem_union_left _ hr')
    exact (hmax u (mem_sdiff.mpr ⟨hu,hl'⟩) w (mem_sdiff.mpr ⟨mem_univ _,hr'⟩) he).imp
      (mem_union_right _) (mem_union_right _)

private lemma part_two {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) :
    IsPartition2 S (univ \ S) := by
  constructor
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  · ext x
    simp
private lemma part_three {X : Type} [Fintype X] [DecidableEq X] (S T : Finset X) (hd : Disjoint S T) :
    IsPartition3 S T (univ \ (S ∪ T)) := by
  have h := part_two (S ∪ T)
  exact ⟨hd,h.1.mono_left subset_union_left,h.1.mono_left subset_union_right,h.2⟩

private lemma dense_match (A : Finset U) (B : Finset W) (hc : A.card = B.card)
    (hdeg : ∀ u ∈ A, ∀ w ∈ B,
      B.card ≤ (nb E B u).card + (A.filter (fun x => E x w)).card) :
    ∃ M, IsPerfectMatchingBetween E A B M := by
  classical
  obtain ⟨M,hm,hl,hr⟩ := hallOn E A B (by
    intro D hD
    by_contra! bad
    obtain ⟨u,hu⟩ : D.Nonempty := card_pos.mp (by omega)
    have hcb : (ng E D B).card < B.card := lt_of_lt_of_le bad ((card_le_card hD).trans_eq hc)
    obtain ⟨w,hw,hw'⟩ := exists_mem_notMem_of_card_lt_card hcb
    have h1 := card_le_card (show nb E B u ⊆ ng E D B from subset_biUnion_of_mem _ hu)
    have h2 : A.filter (fun x => E x w) ⊆ A \ D := by
      intro x hx
      obtain ⟨hxa,he⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxa,fun hxd => hw' (mem_biUnion.mpr ⟨x,hxd,mem_filter.mpr ⟨hw,he⟩⟩)⟩
    have h3 := card_le_card h2
    rw [card_sdiff_of_subset hD] at h3
    have := hdeg u (hD hu) w hw
    omega)
  have cc := cards E hm
  have equ := congrArg Finset.card hl
  have hr' := eq_of_subset_of_card_le hr (by rw [← hc,← equ,cc.1,cc.2])
  refine ⟨M,?_⟩
  simpa only [← hl,← hr'] using perfect_self E hm

private lemma edge_count (D : Finset U) (R : Finset W) :
    (∑ u ∈ D, ((nb E R u).card : ℝ)) =
      ∑ w ∈ R, ((D.filter (fun x => E x w)).card : ℝ) := by
  classical
  simp only [nb,card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,Nat.cast_zero]
  exact sum_comm

private lemma populous (D : Finset U) (R : Finset W) (ε : ℝ) (he : 0 ≤ ε)
    (hs : R.card < D.card) (hD : (1-6*ε)*(Fintype.card U : ℝ) ≤ D.card)
    (hR : ∀ u ∈ D, (1-9*ε)*(Fintype.card U : ℝ) ≤ (nb E R u).card)
    (hε : ε ≤ 1/240) :
    (1-60*ε)*(Fintype.card U : ℝ) ≤
      (R.filter (fun w => 3/4*(Fintype.card U : ℝ) ≤ (D.filter (fun x => E x w)).card)).card := by
  classical
  let n : ℝ := Fintype.card U
  let d : W → ℝ := fun w => (D.filter (fun x => E x w)).card
  let T := R.filter (fun w => 3/4*n ≤ d w)
  have dn : (D.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_univ D
  have rn : (R.card : ℝ) < n := lt_of_lt_of_le (by exact_mod_cast hs) dn
  have n0 : 0 ≤ n := by dsimp [n]; positivity
  have hlow : (D.card:ℝ)*((1-9*ε)*n) ≤ ∑ w ∈ R, d w := by
    rw [← edge_count E D R]
    simpa using sum_le_sum (fun u (hu : u ∈ D) => hR u hu)
  have ht : T ⊆ R := filter_subset _ _
  have high : (∑ w ∈ R, d w) ≤ T.card*n + (R.card-T.card : ℝ)*(3/4*n) := by
    rw [← sum_sdiff ht]
    have b1 : (∑ w ∈ T, d w) ≤ (T.card:ℝ)*n := by
      simpa using sum_le_sum (s:=T) (fun w _ => (show d w ≤ n by dsimp [d,n]; exact_mod_cast card_le_univ _))
    have b2 : (∑ w ∈ R \ T, d w) ≤ ((R \ T).card:ℝ)*(3/4*n) := by
      apply le_trans (sum_le_sum (g := fun _ => 3/4*n) ?_) (by simp)
      intro w hw
      by_contra! hx
      exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hx.le⟩)
    rw [card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)] at b2
    linarith
  have h1 := mul_le_mul_of_nonneg_right hD (show 0 ≤ (1-9*ε)*n from mul_nonneg (by linarith) n0)
  change (1-6*ε)*n*((1-9*ε)*n) ≤ _ at h1
  have h2 := mul_le_mul_of_nonneg_right rn.le (show 0 ≤ 3/4*n by positivity)
  change (1-60*ε)*n ≤ (T.card : ℝ)
  by_contra! bad
  have hn := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ R.card) rn
  nlinarith [mul_lt_mul_of_pos_right bad hn, sq_nonneg (ε*n)]

theorem solution {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (E : U → W → Prop) [∀ u w, Decidable (E u w)] (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 240)
    (hW : Fintype.card U ≤ Fintype.card W) :
    (∃ Mt : Finset (U × W), IsMatching E Mt ∧ ∀ u : U, ∃ p ∈ Mt, p.1 = u) ∨
    (∃ Mt : Finset (U × W), IsMaximalMatching E Mt ∧
      (Mt.card : ℝ) ≤ (1 - ε) * (Fintype.card U : ℝ)) ∨
    (∃ (U₁ U₂ : Finset U) (W₁ W₂ : Finset W), IsPartition2 U₁ U₂ ∧ IsPartition2 W₁ W₂ ∧
      U₁.card = W₁.card ∧
      (∃ Mt : Finset (U × W), IsPerfectMatchingBetween E U₁ W₁ Mt ∧ IsMaximalMatching E Mt) ∧
      ∀ u ∈ U₂, ((Finset.univ.filter (fun w => E u w)).card : ℝ) ≤
        (Fintype.card U : ℝ) - 3 * (U₂.card : ℝ)) ∨
    (∃ (U₁ U₂ U₃ : Finset U) (W₁ W₂ W₃ : Finset W), IsCase4 E ε U₁ U₂ U₃ W₁ W₂ W₃) := by
  classical
  right
  apply or_iff_not_imp_left.mpr
  intro no2
  apply or_iff_not_imp_left.mpr
  intro no3
  let n : ℝ := Fintype.card U
  let H := univ.filter (fun u : U => (1-3*ε)*n ≤ ((nb E univ u).card : ℝ))
  have n0 : 0 ≤ n := by dsimp [n]; positivity
  have highdeg {u} (h : u ∈ H) : (1-3*ε)*n ≤ ((nb E univ u).card : ℝ) := (mem_filter.mp h).2
  have no_cover : ∀ M, IsMatching E M → ¬ H ⊆ lefts M := by
    intro M hm cover
    obtain ⟨N,hN,hmn,_,_,hmax⟩ := extend_rect E M hm univ (subset_univ _)
    have maximal : IsMaximalMatching E N :=
      ⟨hN,fun u w he => (hmax u (mem_univ _) w he).imp mem_image.mp mem_image.mp⟩
    have large : (1-ε)*n < N.card := lt_of_not_ge fun bad => no2 ⟨N,maximal,bad⟩
    obtain ⟨cl,cr⟩ := cards E hN
    apply no3
    refine ⟨lefts N,univ \ lefts N,rights N,univ \ rights N,
      part_two _,part_two _,cl.trans cr.symm,⟨N,perfect_self E hN,maximal⟩,?_⟩
    intro u hu
    have low : ((nb E univ u).card : ℝ) < (1-3*ε)*n := by
      by_contra! high
      exact (mem_sdiff.mp hu).2 (hmn (cover (mem_filter.mpr ⟨mem_univ _,high⟩)))
    rw [card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),card_univ,cl]
    change _ ≤ n-3*(n-_)
    linarith
  have hH : (1-3*ε)*n < H.card := by
    by_contra! small
    obtain ⟨M,hm,hl,_⟩ := hallOn E H univ (by
      intro S hs
      rcases S.eq_empty_or_nonempty with rfl|⟨u,hu⟩
      · simp
      have le1 := card_le_card (show nb E univ u ⊆ ng E S univ from subset_biUnion_of_mem _ hu)
      have le2 := card_le_card hs
      have le3 := highdeg (hs hu)
      have bound : H.card ≤ (nb E univ u).card := by exact_mod_cast small.trans le3
      exact le2.trans (bound.trans le1))
    exact no_cover M hm hl.ge
  obtain ⟨P,hP,pl,_,_⟩ := rect E (univ \ H) univ
  have cp := cards E hP
  have psmall : ((rights P).card : ℝ) ≤ 3*ε*n := by
    have h := card_le_card pl
    have h' : ((lefts P).card : ℝ) ≤ ((univ \ H).card : ℝ) := by exact_mod_cast h
    rw [card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),card_univ,cp.1,← cp.2] at h'
    change _ ≤ n - _ at h'
    linarith
  let B := univ \ rights P
  have defic : ∃ D ⊆ H, (ng E D B).card < D.card := by
    by_contra! good
    obtain ⟨Q,hQ,ql,qr⟩ := hallOn E H B good
    have dl : Disjoint (lefts P) (lefts Q) := disjoint_left.mpr fun _ hp hq =>
      (mem_sdiff.mp (pl hp)).2 (ql ▸ hq)
    have dr : Disjoint (rights P) (rights Q) := disjoint_left.mpr fun _ hp hq =>
      (mem_sdiff.mp (qr hq)).2 hp
    apply no_cover (P ∪ Q) (join_matchings E hP hQ dl dr)
    simpa only [lefts,image_union,← ql] using (subset_union_right (s₁ := lefts P) (s₂ := lefts Q))
  obtain ⟨D,dh,defD⟩ := defic
  obtain ⟨u,hu⟩ : D.Nonempty := card_pos.mp (by omega)
  have loss := nb_delete E (rights P) univ u
  have keep := card_le_card (show nb E B u ⊆ ng E D B from subset_biUnion_of_mem _ hu)
  have dlarge : (1-6*ε)*n ≤ D.card := by
    have hg := highdeg (dh hu)
    have hh : ((nb E univ u).card : ℝ) ≤ (D.card : ℝ) + (rights P).card := by
      exact_mod_cast loss.trans (Nat.add_le_add_right (keep.trans defD.le) _)
    linarith
  have psub : lefts P ⊆ univ \ D := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun hd => (mem_sdiff.mp (pl hv)).2 (dh hd)⟩
  obtain ⟨Q,hQ,_,pqr,ql,qmax⟩ := extend_rect E P hP (univ \ D) psub
  let R := ng E D (univ \ rights Q)
  have rsub : R ⊆ ng E D B := by
    intro w hw
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp hw
    obtain ⟨h,he⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hp => (mem_sdiff.mp h).2 (pqr hp)⟩,he⟩⟩
  have rsmall := (card_le_card rsub).trans_lt defD
  have cq := cards E hQ
  have qsmall : ((rights Q).card : ℝ) ≤ 6*ε*n := by
    have le := card_le_card ql
    have le' : ((lefts Q).card : ℝ) ≤ n - (D.card : ℝ) := by
      have le' : ((lefts Q).card : ℝ) ≤ ((univ \ D).card : ℝ) := by exact_mod_cast le
      rwa [card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),card_univ] at le'
    rw [cq.1,← cq.2] at le'
    linarith
  have rdeg : ∀ v ∈ D, (1-9*ε)*n ≤ (nb E R v).card := by
    intro v hv
    have incl : nb E (univ \ rights Q) v ⊆ nb E R v := fun _ h =>
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,hv,h⟩,(mem_filter.mp h).2⟩
    have lf : ((nb E univ v).card : ℝ) ≤ ((nb E R v).card : ℝ) + (rights Q).card := by
      exact_mod_cast (nb_delete E (rights Q) univ v).trans (Nat.add_le_add_right (card_le_card incl) _)
    linarith [highdeg (dh hv)]
  let T := R.filter (fun w => 3/4*n ≤ ((D.filter (fun v => E v w)).card : ℝ))
  have tlarge : (1-60*ε)*n ≤ T.card := populous E D R ε hε0.le rsmall dlarge rdeg hε
  have tr : T ⊆ R := filter_subset _ _
  have rd : Disjoint (rights Q) R := by
    apply disjoint_left.mpr
    intro w hw hr
    obtain ⟨v,_,h⟩ := mem_biUnion.mp hr
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 hw
  obtain ⟨K,hK,kl,kr,kmax⟩ := rect E D (R \ T)
  have dl : Disjoint (lefts Q) (lefts K) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp (ql h)).2 (kl k)
  have dr : Disjoint (rights Q) (rights K) := rd.mono_right (kr.trans sdiff_subset)
  let M := Q ∪ K
  let A := D \ lefts K
  have lm : lefts M = lefts Q ∪ lefts K := image_union ..
  have rm : rights M = rights Q ∪ rights K := image_union ..
  have am : Disjoint (lefts M) A := by
    rw [lm]
    refine disjoint_union_left.mpr ⟨?_,?_⟩
    · exact disjoint_left.mpr fun _ h ha => (mem_sdiff.mp (ql h)).2 (mem_sdiff.mp ha).1
    · exact disjoint_left.mpr fun _ h ha => (mem_sdiff.mp ha).2 h
  have tm : Disjoint (rights M) T := by
    rw [rm]
    exact disjoint_union_left.mpr ⟨rd.mono_right tr,disjoint_left.mpr fun _ h ht => (mem_sdiff.mp (kr h)).2 ht⟩
  have ck := cards E hK
  have ksmall := card_le_card kr
  rw [card_sdiff_of_subset tr] at ksmall
  have ta : T.card < A.card := by
    dsimp [A]
    rw [card_sdiff_of_subset kl]
    have := card_le_card tr
    omega
  have hm := join_matchings E hQ hK dl dr
  have cm := cards E hm
  refine ⟨lefts M,A,univ \ (lefts M ∪ A),rights M,T,univ \ (rights M ∪ T),
    part_three _ _ am,part_three _ _ tm,⟨cm.1.trans cm.2.symm,M,perfect_self E hm⟩,
    ⟨?_,?_⟩,⟨tlarge,ta⟩,?_⟩
  · intro v hv w hw he
    obtain ⟨hd,hk⟩ := mem_sdiff.mp hv
    have hn := (mem_sdiff.mp hw).2
    rw [rm] at hn
    have wq : w ∉ rights Q := fun h => hn (mem_union_left _ (mem_union_left _ h))
    have wr : w ∈ R := mem_biUnion.mpr ⟨v,hd,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,wq⟩,he⟩⟩
    exact (kmax v hd w (mem_sdiff.mpr ⟨wr,fun h => hn (mem_union_right _ h)⟩) he).elim hk
      (fun h => hn (mem_union_left _ (mem_union_right _ h)))
  · intro v hv w hw he
    have hn := (mem_sdiff.mp hv).2
    rw [lm] at hn
    have vd : v ∉ D := fun h => if hk : v ∈ lefts K then hn (mem_union_left _ (mem_union_right _ hk))
      else hn (mem_union_right _ (mem_sdiff.mpr ⟨h,hk⟩))
    have wq := (qmax v (mem_sdiff.mpr ⟨mem_univ _,vd⟩) w he).resolve_left
      (fun h => hn (mem_union_left _ (mem_union_left _ h)))
    rcases mem_union.mp hw with ht|hh
    · exact disjoint_left.mp rd wq (tr ht)
    · exact (mem_sdiff.mp hh).2 (mem_union_left _ (rm ▸ mem_union_left _ wq))
  · intro X hx hc
    apply dense_match E X T hc
    intro v hv w hw
    have hd := (mem_sdiff.mp (hx hv)).1
    have hdeg := rdeg v hd
    have nle := card_le_univ D
    have rt : ((R \ T).card : ℝ) ≤ n - T.card := by
      rw [card_sdiff_of_subset tr,Nat.cast_sub (card_le_card tr)]
      have rr : (R.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast rsmall.le.trans nle
      linarith
    have loss1 := nb_delete E (R \ T) R v
    rw [Finset.sdiff_sdiff_eq_self tr] at loss1
    have hleft : ((nb E T v).card : ℝ) ≥ (1-69*ε)*n := by
      have h' : ((nb E R v).card : ℝ) ≤ ((nb E T v).card : ℝ) + (R \ T).card := by exact_mod_cast loss1
      linarith
    have hright := (mem_filter.mp hw).2
    change 3/4*n ≤ ((D.filter (fun x => E x w)).card : ℝ) at hright
    have xd : X ⊆ D := hx.trans sdiff_subset
    have loss2 : (D.filter (fun x => E x w)).card ≤ (X.filter (fun x => E x w)).card + (D \ X).card := by
      apply (card_le_card ?_).trans (card_union_le _ _)
      intro z hz
      by_cases h : z ∈ X
      · exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_filter.mp hz).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hz).1,h⟩)
    have loss2' : ((D.filter (fun x => E x w)).card : ℝ) ≤ ((X.filter (fun x => E x w)).card : ℝ) + ((D \ X).card : ℝ) := by exact_mod_cast loss2
    rw [card_sdiff_of_subset xd,Nat.cast_sub (card_le_card xd),hc] at loss2'
    have dn : (D.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast nle
    have margin := mul_nonneg (show 0 ≤ 3/4-69*ε by linarith) n0
    exact_mod_cast (show (T.card : ℝ) ≤ ((nb E T v).card : ℝ) + ((X.filter (fun x => E x w)).card : ℝ) by linarith)
