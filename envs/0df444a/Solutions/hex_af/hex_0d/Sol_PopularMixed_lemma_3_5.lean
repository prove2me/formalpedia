-- Prove2me | solution 1 for PopularMixed.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:29:51.064219+00:00
-- url     : https://prove2.me/submissions/87d220a1-ffbb-448b-82fb-546c230761a5

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_d4.hex_09.Def_PopularMixed_Fractional
import Definitions.hex_21.hex_0a.Def_PopularMixed_Arrays

open PopularMixed

private theorem eraseGuard {I : Type*} [Fintype I] (x : I → ℝ) (ok cmp : I → Prop)
    [DecidablePred ok] [DecidablePred cmp] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ cmp j), x j) =
      ∑ j, if cmp j then x j else 0 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ho : ok j <;> simp [ho, off]

private theorem onlyOk {I : Type*} [Fintype I] (x : I → ℝ) (ok : I → Prop)
    [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ j ∈ Finset.univ.filter ok, x j) = ∑ j, x j := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by by_cases h : ok j <;> simp [h, off])

private theorem rowBalance {I : Type*} [Fintype I] (x : I → ℝ) (rank : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ i, x i * ((∑ j ∈ Finset.univ.filter (fun j => ok j ∧ rank j < rank i), x j) -
      (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ rank i < rank j), x j) - (1 - ∑ j, x j))) +
      (1 - ∑ j, x j) * (∑ j ∈ Finset.univ.filter ok, x j) = 0 := by
  simp_rw [eraseGuard x ok _ off, onlyOk x ok off, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  have h : (∑ i, x i * ∑ j, if rank j < rank i then x j else 0) =
      ∑ i, x i * ∑ j, if rank i < rank j then x j else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : rank j < rank i <;> simp [h, mul_comm]
  rw [h, sub_self, zero_sub]
  rw [← Finset.sum_mul]; ring

private theorem allTight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α)
    : (∀ a b, 0 < x a b → α (.inl a) + α (.inr b) = G.wt x a b) ∧
      (∀ i, lrA x i * (α (.inl i) + G.voteA x i none) = 0) ∧
      (∀ j, lrB x j * (α (.inr j) + G.voteB x j none) = 0) := by
  classical
  obtain ⟨⟨hx,off,hA,hB⟩,hz,he,ha,hb⟩ := hxα
  let slack := fun i j => x i j * (α (.inl i) + α (.inr j) - G.wt x i j)
  have hs i j : 0 ≤ slack i j := by
    by_cases h : (i,j) ∈ G.E
    · exact mul_nonneg (hx ..) (sub_nonneg.mpr (he _ _ h))
    · simp [slack, off i j h]
  have ra i : (∑ j, x i j * (α (.inl i) + G.voteA x i (some j))) =
      α (.inl i) - lrA x i * (α (.inl i) + G.voteA x i none) := by
    have h := rowBalance (x i) (G.rankA i) (fun j => (i,j) ∈ G.E) (off i)
    change (∑ j, x i j * G.voteA x i (some j)) + lrA x i * G.voteA x i none = 0 at h
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold lrA at *; linarith only [h]
  have rb j : (∑ i, x i j * (α (.inr j) + G.voteB x j (some i))) =
      α (.inr j) - lrB x j * (α (.inr j) + G.voteB x j none) := by
    have h := rowBalance (fun i => x i j) (G.rankB j) (fun i => (i,j) ∈ G.E) (fun i => off i j)
    change (∑ i, x i j * G.voteB x j (some i)) + lrB x j * G.voteB x j none = 0 at h
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold lrB at *; linarith only [h]
  let la i := lrA x i * (α (.inl i) + G.voteA x i none)
  let lb j := lrB x j * (α (.inr j) + G.voteB x j none)
  have nla i : 0 ≤ la i := mul_nonneg (sub_nonneg.mpr (hA i)) (by linarith [ha i])
  have nlb j : 0 ≤ lb j := mul_nonneg (sub_nonneg.mpr (hB j)) (by linarith [hb j])
  have total : (∑ i, ∑ j, slack i j) + (∑ i, la i) + (∑ j, lb j) = 0 := by
    have splitS i j : slack i j = x i j * (α (.inl i) + G.voteA x i (some j)) +
        x i j * (α (.inr j) + G.voteB x j (some i)) := by simp [slack, Instance.wt]; ring
    simp_rw [splitS, Finset.sum_add_distrib, ra]
    rw [Finset.sum_comm (f := fun i j => x i j * (α (.inr j) + G.voteB x j (some i)))]
    simp_rw [rb, Finset.sum_sub_distrib]
    rw [Fintype.sum_sum_type] at hz
    dsimp only [la,lb]
    linarith only [hz]
  have zs : ∑ i, ∑ j, slack i j = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nla i)
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nlb j)
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun j _ => hs i j))
    linarith
  have za : ∑ i, la i = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nla i)
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nlb j)
    linarith
  have zb : ∑ j, lb j = 0 := by linarith
  refine ⟨?_,fun i => ?_, fun j => ?_⟩
  · intro a b hp
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun j _ => hs i j))).mp zs a (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs a j)).mp hi b (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hp.ne')
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nla i)).mp za i (Finset.mem_univ _)
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nlb j)).mp zb j (Finset.mem_univ _)

private theorem rowParts {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (r : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0)
    (i : I) (uniq : ∀ j, ok j → r j = r i → j = i) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) +
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) + x i = ∑ j, x j := by
  simp_rw [eraseGuard x ok _ off]
  have hx : x i = ∑ j, if i = j then x j else 0 := by simp
  rw [hx, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · simp [he]
  · rcases lt_trichotomy (r i) (r j) with h | h | h
    · simp [he,h,h.not_gt]
    · have ho : ¬ok j := fun hj => he (uniq j hj h.symm).symm
      simp [he,off j ho]
    · simp [he,h,h.not_gt]

private theorem voteFacts {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (r : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) (hn : ∀ j, 0 ≤ x j)
    (strict : ∀ j i, ok j → ok i → r j = r i → j = i) (vote : I → ℝ)
    (hv : ∀ i, vote i = (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) -
      (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) - (1 - ∑ j, x j)) :
    (∀ i, 0 < x i → x i - 1 ≤ vote i) ∧
    ((∑ j, x j) = 1 → ∃ i, 0 < x i ∧ vote i = 1 - x i) := by
  classical
  have ho i (hi : 0 < x i) : ok i := by by_contra h; exact hi.ne' (off i h)
  constructor
  · intro i hi
    have parts := rowParts x r ok off i (fun j hj => strict j i hj (ho i hi))
    have nb := Finset.sum_nonneg (s := Finset.univ.filter (fun j => ok j ∧ r j < r i)) (fun j _ => hn j)
    rw [hv]; linarith only [parts,nb]
  · intro full
    let s := Finset.univ.filter (fun j => 0 < x j)
    have hs : s.Nonempty := by
      by_contra empty
      have hz (j : I) : x j = 0 := le_antisymm (le_of_not_gt (fun hj => empty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)) (hn j)
      simp [hz] at full
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image r hs
    have pos := (Finset.mem_filter.mp hi).2
    refine ⟨i,pos,?_⟩
    have parts := rowParts x r ok off i (fun j hj => strict j i hj (ho i pos))
    have worst : (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact le_antisymm (le_of_not_gt (fun h => ((Finset.mem_filter.mp hj).2.2).not_ge
        (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))) (hn j)
    rw [hv]; linarith only [parts,worst,full]

private theorem boundVertex {I : Type*} [Fintype I] (x v w γ : I → ℝ) (z : ℝ)
    (nm : 0 ≤ ∑ j, x j)
    (last : (1 - ∑ j, x j) * (z + ∑ j, x j) = 0)
    (worst : (∑ j, x j) = 1 → ∃ i, 0 < x i ∧ v i = 1 - x i)
    (lo : ∀ i, 0 < x i → x i - 1 ≤ w i) (partner : ∀ i, -1 ≤ γ i)
    (tight : ∀ i, 0 < x i → z + γ i = -v i - w i) : z ≤ 1 := by
  by_cases full : (∑ j, x j) = 1
  · obtain ⟨i,hi,hv⟩ := worst full
    linarith only [tight i hi, hv, lo i hi, partner i]
  · have := (mul_eq_zero.mp last).resolve_left (sub_ne_zero.mpr (Ne.symm full))
    linarith

private theorem upperWitness {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α) :
    ∀ u, α u ≤ 1 := by
  classical
  obtain ⟨tight,lastA,lastB⟩ := allTight G x α hxα
  obtain ⟨⟨hn,off,hA,hB⟩,_,_,ca,cb⟩ := hxα
  have factsA a := voteFacts (x a) (G.rankA a) (fun b => (a,b) ∈ G.E) (off a) (hn a)
    (G.rankA_inj a) (fun b => G.voteA x a (some b)) (fun _ => rfl)
  have factsB b := voteFacts (fun a => x a b) (G.rankB b) (fun a => (a,b) ∈ G.E)
    (fun a => off a b) (fun a => hn a b) (G.rankB_inj b) (fun a => G.voteB x b (some a)) (fun _ => rfl)
  have na a : G.voteA x a none = ∑ j, x a j := onlyOk _ _ (off a)
  have nb b : G.voteB x b none = ∑ i, x i b := onlyOk _ _ (fun i => off i b)
  rintro (a|b)
  · apply boundVertex (x a) (fun b => G.voteA x a (some b)) (fun b => G.voteB x b (some a))
      (fun b => α (.inr b)) _ (Finset.sum_nonneg (fun j _ => hn a j))
      (by simpa only [lrA,na] using lastA a) (factsA a).2 (fun b => (factsB b).1 a)
    · intro b; have := cb b; rw [nb] at this; linarith [hB b]
    · intro b hp; exact tight a b hp
  · apply boundVertex (fun a => x a b) (fun a => G.voteB x b (some a)) (fun a => G.voteA x a (some b))
      (fun a => α (.inl a)) _ (Finset.sum_nonneg (fun i _ => hn i b))
      (by simpa only [lrB,nb] using lastB b) (factsB b).2 (fun a => (factsA a).1 b)
    · intro a; have := ca a; rw [na] at this; linarith [hA a]
    · intro a hp; have ht := tight a b hp; unfold Instance.wt at ht; linarith

private theorem edgeTight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hx : G.InP'G x α) (a : A) (b : B) (_hab : (a,b) ∈ G.E) (hp : 0 < x a b) : α (.inl a) + α (.inr b) = G.wt x a b := (allTight G x α hx).1 a b hp

private theorem stableEquiv {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (S : Finset (A × B)) (hm : G.IsMatching S) (hf : IsPerfect S) :
    ∃ e : A ≃ B, ∀ a b, (a,b) ∈ S ↔ e a = b := by
  classical
  choose f hf' using hf.1
  choose g hg' using hf.2
  let e : A ≃ B := ⟨f,g, fun a => congrArg Prod.fst (hm.2.2 _ (hg' _) _ (hf' a) rfl),
    fun b => congrArg Prod.snd (hm.2.1 _ (hf' _) _ (hg' b) rfl)⟩
  exact ⟨e,fun a b => ⟨fun h => congrArg Prod.snd (hm.2.1 _ (hf' a) _ h rfl), fun h => h ▸ hf' a⟩⟩

private def sg (i j : ℕ) : ℝ := if i < j then 1 else if j < i then -1 else 0

private theorem signed {I : Type*} [Fintype I] (z : I → ℝ) (r : I → ℕ) (k : ℕ) (ok : I → Prop)
    [DecidablePred ok] (off : ∀ j, ¬ok j → z j = 0) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < k), z j) -
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ k < r j), z j) = ∑ j, z j * sg (r j) k := by
  simp_rw [Finset.sum_filter]; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases hj : ok j
  · rcases lt_trichotomy (r j) k with h|h|h
    · simp [sg,hj,h,h.not_gt]
    · simp [sg,hj,h]
    · simp [sg,hj,h,h.not_gt]
  · simp [hj,off j hj]

private theorem fullCore {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (hx : G.InMG x)
    (votes : ∀ (S : Finset (A × B)) (e : A ≃ B), G.IsStable S → (∀ a b, (a,b) ∈ S ↔ e a = b) →
      0 ≤ (∑ a, G.voteA x a (some (e a))) + ∑ b, G.voteB x b (some (e.symm b))) :
    (∀ a, ∑ b, x a b = 1) ∧ ∀ b, ∑ a, x a b = 1 := by
  classical
  obtain ⟨S,hs,hf⟩ := hG
  obtain ⟨e,hem⟩ := stableEquiv G S hs.1 hf
  let ra a b := sg (G.rankA a b) (G.rankA a (e a))
  let rb a b := sg (G.rankB b a) (G.rankB b (e.symm b))
  have row a : G.voteA x a (some (e a)) = (∑ b, x a b * ra a b) - lrA x a := by
    exact congrArg (· - lrA x a) (signed (x a) (G.rankA a) (G.rankA a (e a)) (fun b : B => (a,b) ∈ G.E) (hx.2.1 a))
  have col b : G.voteB x b (some (e.symm b)) = (∑ a, x a b * rb a b) - lrB x b := by
    exact congrArg (· - lrB x b) (signed (fun i => x i b) (G.rankB b) (G.rankB b (e.symm b)) (fun i : A => (i,b) ∈ G.E) (fun i => hx.2.1 i b))
  have noPair (a : A) (b : B) : x a b * ra a b + x a b * rb a b ≤ 0 := by
    by_cases hab : (a,b) ∈ G.E
    · have ha := hs.1.1 ((hem a (e a)).mpr rfl)
      have hb := hs.1.1 ((hem (e.symm b) b).mpr (e.apply_symm_apply b))
      by_cases he : e a = b
      · have hi : e.symm b = a := by simp [← he]
        simp [ra,rb,sg,he,hi]
      have hneA : G.rankA a b ≠ G.rankA a (e a) := fun h => he (G.rankA_inj a _ _ hab ha h).symm
      have hneB : G.rankB b a ≠ G.rankB b (e.symm b) := by
        intro h; have eq := G.rankB_inj b _ _ hab hb h
        exact he (by simp [eq])
      have noBoth : ¬ (G.rankA a b < G.rankA a (e a) ∧ G.rankB b a < G.rankB b (e.symm b)) := by
        rintro ⟨h1,h2⟩; apply hs.2 a b
        refine ⟨hab, fun j hj => ?_, fun i hi => ?_⟩
        · simpa [← (hem _ _).mp hj] using h1
        · have h := e.symm_apply_eq.mpr ((hem _ _).mp hi).symm
          simpa only [← h] using h2
      dsimp [ra,rb,sg]; split_ifs <;> first | omega | linarith [hx.1 a b]
    · simp [hx.2.1 a b hab]
  have hv := votes S e hs hem
  simp_rw [row,col,Finset.sum_sub_distrib] at hv
  rw [Finset.sum_comm (f := fun b a => x a b * rb a b)] at hv
  have hneg : (∑ a, ∑ b, x a b * ra a b) + (∑ a, ∑ b, x a b * rb a b) ≤ 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_nonpos; intro a _
    rw [← Finset.sum_add_distrib]; exact Finset.sum_nonpos (fun b _ => noPair a b)
  have hla (a : A) : 0 ≤ lrA x a := sub_nonneg.mpr (hx.2.2.1 a)
  have hlb (b : B) : 0 ≤ lrB x b := sub_nonneg.mpr (hx.2.2.2 b)
  have za := Finset.sum_nonneg (s := Finset.univ) (fun a _ => hla a)
  have zb := Finset.sum_nonneg (s := Finset.univ) (fun b _ => hlb b)
  constructor
  · intro a
    have h := Finset.single_le_sum (s := Finset.univ) (f := lrA x) (fun i _ => hla i) (Finset.mem_univ a)
    have : lrA x a = 0 := by linarith only [h,hla a,zb,hneg,hv]
    exact (sub_eq_zero.mp this).symm
  · intro b
    have h := Finset.single_le_sum (s := Finset.univ) (f := lrB x) (fun j _ => hlb j) (Finset.mem_univ b)
    have : lrB x b = 0 := by linarith only [h,hlb b,za,hneg,hv]
    exact (sub_eq_zero.mp this).symm

private theorem fullWitness {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α) :
    (∀ a, ∑ b, x a b = 1) ∧ ∀ b, ∑ a, x a b = 1 := by
  apply fullCore G hG x hxα.1
  intro S e hs hem
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hxα.2.2.1 a (e a) (hs.1.1 ((hem _ _).mpr rfl)))
  simp only [Instance.wt,sub_eq_add_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib] at h
  have hβ : (∑ a, α (.inr (e a))) = ∑ b, α (.inr b) := e.sum_comp (fun b => α (.inr b))
  have hv : (∑ a, G.voteB x (e a) (some a)) = ∑ b, G.voteB x b (some (e.symm b)) := by
    simpa using e.sum_comp (fun b => G.voteB x b (some (e.symm b)))
  have hz := hxα.2.1
  rw [Fintype.sum_sum_type] at hz
  rw [hβ,hv] at h; linarith

private theorem rotateInside (t ra rb A B w : ℝ) (align : A - B = ra - rb)
    (hb : 0 ≤ B) (hend : B + w ≤ 1)
    (lo : A ≤ Int.fract (t + ra)) (up : Int.fract (t + ra) < A + w) :
    B ≤ Int.fract (t + rb) ∧ Int.fract (t + rb) < B + w := by
  let k := ⌊t+ra⌋
  have idA : Int.fract (t+ra) = t+ra-(k:ℝ) := rfl
  rw [idA] at lo up
  have range : 0 ≤ t+rb-(k:ℝ) ∧ t+rb-(k:ℝ) < 1 := by constructor <;> linarith
  have idB := Int.fract_eq_self.mpr range
  rw [Int.fract_sub_intCast] at idB
  rw [idB]; constructor <;> linarith

private theorem cellChoice {I K : Type*} [Fintype I] [LinearOrder K]
    (x : I → ℝ) (r : I → K) (s : Finset I) (pos : ∀ i ∈ s, 0 < x i)
    (inj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j) (t : ℝ) (ht : 0 ≤ t)
    (top : t < ∑ i ∈ s, x i) : ∃! i, i ∈ s ∧
      (∑ j ∈ s.filter (fun j => r j < r i), x j) ≤ t ∧
      t < (∑ j ∈ s.filter (fun j => r j < r i), x j) + x i := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  ·
    have hs : s.Nonempty := by by_contra! h; simp [h] at top; linarith
    obtain ⟨i,hi,hm⟩ := s.exists_max_image r hs
    have startI : s.filter (fun j => r j < r i) = s.erase i := by
      ext j; simp only [Finset.mem_filter,Finset.mem_erase]
      constructor
      · rintro ⟨hj,hlt⟩; exact ⟨fun he => hlt.ne (congrArg r he),hj⟩
      · rintro ⟨hne,hj⟩; exact ⟨hj,lt_of_le_of_ne (hm j hj) (fun eq => hne (inj j hj i hi eq))⟩
    have unchanged (j) (hj : j ∈ s.erase i) :
        (s.erase i).filter (fun k => r k < r j) = s.filter (fun k => r k < r j) := by
      ext k; simp only [Finset.mem_filter,Finset.mem_erase]; constructor
      · exact fun ⟨⟨_,h⟩,h'⟩ => ⟨h,h'⟩
      · rintro ⟨hk,hlt⟩; exact ⟨⟨fun e => (not_lt_of_ge (hm j (Finset.mem_of_mem_erase hj))) (e ▸ hlt),hk⟩,hlt⟩
    have endLe (j) (hj : j ∈ s.erase i) :
        (∑ k ∈ s.filter (fun k => r k < r j), x k) + x j ≤ ∑ k ∈ s.erase i, x k := by
      rw [← unchanged j hj, add_comm _ (x j), ← Finset.sum_insert (s := (s.erase i).filter (fun k => r k < r j)) (a := j) (by simp)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.insert_subset hj (Finset.filter_subset ..)
      · exact fun k hk _ => (pos k (Finset.mem_of_mem_erase hk)).le
    by_cases h : t < ∑ j ∈ s.erase i, x j
    · obtain ⟨j,⟨hj,h1,h2⟩,hu⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k hk => pos k (Finset.mem_of_mem_erase hk))
        (fun k hk l hl => inj k (Finset.mem_of_mem_erase hk) l (Finset.mem_of_mem_erase hl)) h
      refine ⟨j,⟨Finset.mem_of_mem_erase hj,?_,?_⟩,?_⟩
      · rwa [← unchanged j hj]
      · rwa [← unchanged j hj]
      · rintro k ⟨hk,hk1,hk2⟩
        by_cases he : k = i
        · subst k; rw [startI] at hk1; exact (h.not_ge hk1).elim
        · have hki := Finset.mem_erase.mpr ⟨he,hk⟩
          exact hu k ⟨hki,by rwa [unchanged k hki],by rwa [unchanged k hki]⟩
    · refine ⟨i, ⟨hi,by rw [startI]; exact le_of_not_gt h,?_⟩,?_⟩
      · rwa [startI,Finset.sum_erase_add _ _ hi]
      · rintro j ⟨hj,_,hj2⟩
        by_contra hn
        exact h (hj2.trans_le (endLe j (Finset.mem_erase.mpr ⟨hn,hj⟩)))

private theorem rankedChoice {I K : Type*} [Fintype I] [LinearOrder K] (x : I → ℝ) (r : I → K)
    (ok : I → Prop) [DecidablePred ok] (hn : ∀ j, 0 ≤ x j) (off : ∀ j, ¬ok j → x j = 0)
    (inj : ∀ i j, ok i → ok j → r i = r j → i = j) (full : ∑ j, x j = 1)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : ∃! i, ok i ∧
      (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) ≤ t ∧
      t < (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) + x i := by
  classical
  let s := Finset.univ.filter (fun j => 0 < x j)
  have good j (h : j ∈ s) : ok j := by by_contra hh; exact (Finset.mem_filter.mp h).2.ne' (off j hh)
  have tr : ∑ j ∈ s, x j = 1 := by
    rw [← full]; exact Finset.sum_subset (Finset.filter_subset ..) (fun j _ hj => by
      exact le_antisymm (le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hn j))
  have same i : (∑ j ∈ s.filter (fun j => r j < r i), x j) =
      ∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j := by
    apply Finset.sum_subset
    · intro j hj; obtain ⟨hs,hlt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good j hs,hlt⟩
    · intro j hj hh; have hlt := (Finset.mem_filter.mp hj).2.2
      exact le_antisymm (le_of_not_gt (fun hp => hh (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,hlt⟩))) (hn j)
  obtain ⟨i,⟨hi,lo,up⟩,hu⟩ := cellChoice x r s (fun _ h => (Finset.mem_filter.mp h).2)
    (fun i hi j hj => inj i j (good i hi) (good j hj)) t h0 (tr.symm ▸ h1)
  refine ⟨i,⟨good i hi,by rwa [← same], by rwa [← same]⟩,?_⟩
  rintro j ⟨_,lo,up⟩; apply hu; refine ⟨?_,by rwa [same],by rwa [same]⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [lo,up]⟩

private theorem cellsAgree {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α) (t : ℝ)
    (a : A) (b : B) (hab : (a,b) ∈ G.E) :
    G.InCellA x a (Int.fract (t + rA α a)) b ↔ G.InCellB x b (Int.fract (t + rB α b)) a := by
  by_cases hp : 0 < x a b
  · have ht := edgeTight G x α hxα a b hab hp
    have ha := rowParts (x a) (G.rankA a) (fun j => (a,j) ∈ G.E) (hxα.1.2.1 a) b
      (fun j hj he => G.rankA_inj a j b hj hab he)
    have hb := rowParts (fun i => x i b) (G.rankB b) (fun i => (i,b) ∈ G.E)
      (fun i => hxα.1.2.1 i b) a (fun i hi he => G.rankB_inj b i a hi hab he)
    have align : G.belowA x a b - G.aboveB x b a = rA α a - rB α b := by
      unfold Instance.wt Instance.voteA Instance.voteB lrA lrB at ht
      unfold Instance.belowA Instance.aboveB lrA rA rB; linarith only [ht,ha,hb]
    have nnA : 0 ≤ G.belowA x a b := add_nonneg (sub_nonneg.mpr (hxα.1.2.2.1 a))
      (Finset.sum_nonneg (fun j _ => hxα.1.1 a j))
    have nnB : 0 ≤ G.aboveB x b a := Finset.sum_nonneg (fun i _ => hxα.1.1 i b)
    have endA : G.belowA x a b + x a b ≤ 1 := by
      unfold Instance.belowA lrA
      have hn := Finset.sum_nonneg (s := Finset.univ.filter (fun j => (a,j) ∈ G.E ∧ G.rankA a j < G.rankA a b)) (fun j _ => hxα.1.1 a j)
      linarith only [ha,hn]
    have endB : G.aboveB x b a + x a b ≤ 1 := by
      unfold Instance.aboveB
      have hn := Finset.sum_nonneg (s := Finset.univ.filter (fun i => (i,b) ∈ G.E ∧ G.rankB b a < G.rankB b i)) (fun i _ => hxα.1.1 i b)
      linarith only [hb,hn,hxα.1.2.2.2 b]
    exact ⟨fun ⟨_,lo,hi⟩ => ⟨hab,rotateInside _ _ _ _ _ _ align nnB endB lo hi⟩,
      fun ⟨_,lo,hi⟩ => ⟨hab,rotateInside _ _ _ _ _ _ (by linarith only [align]) nnA endA lo hi⟩⟩
  · constructor <;> rintro ⟨_,h1,h2⟩ <;> exfalso <;> linarith

private theorem sweep {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    G.IsMatching (G.Mt x α t) ∧ IsPerfect (G.Mt x α t) ∧
      ∀ a b, (a, b) ∈ G.E →
        (G.InCellA x a (Int.fract (t + rA α a)) b ↔ G.InCellB x b (Int.fract (t + rB α b)) a) := by
  classical
  obtain ⟨fa,fb⟩ := fullWitness G hG x α hxα
  have left (a : A) : ∃! b, G.InCellA x a (Int.fract (t + rA α a)) b := by
    have h := rankedChoice (x a) (fun b => -(G.rankA a b : ℤ)) (fun b : B => (a,b) ∈ G.E)
      (hxα.1.1 a) (hxα.1.2.1 a) (fun i j hi hj eq => G.rankA_inj a i j hi hj (by exact_mod_cast neg_inj.mp eq)) (fa a) (Int.fract (t+rA α a)) (Int.fract_nonneg _) (Int.fract_lt_one _)
    simpa only [Instance.InCellA, Instance.belowA,lrA,fa,sub_self,zero_add,neg_lt_neg_iff, Int.ofNat_lt] using h
  have right (b : B) : ∃! a, G.InCellB x b (Int.fract (t + rB α b)) a :=
    rankedChoice (fun a => x a b) (G.rankB b) (fun a : A => (a,b) ∈ G.E) (fun a => hxα.1.1 a b)
      (fun a => hxα.1.2.1 a b) (G.rankB_inj b) (fb b) _ (Int.fract_nonneg _) (Int.fract_lt_one _)
  have agree := cellsAgree G x α hxα t
  have l a b : (a,b) ∈ G.Mt x α t ↔ G.InCellA x a (Int.fract (t+rA α a)) b := by
    simp only [Instance.Mt,Finset.mem_filter]; exact ⟨fun ⟨he,hor⟩ => hor.elim id (agree _ _ he).mpr,fun h => ⟨h.1,Or.inl h⟩⟩
  have r a b : (a,b) ∈ G.Mt x α t ↔ G.InCellB x b (Int.fract (t+rB α b)) a := by
    simp only [Instance.Mt,Finset.mem_filter]; exact ⟨fun ⟨he,hor⟩ => hor.elim (agree _ _ he).mp id,fun h => ⟨h.1,Or.inr h⟩⟩
  refine ⟨⟨Finset.filter_subset ..,?_,?_⟩,⟨?_,?_⟩,agree⟩
  · rintro ⟨a,b⟩ h ⟨_,c⟩ h' rfl
    exact Prod.ext rfl ((left _).unique ((l _ _).mp h) ((l _ _).mp h'))
  · rintro ⟨a,b⟩ h ⟨c,_⟩ h' rfl
    exact Prod.ext ((right _).unique ((r _ _).mp h) ((r _ _).mp h')) rfl
  · intro a; obtain ⟨b,hb⟩ := (left a).exists; exact ⟨b,(l _ _).mpr hb⟩
  · intro b; obtain ⟨a,ha⟩ := (right b).exists; exact ⟨a,(r _ _).mpr ha⟩

private theorem chargeRow {I : Type*} [Fintype I] (q : I → Prop) [DecidablePred q]
    (pick : ∀ i j, q i → q j → i = j) (r : I → ℕ) (k : ℕ) (α : ℝ) (ha : -1 ≤ α) :
    (if ∃ j, q j ∧ r j < k then (1:ℝ) else 0) - (if ∀ j, q j → k < r j then 1 else 0) - α ≤
      ∑ j, if q j then sg (r j) k - α else 0 := by
  classical
  by_cases h : ∃ j, q j
  · obtain ⟨j,hj⟩ := h
    have eq (i) : q i ↔ i = j := ⟨fun hi => pick i j hi hj,fun hh => hh ▸ hj⟩
    simp_rw [eq]; simp only [exists_eq_left,forall_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rcases lt_trichotomy (r j) k with ht|ht|ht
    · simp [sg,ht,ht.not_gt]
    · simp [sg,ht]
    · simp [sg,ht,ht.not_gt]
  · push_neg at h; simp [h]; linarith

private theorem signAnti (a b : ℕ) : sg a b = - sg b a := by
  rcases lt_trichotomy a b with h|h|h
  · simp [sg,h,h.not_gt]
  · simp [sg,h]
  · simp [sg,h,h.not_gt]

private theorem popularCert {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (M : Finset (A × B)) (hm : G.IsMatching M) (e : A ≃ B)
    (hem : ∀ a b, (a,b) ∈ M ↔ e a = b) (α : A ⊕ B → ℝ) (hz : ∑ u, α u = 0)
    (lo : ∀ u, -1 ≤ α u)
    (cover : ∀ a b, (a,b) ∈ G.E → sg (G.rankA a b) (G.rankA a (e a)) +
      sg (G.rankB b a) (G.rankB b (e.symm b)) ≤ α (.inl a) + α (.inr b)) : G.IsPopular M := by
  classical
  refine ⟨hm,?_⟩; intro N hN
  let u (a : A) (b : B) := sg (G.rankA a b) (G.rankA a (e a)) - α (.inl a)
  let v (a : A) (b : B) := sg (G.rankB b a) (G.rankB b (e.symm b)) - α (.inr b)
  have eqb a b : (a,b) ∈ M ↔ e.symm b = a := (hem _ _).trans (by rw [e.symm_apply_eq]; exact eq_comm)
  have qa a : (if G.PrefersA a N M then (1:ℝ) else 0) - (if G.PrefersA a M N then 1 else 0) - α (.inl a) ≤
      ∑ b, if (a,b) ∈ N then u a b else 0 := by
    simpa only [Instance.PrefersA,hem,forall_eq',exists_eq_left'] using
      chargeRow (fun b : B => (a,b) ∈ N) (fun i j hi hj => congrArg Prod.snd (hN.2.1 _ hi _ hj rfl))
        (G.rankA a) (G.rankA a (e a)) (α (.inl a)) (lo _)
  have qb b : (if G.PrefersB b N M then (1:ℝ) else 0) - (if G.PrefersB b M N then 1 else 0) - α (.inr b) ≤
      ∑ a, if (a,b) ∈ N then v a b else 0 := by
    simpa only [Instance.PrefersB,eqb,forall_eq',exists_eq_left'] using
      chargeRow (fun a : A => (a,b) ∈ N) (fun i j hi hj => congrArg Prod.fst (hN.2.2 _ hi _ hj rfl))
        (G.rankB b) (G.rankB b (e.symm b)) (α (.inr b)) (lo _)
  have sums := add_le_add (Finset.sum_le_sum (s := Finset.univ) (fun a _ => qa a))
    (Finset.sum_le_sum (s := Finset.univ) (fun b _ => qb b))
  rw [Finset.sum_comm (f := fun b a => if (a,b) ∈ N then v a b else 0)] at sums
  have negs : (∑ a, ∑ b, if (a,b) ∈ N then u a b else 0) + (∑ a, ∑ b, if (a,b) ∈ N then v a b else 0) ≤ 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_nonpos; intro a _; rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonpos; intro b _; by_cases hab : (a,b) ∈ N
    · simp only [if_pos hab,u,v]; linarith only [cover a b (hN.1 hab)]
    · simp [hab]
  have hc := sums.trans negs
  simp only [Finset.sum_sub_distrib, ← Finset.sum_filter,Finset.sum_const,nsmul_one] at hc
  rw [Fintype.sum_sum_type] at hz
  change (0:ℤ) ≤ (G.phi M N : ℤ) - G.phi N M
  apply sub_nonneg.mpr
  apply Int.ofNat_le.mpr
  unfold Instance.phi
  exact_mod_cast (show ((Finset.univ.filter (fun a => G.PrefersA a N M)).card:ℝ) +
    (Finset.univ.filter (fun b => G.PrefersB b N M)).card ≤
    ((Finset.univ.filter (fun a => G.PrefersA a M N)).card:ℝ) +
    (Finset.univ.filter (fun b => G.PrefersB b M N)).card by linarith only [hc,hz])

private theorem indicators {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (M : Finset (A × B)) (hm : G.IsMatching M) (e : A ≃ B)
    (he : ∀ a b, (a,b) ∈ M ↔ e a = b) : G.InMG (incid M) ∧
    (∀ a, G.voteA (incid M) a none = 1) ∧ (∀ b, G.voteB (incid M) b none = 1) ∧
    (∀ a b, G.wt (incid M) a b = sg (G.rankA a b) (G.rankA a (e a)) +
        sg (G.rankB b a) (G.rankB b (e.symm b))) := by
  classical
  have he' a b : (a,b) ∈ M ↔ e.symm b = a := (he _ _).trans (by rw [e.symm_apply_eq]; exact eq_comm)
  have sA (a : A) (p : B → Prop) [DecidablePred p] :
      (∑ b ∈ Finset.univ.filter p, incid M a b) = if p (e a) then 1 else 0 := by simp [incid,he]
  have sB (b : B) (p : A → Prop) [DecidablePred p] :
      (∑ a ∈ Finset.univ.filter p, incid M a b) = if p (e.symm b) then 1 else 0 := by simp [incid,he']
  have fullA a : ∑ b, incid M a b = 1 := by simp [incid,he]
  have fullB b : ∑ a, incid M a b = 1 := by simp [incid,he']
  have ea a := hm.1 ((he a (e a)).mpr rfl)
  have eb b := hm.1 ((he' (e.symm b) b).mpr rfl)
  refine ⟨⟨fun a b => by simp [incid]; positivity, fun a b hn => if_neg (fun h => hn (hm.1 h)),
    fun a => (fullA a).le, fun b => (fullB b).le⟩,?_,?_,?_⟩
  · intro a; simp [Instance.voteA,sA,ea]
  · intro b; simp [Instance.voteB,sB,eb]
  · intro a b
    simp only [Instance.wt,Instance.voteA,Instance.voteB,sA,sB,ea,eb,true_and,lrA,lrB,fullA,fullB,sub_self,sub_zero,sg]
    split_ifs <;> first | omega | norm_num

private theorem floorBit (t r : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Int.fract (t+r) = t+r - (if t < 1-r then (0:ℝ) else 1) := by
  split_ifs with h
  · simpa using Int.fract_eq_self.mpr (show 0 ≤ t+r ∧ t+r < 1 by constructor <;> linarith)
  · have hh := Int.fract_eq_self.mpr (show 0 ≤ t+r-1 ∧ t+r-1 < 1 by constructor <;> linarith)
    rwa [Int.fract_sub_one] at hh

private theorem prefPos {I : Type*} [Fintype I] (x : I → ℝ) (r : I → ℕ) (ok : I → Prop)
    [DecidablePred ok] (hn : ∀ i, 0 ≤ x i) (i j : I) (hi : ok i) (hij : r i < r j) :
    (∑ k ∈ Finset.univ.filter (fun k => ok k ∧ r k < r i), x k) + x i ≤
        ∑ k ∈ Finset.univ.filter (fun k => ok k ∧ r k < r j), x k := by
  classical
  rw [add_comm, ← Finset.sum_insert (a := i) (s := Finset.univ.filter (fun k => ok k ∧ r k < r i)) (by simp)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hij⟩)
    intro k hk; obtain ⟨_,ho,hlt⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,hlt.trans hij⟩
  · exact fun k _ _ => hn k

private theorem prefRev {I : Type*} [Fintype I] (x : I → ℝ) (r : I → ℕ) (ok : I → Prop)
    [DecidablePred ok] (hn : ∀ i, 0 ≤ x i) (i j : I) (hi : ok i) (hij : r j < r i) :
    (∑ k ∈ Finset.univ.filter (fun k => ok k ∧ r i < r k), x k) + x i ≤
        ∑ k ∈ Finset.univ.filter (fun k => ok k ∧ r j < r k), x k := by
  classical
  rw [add_comm, ← Finset.sum_insert (a := i) (s := Finset.univ.filter (fun k => ok k ∧ r i < r k)) (by simp)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hij⟩)
    intro k hk; obtain ⟨_,ho,hlt⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,hij.trans hlt⟩
  · exact fun k _ _ => hn k

private theorem startBound {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hx : G.InP'G x α)
    (a : A) (b : B) (hab : (a,b) ∈ G.E) :
    G.belowA x a b - G.aboveB x b a ≤ rA α a - rB α b ∧
      (0 < x a b → G.belowA x a b - G.aboveB x b a = rA α a - rB α b) := by
  have ha := rowParts (x a) (G.rankA a) (fun j => (a,j) ∈ G.E) (hx.1.2.1 a) b
    (fun j hj he => G.rankA_inj a j b hj hab he)
  have hb := rowParts (fun i => x i b) (G.rankB b) (fun i => (i,b) ∈ G.E)
    (fun i => hx.1.2.1 i b) a (fun i hi he => G.rankB_inj b i a hi hab he)
  have form : G.wt x a b = 2*(G.belowA x a b - G.aboveB x b a) := by
    unfold Instance.wt Instance.voteA Instance.voteB Instance.belowA Instance.aboveB lrA lrB
    linarith only [ha,hb]
  unfold rA rB
  constructor
  · linarith only [form,hx.2.2.1 a b hab]
  · intro hp; linarith only [form,edgeTight G x α hx a b hab hp]

private theorem voteCover (A B ra rb t fa fb : ℝ) (hA : 0 ≤ A) (hB : B ≤ 1)
    (hfa : fa < 1) (hfb : 0 ≤ fb) (hab : A - B ≤ ra - rb)
    (ef : fa = t + ra - (if t < 1-ra then 0 else 1))
    (eg : fb = t + rb - (if t < 1-rb then 0 else 1))
    (wantsA wantsB : Prop) [Decidable wantsA] [Decidable wantsB]
    (wa : wantsA → fa < A) (wb : wantsB → B ≤ fb) :
    (if wantsA then (1:ℝ) else -1) + (if wantsB then 1 else -1) ≤
      (if t < 1-ra then -1 else 1) + (if t < 1-rb then 1 else -1) := by
  split_ifs at * <;> norm_num <;> try have := wa (by assumption)
  all_goals try have := wb (by assumption)
  all_goals linarith

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑ u, alphaT α t u = 0 ∧
      (∀ a b, (a, b) ∈ G.E →
        G.wt (incid (G.Mt x α t)) a b ≤ alphaT α t (Sum.inl a) + alphaT α t (Sum.inr b)) ∧
      G.InP'G (incid (G.Mt x α t)) (alphaT α t) ∧ G.IsPopular (G.Mt x α t) := by
  classical
  let M := G.Mt x α t
  have sw := sweep G hG x α hxα t ht0 ht1
  have hm : G.IsMatching M := sw.1
  obtain ⟨e,he⟩ := stableEquiv G M hm sw.2.1
  have ma a : (a,e a) ∈ M := (he _ _).mpr rfl
  have mb b : (e.symm b,b) ∈ M := (he _ _).mpr (e.apply_symm_apply b)
  have selected a b (h : (a,b) ∈ M) : G.InCellA x a (Int.fract (t+rA α a)) b ∧ G.InCellB x b (Int.fract (t+rB α b)) a := by
    obtain ⟨hab,hor⟩ := Finset.mem_filter.mp h
    exact ⟨hor.elim id (sw.2.2 a b hab).mpr, hor.elim (sw.2.2 a b hab).mp id⟩
  obtain ⟨fa,fb⟩ := fullWitness G hG x α hxα
  have lowerA a : -1 ≤ α (.inl a) := by
    have h := hxα.2.2.2.1 a
    have eq : G.voteA x a none = ∑ b, x a b := onlyOk _ _ (hxα.1.2.1 a)
    rwa [eq,fa] at h
  have lowerB b : -1 ≤ α (.inr b) := by
    have h := hxα.2.2.2.2 b
    have eq : G.voteB x b none = ∑ a, x a b := onlyOk _ _ (fun a => hxα.1.2.1 a b)
    rwa [eq,fb] at h
  have af a := floorBit t (rA α a) ht0 ht1 (by unfold rA; linarith [lowerA a])
    (by unfold rA; linarith [upperWitness G x α hxα (.inl a)])
  have bf b := floorBit t (rB α b) ht0 ht1 (by unfold rB; linarith [upperWitness G x α hxα (.inr b)])
    (by unfold rB; linarith [lowerB b])
  have cancel a : alphaT α t (.inl a) + alphaT α t (.inr (e a)) = 0 := by
    obtain ⟨ca,cb⟩ := selected a _ (ma a)
    have pos : 0 < x a (e a) := by linarith only [ca.2.1,ca.2.2]
    have align := (startBound G x α hxα a _ ca.1).2 pos
    have unit : x a (e a) ≤ 1 := (Finset.single_le_sum (s := Finset.univ) (f := x a)
      (fun j _ => hxα.1.1 a j) (Finset.mem_univ _)).trans_eq (fa a)
    have A := af a; have B := bf (e a)
    simp only [alphaT]; split_ifs at * <;> norm_num <;> linarith only [A,B,align,ca.2.1,ca.2.2,cb.2.1,cb.2.2,unit]
  have hz : ∑ u, alphaT α t u = 0 := by
    rw [Fintype.sum_sum_type, ← e.sum_comp (fun b => alphaT α t (.inr b)), ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun a _ => cancel a)
  obtain ⟨mg,na,nb,wt⟩ := indicators G M hm e he
  have lo (u : A ⊕ B) : -1 ≤ alphaT α t u := by cases u <;> simp only [alphaT] <;> split <;> norm_num
  have raw a b (hab : (a,b) ∈ G.E) : sg (G.rankA a b) (G.rankA a (e a)) +
      sg (G.rankB b a) (G.rankB b (e.symm b)) ≤ alphaT α t (.inl a) + alphaT α t (.inr b) := by
    by_cases h : e a = b
    · subst b; simp [sg,cancel]
    have nea : G.rankA a b ≠ G.rankA a (e a) := fun eq => h (G.rankA_inj _ _ _ hab (hm.1 (ma a)) eq).symm
    have neb : G.rankB b a ≠ G.rankB b (e.symm b) := by
      intro eq; have hh := G.rankB_inj _ _ _ hab (hm.1 (mb b)) eq; exact h (by simp [hh])
    have data := voteCover (G.belowA x a b) (G.aboveB x b a) (rA α a) (rB α b) t
      (Int.fract (t+rA α a)) (Int.fract (t+rB α b))
      (add_nonneg (sub_nonneg.mpr (hxα.1.2.2.1 a)) (Finset.sum_nonneg (fun j _ => hxα.1.1 a j)))
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun i _ _ => hxα.1.1 i b)).trans_eq (fb b))
      (Int.fract_lt_one _) (Int.fract_nonneg _) (startBound G x α hxα a b hab).1 (af a) (bf b)
      (G.rankA a b < G.rankA a (e a)) (G.rankB b a < G.rankB b (e.symm b))
      (by intro hh; have hh' := prefRev (x a) (G.rankA a) (fun j : B => (a,j) ∈ G.E) (hxα.1.1 a) (e a) b (hm.1 (ma a)) hh
          have hi := (selected _ _ (ma a)).1.2.2; unfold Instance.belowA at *; linarith)
      (by intro hh; have hh' := prefPos (fun i => x i b) (G.rankB b) (fun i : A => (i,b) ∈ G.E) (fun i => hxα.1.1 i b) a (e.symm b) hab hh
          have hi := (selected _ _ (mb b)).2.2.1; unfold Instance.aboveB at *; linarith [hxα.1.1 a b])
    rcases lt_or_gt_of_ne nea with h1|h1 <;> rcases lt_or_gt_of_ne neb with h2|h2 <;>
      simpa only [sg,alphaT,h1,h2,h1.not_gt,h2.not_gt,if_true,if_false] using data
  have covers a b (h : (a,b) ∈ G.E) : G.wt (incid M) a b ≤ alphaT α t (.inl a) + alphaT α t (.inr b) := by rw [wt]; exact raw a b h
  exact ⟨hz,covers,⟨mg,hz,covers,fun a => by rw [na]; exact lo _, fun b => by rw [nb]; exact lo _⟩,popularCert G M hm e he _ hz lo raw⟩
