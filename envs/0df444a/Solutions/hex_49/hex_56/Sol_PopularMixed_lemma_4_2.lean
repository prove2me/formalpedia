-- Prove2me | solution 1 for PopularMixed.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:42:20.475145+00:00
-- url     : https://prove2.me/submissions/15123ea6-9127-4e92-af66-f701546c1a69

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_d4.hex_09.Def_PopularMixed_Fractional
import Definitions.hex_55.hex_ea.Def_PopularMixed_Double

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

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
private theorem inDouble (G : Instance A B) (u v) : (u,v) ∈ G.double.E ↔ G.dAdj u v := by
  change _ ∈ Finset.univ.filter _ ↔ _
  rw [Finset.mem_filter]; simp
private theorem liftMG (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) : G.double.InMG (fMap x) ∧
    (∀ u, ∑ v, fMap x u v = 1) ∧ (∀ v, ∑ u, fMap x u v = 1) := by
  classical
  have rows u : ∑ v, fMap x u v = 1 := by
    cases u <;> simp [Fintype.sum_sum_type,fMap,lrA,lrB] <;> ring
  have cols v : ∑ u, fMap x u v = 1 := by
    cases v <;> simp [Fintype.sum_sum_type,fMap,lrA,lrB] <;> ring
  refine ⟨⟨?_,?_,fun u => (rows u).le, fun v => (cols v).le⟩,rows,cols⟩
  · rintro (a|b) (d|c) <;> simp only [fMap] <;> first | exact hx.1 .. | (split <;> first | exact sub_nonneg.mpr (hx.2.2.1 _) | exact sub_nonneg.mpr (hx.2.2.2 _) | exact le_rfl)
  · rintro (a|b) (d|c) h <;> simp only [inDouble,Instance.dAdj] at h <;> simp only [fMap] <;> first | exact hx.2.1 _ _ h | simp [h]

private theorem normalA (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (a : A) (b : B) (h : (a,b) ∈ G.E) :
    G.voteA x a (some b) = 2 * (∑ j ∈ Finset.univ.filter (fun j => (a,j) ∈ G.E ∧ G.rankA a j < G.rankA a b), x a j) + x a b - 1 := by
  have hp := rowParts (x a) (G.rankA a) (fun j => (a,j) ∈ G.E) (hx.2.1 a) b (fun j hj => G.rankA_inj a j b hj h)
  unfold Instance.voteA lrA; linarith only [hp]
private theorem normalB (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (b : B) (a : A) (h : (a,b) ∈ G.E) :
    G.voteB x b (some a) = 2 * (∑ i ∈ Finset.univ.filter (fun i => (i,b) ∈ G.E ∧ G.rankB b i < G.rankB b a), x i b) + x a b - 1 := by
  have hp := rowParts (fun i => x i b) (G.rankB b) (fun i => (i,b) ∈ G.E) (fun i => hx.2.1 i b) a (fun i hi => G.rankB_inj b i a hi h)
  unfold Instance.voteB lrB; linarith only [hp]

private theorem realAinl (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (a : A) (b : B) (h : (a,b) ∈ G.E) :
    G.double.voteA (fMap x) (Sum.inl a) (some (Sum.inl b)) = G.voteA x a (some b) := by
  classical
  have hd : ((Sum.inl a),(Sum.inl b)) ∈ G.double.E := (inDouble _ _ _).mpr h
  rw [normalA _ _ (liftMG G x hx).1 _ _ hd, normalA _ _ hx _ _ h]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankA,fMap, (G.rankA_lt_topA a b).not_gt]
  rfl
private theorem twinAinl (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (a : A) :
    G.double.voteA (fMap x) (Sum.inl a) (some (Sum.inr a)) = G.voteA x a none := by
  classical
  have hd : ((Sum.inl a),(Sum.inr a)) ∈ G.double.E := (inDouble _ _ _).mpr rfl
  rw [normalA _ _ (liftMG G x hx).1 _ _ hd]
  have ho : G.voteA x a none = ∑ b, x a b := onlyOk _ _ (fun b => hx.2.1 a b)
  rw [ho]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankA,fMap,G.rankA_lt_topA,lrA]
  have he : (∑ b : B, if (a,b) ∈ G.E then x a b else 0) = ∑ b, x a b := by
    apply Finset.sum_congr rfl; intro b _; by_cases h : (a,b) ∈ G.E <;> simp [h,hx.2.1]
  linarith only [he]

private theorem realAinr (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (b : B) (a : A) (h : (a,b) ∈ G.E) :
    G.double.voteA (fMap x) (Sum.inr b) (some (Sum.inr a)) = G.voteB x b (some a) := by
  classical
  have hd : ((Sum.inr b),(Sum.inr a)) ∈ G.double.E := (inDouble _ _ _).mpr h
  rw [normalA _ _ (liftMG G x hx).1 _ _ hd, normalB _ _ hx _ _ h]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankA,fMap, (G.rankB_lt_topB b a).not_gt]
  rfl
private theorem twinAinr (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (b : B) :
    G.double.voteA (fMap x) (Sum.inr b) (some (Sum.inl b)) = G.voteB x b none := by
  classical
  have hd : ((Sum.inr b),(Sum.inl b)) ∈ G.double.E := (inDouble _ _ _).mpr rfl
  rw [normalA _ _ (liftMG G x hx).1 _ _ hd]
  have ho : G.voteB x b none = ∑ a, x a b := onlyOk _ _ (fun a => hx.2.1 a b)
  rw [ho]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankA,fMap,G.rankB_lt_topB,lrB]
  have he : (∑ a : A, if (a,b) ∈ G.E then x a b else 0) = ∑ a, x a b := by
    apply Finset.sum_congr rfl; intro a _; by_cases h : (a,b) ∈ G.E <;> simp [h,hx.2.1]
  linarith only [he]

private theorem realBinl (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (b : B) (a : A) (h : (a,b) ∈ G.E) :
    G.double.voteB (fMap x) (Sum.inl b) (some (Sum.inl a)) = G.voteB x b (some a) := by
  classical
  have hd : ((Sum.inl a),(Sum.inl b)) ∈ G.double.E := (inDouble _ _ _).mpr h
  rw [normalB _ _ (liftMG G x hx).1 _ _ hd, normalB _ _ hx _ _ h]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankB,fMap, (G.rankB_lt_topB b a).not_gt]
  rfl
private theorem twinBinl (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (b : B) :
    G.double.voteB (fMap x) (Sum.inl b) (some (Sum.inr b)) = G.voteB x b none := by
  classical
  have hd : ((Sum.inr b),(Sum.inl b)) ∈ G.double.E := (inDouble _ _ _).mpr rfl
  rw [normalB _ _ (liftMG G x hx).1 _ _ hd]
  have ho : G.voteB x b none = ∑ a, x a b := onlyOk _ _ (fun a => hx.2.1 a b)
  rw [ho]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankB,fMap,G.rankB_lt_topB,lrB]
  have he : (∑ a : A, if (a,b) ∈ G.E then x a b else 0) = ∑ a, x a b := by
    apply Finset.sum_congr rfl; intro a _; by_cases h : (a,b) ∈ G.E <;> simp [h,hx.2.1]
  linarith only [he]

private theorem realBinr (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (a : A) (b : B) (h : (a,b) ∈ G.E) :
    G.double.voteB (fMap x) (Sum.inr a) (some (Sum.inr b)) = G.voteA x a (some b) := by
  classical
  have hd : ((Sum.inr b),(Sum.inr a)) ∈ G.double.E := (inDouble _ _ _).mpr h
  rw [normalB _ _ (liftMG G x hx).1 _ _ hd, normalA _ _ hx _ _ h]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankB,fMap, (G.rankA_lt_topA a b).not_gt]
  rfl
private theorem twinBinr (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (a : A) :
    G.double.voteB (fMap x) (Sum.inr a) (some (Sum.inl a)) = G.voteA x a none := by
  classical
  have hd : ((Sum.inl a),(Sum.inr a)) ∈ G.double.E := (inDouble _ _ _).mpr rfl
  rw [normalB _ _ (liftMG G x hx).1 _ _ hd]
  have ho : G.voteA x a none = ∑ b, x a b := onlyOk _ _ (fun b => hx.2.1 a b)
  rw [ho]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankB,fMap,G.rankA_lt_topA,lrA]
  have he : (∑ b : B, if (a,b) ∈ G.E then x a b else 0) = ∑ b, x a b := by
    apply Finset.sum_congr rfl; intro b _; by_cases h : (a,b) ∈ G.E <;> simp [h,hx.2.1]
  linarith only [he]

private theorem extraVote {I J : Type*} [Fintype I] [Fintype J] (q : I → Prop) (z : J → Prop)
    [DecidablePred q] [DecidablePred z] (v w : I → ℝ) (hreal : ∀ i, q i → v i = w i)
    (T : J → ℝ) (u : J) (only : ∀ j, z j → j = u) (base : ℝ) (hT : T u = base)
    (hbase : 0 ≤ base) (hub : base ≤ 1) :
    (∑ i, if q i then v i else 0) + (if ∀ i, ¬q i then base else 0) ≤
    ((∑ i, if q i then w i else 0) + ∑ j, if z j then T j else 0) +
      (if (∀ i, ¬q i) ∧ (∀ j, ¬z j) then 1 else 0) := by
  classical
  have same : (∑ i, if q i then v i else 0) = ∑ i, if q i then w i else 0 := by
    apply Finset.sum_congr rfl; intro i _; by_cases h : q i <;> simp [h,hreal]
  rw [same]
  by_cases h : z u
  · have eqj j : z j ↔ j = u := ⟨only j, fun e => e ▸ h⟩
    simp_rw [eqj]; simp [hT]; split <;> linarith
  · have none j : ¬z j := fun hj => h (only j hj ▸ hj)
    simp [none]; split <;> linarith

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (x : A → B → ℝ) (hx : G.InPG x) :
    G.double.InPG (fMap x) := by
  classical
  obtain ⟨mg,rows,cols⟩ := liftMG G x hx.1
  refine ⟨mg,?_⟩; intro N hN
  let S := Finset.univ.filter (fun p : A × B => (Sum.inl p.1,Sum.inl p.2) ∈ N)
  let Q := Finset.univ.filter (fun p : A × B => (Sum.inr p.2,Sum.inr p.1) ∈ N)
  have ms a b : (a,b) ∈ S ↔ (Sum.inl a,Sum.inl b) ∈ N := by simp [S]
  have mq a b : (a,b) ∈ Q ↔ (Sum.inr b,Sum.inr a) ∈ N := by simp [Q]
  have adj (u v) (hn : (u,v) ∈ N) : G.dAdj u v := (Finset.mem_filter.mp (hN.1 hn)).2
  have mS : G.IsMatching S := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨a,b⟩ h; exact adj _ _ ((ms _ _).mp h)
    · rintro ⟨a,b⟩ h ⟨_,d⟩ h' rfl
      exact Prod.ext rfl (Sum.inl.inj (congrArg Prod.snd (hN.2.1 _ ((ms _ _).mp h) _ ((ms _ _).mp h') rfl)))
    · rintro ⟨a,b⟩ h ⟨c,_⟩ h' rfl
      exact Prod.ext (Sum.inl.inj (congrArg Prod.fst (hN.2.2 _ ((ms _ _).mp h) _ ((ms _ _).mp h') rfl))) rfl
  have mQ : G.IsMatching Q := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨a,b⟩ h; exact adj _ _ ((mq _ _).mp h)
    · rintro ⟨a,b⟩ h ⟨_,d⟩ h' rfl
      exact Prod.ext rfl (Sum.inr.inj (congrArg Prod.fst (hN.2.2 _ ((mq _ _).mp h) _ ((mq _ _).mp h') rfl)))
    · rintro ⟨a,b⟩ h ⟨c,_⟩ h' rfl
      exact Prod.ext (Sum.inr.inj (congrArg Prod.snd (hN.2.1 _ ((mq _ _).mp h) _ ((mq _ _).mp h') rfl))) rfl
  have noneA u : G.double.voteA (fMap x) u none = 1 := by
    exact (onlyOk _ _ (mg.2.1 u)).trans (rows u)
  have noneB v : G.double.voteB (fMap x) v none = 1 := by
    exact (onlyOk _ _ (fun i => mg.2.1 i v)).trans (cols v)
  have cAinl (a : A) : G.voteAM x a S ≤ G.double.voteAM (fMap x) (Sum.inl a) N := by
    have base : G.voteA x a none = ∑ b, x a b := onlyOk _ _ (fun b => hx.1.2.1 a b)
    have h := extraVote (fun b : B => (a,b) ∈ S) (fun i : A => ((Sum.inl a),(Sum.inr i)) ∈ N)
      (fun b => G.voteA x a (some b)) (fun b => G.double.voteA (fMap x) (Sum.inl a) (some (Sum.inl b)))
      (fun b h => (realAinl G x hx.1 a b (mS.1 h)).symm)
      (fun i => G.double.voteA (fMap x) (Sum.inl a) (some (.inr i))) a
      (fun i h => Eq.symm (adj _ _ h)) _ (twinAinl G x hx.1 a)
      (by rw [base]; exact Finset.sum_nonneg (fun b _ => hx.1.1 a b)) (by rw [base]; exact hx.1.2.2.1 a)
    simpa only [Instance.voteAM,Instance.voteBM,Finset.sum_filter,Fintype.sum_sum_type,Sum.forall,ms,noneA] using h
  have cAinr (b : B) : G.voteBM x b Q ≤ G.double.voteAM (fMap x) (Sum.inr b) N := by
    have base : G.voteB x b none = ∑ a, x a b := onlyOk _ _ (fun a => hx.1.2.1 a b)
    have h := extraVote (fun a : A => (a,b) ∈ Q) (fun i : B => ((Sum.inr b),(Sum.inl i)) ∈ N)
      (fun a => G.voteB x b (some a)) (fun a => G.double.voteA (fMap x) (Sum.inr b) (some (Sum.inr a)))
      (fun a h => (realAinr G x hx.1 b a (mQ.1 h)).symm)
      (fun i => G.double.voteA (fMap x) (Sum.inr b) (some (.inl i))) b
      (fun i h => Eq.symm (adj _ _ h)) _ (twinAinr G x hx.1 b)
      (by rw [base]; exact Finset.sum_nonneg (fun a _ => hx.1.1 a b)) (by rw [base]; exact hx.1.2.2.2 b)
    simpa only [Instance.voteAM,Instance.voteBM,Finset.sum_filter,Fintype.sum_sum_type,Sum.forall,mq,noneA,add_comm (∑ i : B, _),and_comm] using h
  have cBinl (b : B) : G.voteBM x b S ≤ G.double.voteBM (fMap x) (Sum.inl b) N := by
    have base : G.voteB x b none = ∑ a, x a b := onlyOk _ _ (fun a => hx.1.2.1 a b)
    have h := extraVote (fun a : A => (a,b) ∈ S) (fun i : B => ((Sum.inr i),(Sum.inl b)) ∈ N)
      (fun a => G.voteB x b (some a)) (fun a => G.double.voteB (fMap x) (Sum.inl b) (some (Sum.inl a)))
      (fun a h => (realBinl G x hx.1 b a (mS.1 h)).symm)
      (fun i => G.double.voteB (fMap x) (Sum.inl b) (some (.inr i))) b
      (fun i h => (adj _ _ h)) _ (twinBinl G x hx.1 b)
      (by rw [base]; exact Finset.sum_nonneg (fun a _ => hx.1.1 a b)) (by rw [base]; exact hx.1.2.2.2 b)
    simpa only [Instance.voteAM,Instance.voteBM,Finset.sum_filter,Fintype.sum_sum_type,Sum.forall,ms,noneB] using h
  have cBinr (a : A) : G.voteAM x a Q ≤ G.double.voteBM (fMap x) (Sum.inr a) N := by
    have base : G.voteA x a none = ∑ b, x a b := onlyOk _ _ (fun b => hx.1.2.1 a b)
    have h := extraVote (fun b : B => (a,b) ∈ Q) (fun i : A => ((Sum.inl i),(Sum.inr a)) ∈ N)
      (fun b => G.voteA x a (some b)) (fun b => G.double.voteB (fMap x) (Sum.inr a) (some (Sum.inr b)))
      (fun b h => (realBinr G x hx.1 a b (mQ.1 h)).symm)
      (fun i => G.double.voteB (fMap x) (Sum.inr a) (some (.inl i))) a
      (fun i h => (adj _ _ h)) _ (twinBinr G x hx.1 a)
      (by rw [base]; exact Finset.sum_nonneg (fun b _ => hx.1.1 a b)) (by rw [base]; exact hx.1.2.2.1 a)
    simpa only [Instance.voteAM,Instance.voteBM,Finset.sum_filter,Fintype.sum_sum_type,Sum.forall,mq,noneB,add_comm (∑ i : A, _),and_comm] using h
  have hs := hx.2 S mS; have hq := hx.2 Q mQ
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun a _ => cAinl a)
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun b _ => cBinl b)
  have h3 := Finset.sum_le_sum (s := Finset.univ) (fun b _ => cAinr b)
  have h4 := Finset.sum_le_sum (s := Finset.univ) (fun a _ => cBinr a)
  unfold Instance.deltaFrac at *; rw [Fintype.sum_sum_type,Fintype.sum_sum_type]; linarith only [h1,h2,h3,h4,hs,hq]
