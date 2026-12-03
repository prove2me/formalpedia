-- Prove2me | solution 1 for PopularMixed.pg_iff_exists_witness
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:54:05.419053+00:00
-- url     : https://prove2.me/submissions/467e7ed5-fd44-44c3-8ff3-f0ddcd44fdae

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_d4.hex_09.Def_PopularMixed_Fractional

open PopularMixed

private def valF {I : Type*} [Fintype I] (d F : I → I → ℝ) := ∑ i, ∑ j, F i j * d i j

private theorem closedGain {I : Type*} [Fintype I] [DecidableEq I] (d : I → I → ℝ)
    (diag : ∀ i, d i i = 0) (opt : ∀ σ : Equiv.Perm I, ∑ i, d i (σ i) ≤ 0)
    (F : I → I → ℝ) (nn : ∀ i j, 0 ≤ F i j) (bal : ∀ i, ∑ j, F i j = ∑ j, F j i) : valF d F ≤ 0 := by
  classical
  let C := ∑ i, ∑ j, F i j
  have nc : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j
  have cap i : ∑ j, F i j ≤ C := Finset.single_le_sum (s := Finset.univ) (f := fun i => ∑ j, F i j)
    (fun k _ => Finset.sum_nonneg (fun j _ => nn k j)) (Finset.mem_univ i)
  let N : Matrix I I ℝ := fun i j => F i j + if j = i then C - ∑ k, F j k else 0
  have hN : ∃ M ∈ doublyStochastic ℝ I, N = C • M := by
    rw [exists_mem_doublyStochastic_eq_smul_iff nc]
    refine ⟨fun i j => add_nonneg (nn i j) (by split <;> first | exact sub_nonneg.mpr (cap _) | exact le_rfl),?_,?_⟩
    · intro i; simp [N,Finset.sum_add_distrib]
    · intro j; simp [N,Finset.sum_add_distrib,← bal j]
  obtain ⟨M,hM,he⟩ := hN
  obtain ⟨w,hw,_,repr⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hm i j : M i j = ∑ σ : Equiv.Perm I, w σ * (if σ i = j then 1 else 0) := by
    rw [← repr]; simp [Matrix.sum_apply,Matrix.smul_apply,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Option.mem_def]
  have hv : valF d M ≤ 0 := by
    unfold valF
    simp_rw [hm,Finset.sum_mul]
    calc
      _ = ∑ σ : Equiv.Perm I, ∑ i, ∑ j, w σ * (if σ i = j then 1 else 0) * d i j := by
        rw [Finset.sum_comm (f := fun (σ : Equiv.Perm I) i => ∑ j, w σ * (if σ i = j then 1 else 0) * d i j)]
        apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ ≤ 0 := by
        apply Finset.sum_nonpos; intro σ _
        simpa [mul_ite,ite_mul,← Finset.mul_sum] using mul_nonpos_of_nonneg_of_nonpos (hw σ) (opt σ)
  have hf : valF d F = valF d N := by
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    by_cases h : j = i <;> simp [N,h,diag]
  rw [hf,he]; change (∑ i, ∑ j, (C * M i j) * d i j) ≤ 0
  simp only [mul_assoc,← Finset.mul_sum]; exact mul_nonpos_of_nonneg_of_nonpos nc hv

private def deltaF {I : Type*} [DecidableEq I] (a b i j : I) : ℝ := if a=i ∧ b=j then 1 else 0
private theorem addArc {I : Type*} [Fintype I] [DecidableEq I] (d F : I → I → ℝ) (a b : I) :
    valF d (fun i j => F i j + deltaF a b i j) = valF d F + d a b := by
  simp [valF,deltaF,add_mul,Finset.sum_add_distrib,ite_mul,and_comm,ite_and]

private theorem potentials {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (d : I → I → ℝ)
    (diag : ∀ i, d i i = 0) (opt : ∀ σ : Equiv.Perm I, ∑ i, d i (σ i) ≤ 0) :
    ∃ p : I → ℝ, ∀ i j, p i + d i j ≤ p j := by
  classical
  let root : I := Classical.choice ‹Nonempty I›
  let flows (b : I) (F : I → I → ℝ) := (∀ i j, 0 ≤ F i j) ∧ ∀ i,
    (∑ j, F i j) - ∑ j, F j i = (if root = i then (1:ℝ) else 0) - (if b=i then 1 else 0)
  let S (b : I) := {t : ℝ | ∃ F, flows b F ∧ valF d F = t}
  have step {a} {F} (h : flows a F) (b : I) : flows b (fun i j => F i j + deltaF a b i j) := by
    refine ⟨fun i j => add_nonneg (h.1 i j) (by simp [deltaF]; positivity),fun i => ?_⟩
    simp only [Finset.sum_add_distrib]
    have hout : (∑ j, deltaF a b i j) = if a=i then (1:ℝ) else 0 := by by_cases h : a=i <;> simp [deltaF,h]
    have hin : (∑ j, deltaF a b j i) = if b=i then (1:ℝ) else 0 := by by_cases h : b=i <;> simp [deltaF,h]
    rw [hout,hin]; linarith only [h.2 i]
  have initial : flows root (fun _ _ => 0) := by simp [flows]
  have ne b : (S b).Nonempty := ⟨_,_,step initial b,rfl⟩
  have bounded b : BddAbove (S b) := by
    refine ⟨-d b root,?_⟩; rintro t ⟨F,h,rfl⟩
    have endF := step h root
    have hc := closedGain d diag opt _ endF.1 (fun i => sub_eq_zero.mp (by simpa using endF.2 i))
    rw [addArc] at hc; linarith
  refine ⟨fun b => sSup (S b),fun i j => ?_⟩
  apply (le_sub_iff_add_le).mp
  apply csSup_le (ne i); rintro t ⟨F,h,rfl⟩
  apply (le_sub_iff_add_le).mpr
  exact le_csSup (bounded j) ⟨_,step h j,addArc ..⟩

private theorem assignDual {I : Type*} [Fintype I] [DecidableEq I] (W : I → I → ℝ) (hn : ∀ i j, 0 ≤ W i j) :
    ∃ (π : Equiv.Perm I) (u v : I → ℝ), (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
      (∀ i j, W i j ≤ u i + v j) ∧ (∑ i, u i) + ∑ j, v j = ∑ i, W i (π i) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨1,0,0,fun i => isEmptyElim i,fun i => isEmptyElim i,fun i => isEmptyElim i,by simp⟩
  | inr h =>
    obtain ⟨π,_,hπ⟩ := Finset.univ.exists_max_image (fun π : Equiv.Perm I => ∑ i, W i (π i)) Finset.univ_nonempty
    let d i j := W i (π j) - W i (π i)
    obtain ⟨p,hp⟩ := potentials d (fun i => by simp [d]) (fun σ => by
      simpa [d,Finset.sum_sub_distrib] using sub_nonpos.mpr (hπ (σ.trans π) (Finset.mem_univ _)))
    let U i := W i (π i) - p i
    obtain ⟨b,_,hmin⟩ := Finset.univ.exists_min_image U Finset.univ_nonempty
    have cover i j : W i j ≤ U i + p (π.symm j) := by
      have hh := hp i (π.symm j); simp [d] at hh; dsimp [U]; linarith
    refine ⟨π,fun i => U i - U b,fun j => p (π.symm j) + U b,fun i => sub_nonneg.mpr (hmin i (Finset.mem_univ _)),
      fun j => by linarith [cover b j,hn b j],fun i j => by linarith [cover i j],?_⟩
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,π.symm.sum_comp]; unfold U; rw [Finset.sum_sub_distrib]; ring

private theorem oneRow {I : Type*} [Fintype I] (q : I → Prop) [DecidablePred q] (f : I → ℝ) (c : ℝ)
    (unique : ∀ i j, q i → q j → i=j) :
    (∑ i, if q i then f i else 0) + (if ∀ i, ¬ q i then c else 0) = c - ∑ i, if q i then c-f i else 0 := by
  classical
  by_cases h : ∃ i, q i
  · obtain ⟨i,hi⟩ := h; have eq j : q j ↔ j=i := ⟨fun hj => unique j i hj hi,fun e => e ▸ hi⟩
    simp_rw [eq]; simp
  · push Not at h; simp [h]

private def baseline {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) := (∑ a, G.voteA x a none) + ∑ b, G.voteB x b none
private def costE {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (a : A) (b : B) := G.voteA x a none + G.voteB x b none + G.wt x a b

private theorem account {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (M : Finset (A × B)) (hm : G.IsMatching M) :
    G.deltaFrac x M = baseline G x - ∑ a, ∑ b, if (a,b) ∈ M then costE G x a b else 0 := by
  classical
  have ra a := oneRow (fun b : B => (a,b) ∈ M) (fun b => G.voteA x a (some b)) (G.voteA x a none)
    (fun i j hi hj => congrArg Prod.snd (hm.2.1 _ hi _ hj rfl))
  have rb b := oneRow (fun a : A => (a,b) ∈ M) (fun a => G.voteB x b (some a)) (G.voteB x b none)
    (fun i j hi hj => congrArg Prod.fst (hm.2.2 _ hi _ hj rfl))
  unfold Instance.deltaFrac Instance.voteAM Instance.voteBM
  simp_rw [Finset.sum_filter,ra,rb,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun b a => if (a,b) ∈ M then G.voteB x b none - G.voteB x b (some a) else 0)]
  unfold baseline; rw [sub_add_sub_comm]; congr 1
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _; by_cases h : (a,b) ∈ M <;> simp [costE,Instance.wt,h] <;> ring

private theorem spent {I : Type*} [Fintype I] (q : I → Prop) [DecidablePred q] (c : ℝ) (nn : 0 ≤ c)
    (unique : ∀ i j, q i → q j → i=j) : (∑ i, if q i then c else 0) ≤ c := by
  classical
  by_cases h : ∃ i, q i
  · obtain ⟨i,hi⟩ := h; have eq j : q j ↔ j=i := ⟨fun hj => unique j i hj hi,fun e => e ▸ hi⟩
    simp_rw [eq]; simp
  · push Not at h; simp [h,nn]

private theorem matchBudget {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (h : G.InP'G x α) : G.InPG x := by
  classical
  refine ⟨h.1,?_⟩; intro M hm
  let u a := α (.inl a) + G.voteA x a none
  let v b := α (.inr b) + G.voteB x b none
  have E a b (hab : (a,b) ∈ M) : costE G x a b ≤ u a + v b := by
    dsimp [costE,u,v]; linarith only [h.2.2.1 a b (hm.1 hab)]
  have ur a := spent (fun b : B => (a,b) ∈ M) (u a) (by dsimp [u]; linarith [h.2.2.2.1 a])
    (fun i j hi hj => congrArg Prod.snd (hm.2.1 _ hi _ hj rfl))
  have vr b := spent (fun a : A => (a,b) ∈ M) (v b) (by dsimp [v]; linarith [h.2.2.2.2 b])
    (fun i j hi hj => congrArg Prod.fst (hm.2.2 _ hi _ hj rfl))
  have bound : (∑ a, ∑ b, if (a,b) ∈ M then costE G x a b else 0) ≤
      (∑ a, ∑ b, if (a,b) ∈ M then u a else 0) + ∑ a, ∑ b, if (a,b) ∈ M then v b else 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro a _; rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro b _; by_cases e : (a,b) ∈ M <;> simp [e,E]
  rw [Finset.sum_comm (f := fun a b => if (a,b) ∈ M then v b else 0)] at bound
  have H := bound.trans (add_le_add (Finset.sum_le_sum (fun a _ => ur a)) (Finset.sum_le_sum (fun b _ => vr b)))
  simp only [u,v,Finset.sum_add_distrib] at H
  have hz := h.2.1; rw [Fintype.sum_sum_type] at hz
  rw [account G x M hm,baseline]; linarith

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (x : A → B → ℝ) :
    G.InPG x ↔ ∃ α : A ⊕ B → ℝ, G.InP'G x α := by
  classical
  refine ⟨?_,fun ⟨α,h⟩ => matchBudget G x α h⟩; intro hx
  let score (a : A) (y : A ⊕ B) : ℝ := match y with
    | .inl _ => 0 | .inr b => if (a,b) ∈ G.E then max 0 (costE G x a b) else 0
  let W (u v : A ⊕ B) : ℝ := u.elim (fun a => score a v) (fun _ => 0)
  obtain ⟨π,u,v,hu,hv,cover,value⟩ := assignDual W (fun i j => by cases i <;> cases j <;> simp [W,score]; split <;> positivity)
  let take (a : A) (b : B) := π (.inl a) = .inr b ∧ (a,b) ∈ G.E ∧ 0 < costE G x a b
  let M := Finset.univ.filter (fun p : A × B => take p.1 p.2)
  have mem a b : (a,b) ∈ M ↔ take a b := by simp [M]
  have hm : G.IsMatching M := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨a,b⟩ h; exact ((mem _ _).mp h).2.1
    · rintro ⟨a,b⟩ h ⟨_,d⟩ hd rfl; exact Prod.ext rfl (Sum.inr.inj (((mem _ _).mp h).1.symm.trans ((mem _ _).mp hd).1))
    · rintro ⟨a,b⟩ h ⟨c,_⟩ hc rfl; exact Prod.ext (Sum.inl.inj (π.injective (((mem _ _).mp h).1.trans ((mem _ _).mp hc).1.symm))) rfl
  have row a : W (.inl a) (π (.inl a)) = ∑ b, if (a,b) ∈ M then costE G x a b else 0 := by
    cases he : π (.inl a) with
    | inl i => simp [W,score,mem,take,he]
    | inr j =>
      rw [Finset.sum_eq_single j (fun b _ hj => by simp [mem,take,he,Ne.symm hj]) (by simp)]
      simp only [W,Sum.elim_inl,score,mem,take,he,true_and]
      by_cases h : (a,j) ∈ G.E
      · by_cases hp : 0 < costE G x a j
        · simp [h,hp,max_eq_right hp.le]
        · simp [h,hp,max_eq_left (le_of_not_gt hp)]
      · simp [h]
  have total : ∑ i, W i (π i) = ∑ a, ∑ b, if (a,b) ∈ M then costE G x a b else 0 := by
    rw [Fintype.sum_sum_type]; simp only [row,W,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  have hb := hx.2 M hm; rw [account _ _ _ hm, ← total] at hb
  rw [Fintype.sum_sum_type (f := u),Fintype.sum_sum_type (f := v)] at value
  have hdu := Finset.sum_nonneg (s := Finset.univ) (fun (b : B) _ => hu (.inr b))
  have hdv := Finset.sum_nonneg (s := Finset.univ) (fun (a : A) _ => hv (.inl a))
  let α : A ⊕ B → ℝ := Sum.elim (fun a => u (.inl a) - G.voteA x a none) (fun b => v (.inr b) - G.voteB x b none)
  have slack : ∑ i, α i ≤ 0 := by
    rw [Fintype.sum_sum_type]; simp only [α,Sum.elim_inl,Sum.elim_inr,Finset.sum_sub_distrib]
    unfold baseline at hb; linarith only [hb,value,hdu,hdv]
  have raise : ∃ β : A ⊕ B → ℝ, (∀ i, α i ≤ β i) ∧ ∑ i, β i = 0 := by
    cases isEmpty_or_nonempty (A ⊕ B) with
    | inl h => exact ⟨α,fun _ => le_rfl,by simp⟩
    | inr h =>
      let i := Classical.choice h
      refine ⟨fun j => α j - (if j=i then ∑ k, α k else 0),fun j => ?_,?_⟩
      · by_cases hj : j=i <;> simp only [hj, if_true, if_false, sub_zero] <;> linarith only [slack]
      · simp [Finset.sum_sub_distrib]
  obtain ⟨β,hβ,hz⟩ := raise
  refine ⟨β,hx.1,hz,?_,?_,?_⟩
  · intro a b he
    have H := cover (.inl a) (.inr b); simp [W,score,he] at H
    have H' := add_le_add (hβ (.inl a)) (hβ (.inr b)); simp only [α,Sum.elim_inl,Sum.elim_inr] at H'
    unfold costE at H; linarith
  · intro a; have H := hβ (.inl a); dsimp [α] at H; linarith [hu (.inl a)]
  · intro b; have H := hβ (.inr b); dsimp [α] at H; linarith [hv (.inr b)]

