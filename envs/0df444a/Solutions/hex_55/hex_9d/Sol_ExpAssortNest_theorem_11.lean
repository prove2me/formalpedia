-- Prove2me | solution 1 for ExpAssortNest.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:07:36.016165+00:00
-- url     : https://prove2.me/submissions/4aa01dcc-93e2-4f2a-aa99-dd6708b1caf4

import Definitions.hex_0f.hex_5b.Def_ExpAssortNest_AdaptiveDesign

open ExpAssortNest Finset
noncomputable section
variable {n : ℕ}
private abbrev NestPartition (n : ℕ) := Finpartition (univ : Finset (Fin n))
private def model (P : NestPartition n) : NestedLogit n where
  P := P
  v := fun _ => 1
  lam := fun N => if N.card = 1 then 1 else 0
  vNest := fun N => N.card
  v_pos := by simp
  lam_nonneg := by intros; split <;> norm_num
  lam_le_one := by intros; split <;> norm_num
  vNest_pos := by intro N h _; exact_mod_cast card_pos.mpr (P.nonempty_of_mem_parts h)
private lemma ident (P : NestPartition n) : (model P).Identifiable := by
  intro N h
  by_cases hc : N.card = 1 <;> simp [model,hc]
private def uniformObs (S : Finset (Fin n)) : Observation n
  | none => 1 / (1 + S.card)
  | some i => if i ∈ S then 1 / (1 + S.card) else 0
private def respects (P : NestPartition n) (S : Finset (Fin n)) :=
  ∀ N ∈ P.parts, ∀ i ∈ N, i ∈ S → N ⊆ S
private lemma obs_eq (P : NestPartition n) (S : Finset (Fin n)) (h : respects P S) :
    (fun x => (model P).phi x S) = uniformObs S := by
  classical
  have wt (N) (hN : N ∈ P.parts) : (model P).nestWeight N S = ((N ∩ S).card : ℝ) := by
    by_cases hi : (N ∩ S).Nonempty
    · obtain ⟨i,hi'⟩ := hi
      have e := inter_eq_left.mpr (h N hN i (mem_inter.mp hi').1 (mem_inter.mp hi').2)
      by_cases hc : N.card = 1 <;> simp [NestedLogit.nestWeight,model,hc,e,P.nonempty_of_mem_parts hN]
    · have e := not_nonempty_iff_eq_empty.mp hi
      by_cases hc : N.card = 1 <;> simp [NestedLogit.nestWeight,model,hc,e]
  have total : ∑ N ∈ P.parts, (model P).nestWeight N S = S.card := by
    simp_rw [sum_congr rfl wt]
    norm_cast
    rw [← card_biUnion]
    · congr 1
      ext i
      simp only [mem_biUnion, mem_inter]
      obtain ⟨N,hN,hi⟩ := P.exists_mem (mem_univ i)
      aesop
    · intro N hN K hK ne
      exact (P.disjoint hN hK ne).mono inter_subset_left inter_subset_left
  funext x
  cases x with
  | none => exact congrArg (fun t : ℝ => 1/(1+t)) total
  | some i =>
    change (if i ∈ S then _ else _) = _
    by_cases hi : i ∈ S
    · have hn : P.part i ∈ P.parts := P.part_mem.mpr (mem_univ i)
      have hn' : i ∈ P.part i ∩ S := mem_inter.mpr ⟨P.mem_part_self.mpr (mem_univ i),hi⟩
      have hp : (0:ℝ) < ((P.part i ∩ S).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hn'⟩
      simp only [hi, if_true, uniformObs]
      change (model P).nestWeight (P.part i) S / (1 + ∑ N ∈ P.parts, (model P).nestWeight N S) *
        (1 / ∑ _ ∈ P.part i ∩ S, (1:ℝ)) = _
      rw [wt _ hn,total]
      simp
      field_simp
    · simp [hi,uniformObs]
private lemma replay (pol : AdaptivePolicy n) (P : NestPartition n) (T : ℕ)
    (h : ∀ t < T, respects P (pol (transcript pol uniformObs t))) :
    transcript pol (fun S x => (model P).phi x S) T = transcript pol uniformObs T := by
  induction T with
  | zero => simp [transcript, obs_eq P univ (fun _ _ _ _ _ => subset_univ _)]
  | succ T ih =>
    simp only [transcript, ih (fun t ht => h t (by omega)), obs_eq _ _ (h T (by omega))]
theorem solution (n : ℕ) (pol : AdaptivePolicy n) (T : ℕ)
    (hid : EnablesIdentification pol T) : Nat.clog 2 n ≤ T := by
  classical
  let F := (range T).image (fun t => pol (transcript pol uniformObs t))
  let P : NestPartition n := Finpartition.atomise univ F
  obtain ⟨dec,hd⟩ := hid
  have agree (Q : NestPartition n) (h : ∀ t < T, respects Q (pol (transcript pol uniformObs t))) :
      dec (transcript pol uniformObs T) = Q.parts := by
    rw [← replay pol Q T h]
    exact hd _ (ident Q)
  have a := agree ⊥ (by
    intro t ht N hN i hi his
    obtain ⟨k,_,rfl⟩ := Finpartition.mem_bot_iff.mp hN
    simp_all)
  have b := agree P (by
    intro t ht N hN i hi his j hj
    obtain ⟨Q,_,rfl⟩ := (Finpartition.mem_atomise.mp hN).2
    have hm : pol (transcript pol uniformObs t) ∈ F := mem_image_of_mem _ (mem_range.mpr ht)
    simp only [mem_filter] at hi hj
    exact (hj.2 _ hm).mp ((hi.2 _ hm).mpr his))
  have e := congrArg Finset.card (a.symm.trans b)
  rw [Finpartition.card_bot,card_univ,Fintype.card_fin] at e
  apply Nat.clog_le_of_le_pow
  rw [e]
  apply Finpartition.card_atomise_le.trans
  apply Nat.pow_le_pow_right (by decide)
  exact card_image_le.trans (card_range T).le
