-- Prove2me | solution 1 for GenCountSampleLLL.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:32:21.974384+00:00
-- url     : https://prove2.me/submissions/e60bf27b-c0d2-404f-bf04-8809294d2b06

import Mathlib
import Definitions.hex_51.hex_e8.Def_GenCountSampleLLL_Inst


open scoped BigOperators ENNReal

namespace GenCountSampleLLL.Inst

noncomputable section

open GenCountSampleLLL GenCountSampleLLL.Inst Classical

variable (I : Inst)

lemma nuA_nonneg (σ : I.Assign) : 0 ≤ I.nuA σ :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

lemma sum_nuA : ∑ σ, I.nuA σ = 1 := by
  unfold Inst.nuA
  rw [show (∑ σ : I.Assign, ∏ v, (I.ν v (σ v)).toReal) = ∏ v, ∑ j, (I.ν v j).toReal from
    (Fintype.prod_sum (fun v (j : Fin (I.q v)) => (I.ν v j).toReal)).symm]
  apply Finset.prod_eq_one
  intro v _
  have h : ∑ j, I.ν v j = 1 := by rw [← (I.ν v).tsum_coe, tsum_fintype]
  rw [← ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top _ _), h]
  simp

lemma mem_Good (D : Finset (Fin I.m)) (σ : I.Assign) :
    σ ∈ I.Good D ↔ ∀ b ∈ D, ¬ I.bad b σ := by
  simp [Inst.Good]

lemma Z_eq (D : Finset (Fin I.m)) : I.Z D = ∑ σ, if σ ∈ I.Good D then I.nuA σ else 0 := by
  unfold Inst.Z
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma Z_nonneg (D : Finset (Fin I.m)) : 0 ≤ I.Z D :=
  Finset.sum_nonneg fun σ _ => I.nuA_nonneg σ

lemma Z_empty : I.Z ∅ = 1 := by
  rw [Z_eq, ← I.sum_nuA]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [if_pos ((I.mem_Good ∅ σ).2 (by simp))]

lemma Z_anti {E D : Finset (Fin I.m)} (h : E ⊆ D) : I.Z D ≤ I.Z E := by
  rw [Z_eq, Z_eq]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hD : σ ∈ I.Good D
  · rw [if_pos hD, if_pos ((I.mem_Good E σ).2 fun b hb => (I.mem_Good D σ).1 hD b (h hb))]
  · rw [if_neg hD]
    split_ifs
    · exact I.nuA_nonneg σ
    · exact le_rfl

/-- `ν(B_a ∩ Good(D⁻))`. -/
def W (D : Finset (Fin I.m)) (a : Fin I.m) : ℝ :=
  ∑ σ, if I.bad a σ ∧ σ ∈ I.Good (D.erase a) then I.nuA σ else 0

lemma W_nonneg (D : Finset (Fin I.m)) (a : Fin I.m) : 0 ≤ I.W D a :=
  Finset.sum_nonneg fun σ _ => by split_ifs <;> simp [I.nuA_nonneg σ]

lemma Z_split (D : Finset (Fin I.m)) (a : Fin I.m) (ha : a ∈ D) :
    I.Z (D.erase a) = I.Z D + I.W D a := by
  rw [Z_eq, Z_eq, W, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have key : σ ∈ I.Good D ↔ σ ∈ I.Good (D.erase a) ∧ ¬ I.bad a σ := by
    simp only [mem_Good]
    constructor
    · intro h
      exact ⟨fun b hb => h b (Finset.mem_of_mem_erase hb), h a ha⟩
    · rintro ⟨h1, h2⟩ b hb
      by_cases hba : b = a
      · subst hba; exact h2
      · exact h1 b (Finset.mem_erase.2 ⟨hba, hb⟩)
  by_cases h1 : σ ∈ I.Good (D.erase a) <;> by_cases h2 : I.bad a σ <;> simp [key, h1, h2]

lemma r_eq (D : Finset (Fin I.m)) (a : Fin I.m) : I.r D a = I.W D a / I.Z (D.erase a) := by
  unfold Inst.r Inst.mu W
  rw [Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h1 : I.bad a σ <;> by_cases h2 : σ ∈ I.Good (D.erase a) <;> simp [h1, h2]

lemma Z_step (D : Finset (Fin I.m)) (a : Fin I.m) (ha : a ∈ D) :
    I.Z D = I.Z (D.erase a) * (1 - I.r D a) := by
  have hs := I.Z_split D a ha
  have hW := I.W_nonneg D a
  have hZ := I.Z_nonneg D
  rw [r_eq]
  by_cases h0 : I.Z (D.erase a) = 0
  · rw [h0]; simp; linarith
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ h0]; linarith

lemma tele (c : ℝ) (x : Fin I.m → ℝ) (S : Finset (Fin I.m))
    (hcx : ∀ b, c * x b ≤ 1)
    (h : ∀ D ⊆ S, ∀ b ∈ D, I.r D b ≤ c * x b) (E F : Finset (Fin I.m))
    (hd : Disjoint E F) (hs : E ∪ F ⊆ S) :
    I.Z E * ∏ b ∈ F, (1 - c * x b) ≤ I.Z (E ∪ F) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert b F hb ih =>
    have hbE : b ∉ E := fun hbE => Finset.disjoint_left.1 hd hbE (Finset.mem_insert_self b F)
    have hd' : Disjoint E F := Finset.disjoint_of_subset_right (Finset.subset_insert b F) hd
    have hs' : E ∪ F ⊆ S :=
      (Finset.union_subset_union le_rfl (Finset.subset_insert b F)).trans hs
    have hmem : b ∈ E ∪ insert b F := Finset.mem_union_right _ (Finset.mem_insert_self b F)
    have herase : (E ∪ insert b F).erase b = E ∪ F := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hy, h1 | h1 | h1⟩
        · exact Or.inl h1
        · exact absurd h1 hy
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact ⟨fun e => hbE (e ▸ h1), Or.inl h1⟩
        · exact ⟨fun e => hb (e ▸ h1), Or.inr (Or.inr h1)⟩
    have hr := h _ hs b hmem
    have hstep := I.Z_step _ b hmem
    rw [herase] at hstep
    rw [hstep, Finset.prod_insert hb]
    have hZ := I.Z_nonneg (E ∪ F)
    have ih' := ih hd' hs'
    calc I.Z E * ((1 - c * x b) * ∏ b ∈ F, (1 - c * x b))
        = (I.Z E * ∏ b ∈ F, (1 - c * x b)) * (1 - c * x b) := by ring
      _ ≤ I.Z (E ∪ F) * (1 - c * x b) := by
          apply mul_le_mul_of_nonneg_right ih'
          linarith [hcx b]
      _ ≤ I.Z (E ∪ F) * (1 - I.r (E ∪ insert b F) b) := by
          apply mul_le_mul_of_nonneg_left _ hZ
          linarith

lemma bad_congr (b : Fin I.m) (σ τ : I.Assign) (h : ∀ v ∈ I.vbl b, σ v = τ v) :
    I.bad b σ ↔ I.bad b τ := by
  have : (fun v : {v // v ∈ I.vbl b} => σ v.1) = (fun v : {v // v ∈ I.vbl b} => τ v.1) :=
    funext fun (v : {v // v ∈ I.vbl b}) => h v.1 v.2
  unfold Inst.bad
  rw [this]

lemma indep (U : Finset (Fin I.n)) (A B : I.Assign → Prop)
    (hA : ∀ σ τ : I.Assign, (∀ v ∈ U, σ v = τ v) → (A σ ↔ A τ))
    (hB : ∀ σ τ : I.Assign, (∀ v, v ∉ U → σ v = τ v) → (B σ ↔ B τ)) :
    (∑ σ, if A σ ∧ B σ then I.nuA σ else 0) =
      (∑ σ, if A σ then I.nuA σ else 0) * (∑ σ, if B σ then I.nuA σ else 0) := by
  set e := Equiv.piEquivPiSubtypeProd (fun v => v ∈ U) (fun v => Fin (I.q v))
  have hsum : ∀ f : I.Assign → ℝ, ∑ σ, f σ = ∑ s, ∑ t, f (e.symm (s, t)) := by
    intro f
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
  set P : (∀ v : {v // v ∈ U}, Fin (I.q v)) → ℝ := fun s => ∏ v : {v // v ∈ U}, (I.ν v.1 (s v)).toReal
  set Q : (∀ v : {v // v ∉ U}, Fin (I.q v)) → ℝ := fun t => ∏ v : {v // v ∉ U}, (I.ν v.1 (t v)).toReal
  have hnu : ∀ s t, I.nuA (e.symm (s, t)) = P s * Q t := by
    intro s t
    unfold Inst.nuA
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ U)]
    simp only [P, Q]
    congr 1
    all_goals
      apply Finset.prod_congr
      · congr; try exact Subsingleton.elim _ _
      · intro v _
        simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, v.2]
  let σ0 : I.Assign := fun v => ⟨0, I.q_pos v⟩
  let s0 := (e σ0).1
  let t0 := (e σ0).2
  have hA' : ∀ s t, A (e.symm (s, t)) ↔ A (e.symm (s, t0)) := by
    intro s t
    apply hA
    intro v hv
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hv]
  have hB' : ∀ s t, B (e.symm (s, t)) ↔ B (e.symm (s0, t)) := by
    intro s t
    apply hB
    intro v hv
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hv]
  set a : (∀ v : {v // v ∈ U}, Fin (I.q v)) → ℝ := fun s => if A (e.symm (s, t0)) then P s else 0
  set b : (∀ v : {v // v ∉ U}, Fin (I.q v)) → ℝ := fun t => if B (e.symm (s0, t)) then Q t else 0
  have h1 : (∑ σ, I.nuA σ) = (∑ s, P s) * (∑ t, Q t) := by
    rw [hsum, Finset.sum_mul_sum]
    simp only [hnu]
  have hAB : (∑ σ, if A σ ∧ B σ then I.nuA σ else 0) = (∑ s, a s) * (∑ t, b t) := by
    rw [hsum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hnu]
    simp only [a, b, hA' s t, hB' s t]
    by_cases hA0 : A (e.symm (s, t0)) <;> by_cases hB0 : B (e.symm (s0, t)) <;> simp [hA0, hB0]
  have hAA : (∑ σ, if A σ then I.nuA σ else 0) = (∑ s, a s) * (∑ t, Q t) := by
    rw [hsum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hnu]
    simp only [a, hA' s t]
    by_cases hA0 : A (e.symm (s, t0)) <;> simp [hA0]
  have hBB : (∑ σ, if B σ then I.nuA σ else 0) = (∑ s, P s) * (∑ t, b t) := by
    rw [hsum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hnu]
    simp only [b, hB' s t]
    by_cases hB0 : B (e.symm (s0, t)) <;> simp [hB0]
  rw [I.sum_nuA] at h1
  rw [hAB, hAA, hBB]
  linear_combination (∑ s, a s) * (∑ t, b t) * h1

lemma W_le_indep (D S2 : Finset (Fin I.m)) (a : Fin I.m)
    (hS2 : S2 ⊆ D.erase a) (hdis : ∀ b ∈ S2, Disjoint (I.vbl b) (I.vbl a)) :
    I.W D a ≤ I.p a * I.Z S2 := by
  have hind := I.indep (I.vbl a) (I.bad a) (· ∈ I.Good S2)
    (fun σ τ h => I.bad_congr a σ τ h)
    (fun σ τ h => by
      simp only [mem_Good]
      refine forall₂_congr fun b hb => not_congr (I.bad_congr b σ τ fun v hv => h v ?_)
      exact Finset.disjoint_left.1 (hdis b hb) hv)
  have hp : I.p a = ∑ σ, if I.bad a σ then I.nuA σ else 0 := by
    unfold Inst.p; rw [Finset.sum_filter]
  rw [hp, Z_eq]
  refine le_of_le_of_eq ?_ (hind.trans (by congr; funext σ; congr))
  unfold W
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h1 : I.bad a σ ∧ σ ∈ I.Good (D.erase a)
  · rw [if_pos h1, if_pos ⟨h1.1, (I.mem_Good S2 σ).2 fun b hb =>
      (I.mem_Good _ σ).1 h1.2 b (hS2 hb)⟩]
  · rw [if_neg h1]
    split_ifs
    · exact I.nuA_nonneg σ
    · exact le_rfl

lemma r_le (c : ℝ) (x : Fin I.m → ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : ∀ b, 0 < x b ∧ x b < 1) (hLLL : I.LLLCond c x) :
    ∀ D : Finset (Fin I.m), ∀ a ∈ D, I.r D a ≤ c * x a := by
  have hcx : ∀ b, c * x b ≤ 1 := fun b => by nlinarith [hx b]
  have hcx' : ∀ b, 0 < 1 - c * x b := fun b => by nlinarith [hx b]
  intro D
  induction D using Finset.strongInduction with
  | H D ih =>
  intro a ha
  have h : ∀ D' ⊆ D.erase a, ∀ b ∈ D', I.r D' b ≤ c * x b := fun D' hD' =>
    ih D' (Finset.ssubset_of_subset_of_ssubset hD' (Finset.erase_ssubset ha))
  set S2 := (D.erase a).filter (fun b => Disjoint (I.vbl b) (I.vbl a))
  set S1 := (D.erase a).filter (fun b => ¬ Disjoint (I.vbl b) (I.vbl a))
  have hU : S2 ∪ S1 = D.erase a := Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint S2 S1 := Finset.disjoint_filter_filter_not _ _ _
  have hS1 : S1 ⊆ I.N2G a := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    have hba : b ≠ a := Finset.ne_of_mem_erase hb1
    have hne : (I.vbl a ∩ I.vbl b).Nonempty := by
      rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.1 hb2
    unfold Inst.N2G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hba, Or.inl ⟨Ne.symm hba, hne⟩⟩
  have hT1 := I.tele c x (D.erase a) hcx h S2 S1 hdisj (by rw [hU])
  rw [hU] at hT1
  have hT2 := I.tele c x (D.erase a) hcx h ∅ S2 (Finset.disjoint_empty_left _)
    (by rw [Finset.empty_union]; exact Finset.filter_subset _ _)
  rw [Finset.empty_union, Z_empty, one_mul] at hT2
  have hP2 : 0 < ∏ b ∈ S2, (1 - c * x b) := Finset.prod_pos fun b _ => hcx' b
  have hP1 : 0 < ∏ b ∈ S1, (1 - c * x b) := Finset.prod_pos fun b _ => hcx' b
  have hZ2 : 0 < I.Z S2 := lt_of_lt_of_le hP2 hT2
  have hZ : 0 < I.Z (D.erase a) := lt_of_lt_of_le (mul_pos hZ2 hP1) hT1
  have hN : ∏ b ∈ I.N2G a, (1 - x b) ≤ ∏ b ∈ S1, (1 - c * x b) := by
    rw [← Finset.prod_sdiff hS1]
    have h1 : ∏ b ∈ I.N2G a \ S1, (1 - x b) ≤ 1 :=
      Finset.prod_le_one (fun b _ => by linarith [hx b]) (fun b _ => by linarith [hx b])
    have h2 : ∏ b ∈ S1, (1 - x b) ≤ ∏ b ∈ S1, (1 - c * x b) :=
      Finset.prod_le_prod (fun b _ => by linarith [hx b]) (fun b _ => by nlinarith [hx b])
    have h3 : 0 ≤ ∏ b ∈ S1, (1 - x b) := Finset.prod_nonneg fun b _ => by linarith [hx b]
    nlinarith
  have hW := I.W_le_indep D S2 a (Finset.filter_subset _ _) (fun b hb => (Finset.mem_filter.1 hb).2)
  have hpa := hLLL a
  have hcxa : 0 ≤ c * x a := mul_nonneg hc0 (hx a).1.le
  rw [r_eq, div_le_iff₀ hZ]
  calc I.W D a ≤ I.p a * I.Z S2 := hW
    _ ≤ (c * x a * ∏ b ∈ I.N2G a, (1 - x b)) * I.Z S2 :=
        mul_le_mul_of_nonneg_right hpa hZ2.le
    _ ≤ (c * x a * ∏ b ∈ S1, (1 - c * x b)) * I.Z S2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hcxa) hZ2.le
    _ = c * x a * (I.Z S2 * ∏ b ∈ S1, (1 - c * x b)) := by ring
    _ ≤ c * x a * I.Z (D.erase a) := mul_le_mul_of_nonneg_left hT1 hcxa

end

end GenCountSampleLLL.Inst

open GenCountSampleLLL GenCountSampleLLL.Inst in
theorem solution (I : Inst) (x : Fin I.m → ℝ) (hx : ∀ b, 0 < x b ∧ x b < 1)
    (hLLL : I.LLLCond (1 / 100) x) :
    (∀ D : Finset (Fin I.m), 0 < I.Z D) ∧
    (∀ (D : Finset (Fin I.m)) (a : Fin I.m), a ∈ D → I.r D a ≤ 1 / 100 * x a) ∧
    (∀ D E : Finset (Fin I.m), E ⊆ D →
      1 ≤ I.Z E / I.Z D ∧ I.Z E / I.Z D ≤ ∏ b ∈ D \ E, 1 / (1 - 1 / 100 * x b)) := by
  have hr := I.r_le (1 / 100) x (by norm_num) (by norm_num) hx hLLL
  have hcx : ∀ b, (1 : ℝ) / 100 * x b ≤ 1 := fun b => by nlinarith [hx b]
  have hcx' : ∀ b, (0 : ℝ) < 1 - 1 / 100 * x b := fun b => by nlinarith [hx b]
  have htele := fun S E F => I.tele (1 / 100) x S hcx (fun D' _ => hr D') E F
  have hpos : ∀ D : Finset (Fin I.m), 0 < I.Z D := by
    intro D
    have h := htele D ∅ D (Finset.disjoint_empty_left _) (by simp)
    rw [Finset.empty_union, Z_empty, one_mul] at h
    exact lt_of_lt_of_le (Finset.prod_pos fun b _ => hcx' b) h
  refine ⟨hpos, hr, fun D E hED => ⟨?_, ?_⟩⟩
  · rw [one_le_div (hpos D)]
    exact I.Z_anti hED
  · have h := htele D E (D \ E) Finset.disjoint_sdiff (by rw [Finset.union_sdiff_of_subset hED])
    rw [Finset.union_sdiff_of_subset hED] at h
    have hP : 0 < ∏ b ∈ D \ E, (1 - 1 / 100 * x b) := Finset.prod_pos fun b _ => hcx' b
    rw [Finset.prod_div_distrib, Finset.prod_const_one, div_le_iff₀ (hpos D),
      one_div_mul_eq_div, le_div_iff₀ hP]
    exact h
