-- Prove2me | solution 1 for CardinalMatching.theorem_24
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:18:11.052119+00:00
-- url     : https://prove2.me/submissions/0d8dc11e-d731-441e-85cc-b6bf26717e47

import Theorems.hex_98.hex_64.Thm_CardinalMatching_lemma_12
import Theorems.hex_03.hex_15.Thm_CardinalMatching_lemma_13
import Theorems.hex_2c.hex_04.Thm_CardinalMatching_lemma_14
import Theorems.hex_17.hex_44.Thm_CardinalMatching_lemma_23
import Definitions.hex_56.hex_fe.Def_CardinalMatching_ModParams_xhat
import Definitions.hex_66.hex_90.Def_CardinalMatching_IsApproxHZ

open CardinalMatching Finset
set_option maxHeartbeats 1000000

private lemma chain_upper {n : ℕ} {a b v : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    {e : ℝ} (he : 0 < e) (ha : ∀ j, a j ≤ 1) (hb : ∀ j, b j ≤ 1)
    (hv : v ∈ interpChain σ e a b) (j : Fin n) : v j ≤ 1 := by
  unfold interpChain at hv
  replace hv := List.dropLast_subset _ hv
  obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hm
  dsimp
  split
  · exact hb _
  split
  · unfold stepValue
    split
    · rename_i h
      unfold stepCount at h
      have hlt := (lt_div_iff₀ he).mp (Nat.lt_ceil.mp h)
      split
      · rename_i hle
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlt
        linarith [hb j]
      · exact (sub_le_self _ (by positivity)).trans (ha j)
    · exact hb _
  · exact ha _

private lemma awesome {n : ℕ} (P : ModParams n) (h : P.Admissible)
    (a : P.Agent) (g : P.Good) (z : Fin (P.k / n)) :
    P.util a g ≤ P.util a (.inr z) := by
  have hu : ∀ i j, P.u i j ≤ 1 := fun i j => (h.2.1 i j).2
  rcases g with ⟨j,c⟩|w
  · rcases a with ⟨i,r⟩|(l|r)
    · exact (hu i j).trans (by norm_num : (1:ℝ) ≤ 2)
    · change P.interp.get l j ≤ 2
      generalize hv : P.interp.get l = v
      have hm : v ∈ P.interp := hv ▸ List.get_mem _ _
      unfold ModParams.interp interpVectors at hm
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hm
      obtain ⟨i', -, hi'⟩ := List.mem_flatMap.mp hi
      apply le_trans _ (by norm_num : (1:ℝ) ≤ 2)
      split at hi' <;> exact chain_upper _ h.2.2.2.2.1 (hu _) (hu _) hi' j
    · exact le_rfl
  · rcases a with ⟨i,r⟩|(l|r) <;> exact le_rfl

private lemma max_bundle {n : ℕ} (u p : Fin n → ℝ) (h : ∃ j, p j ≤ 1) :
    ∃ m : ℝ, IsGreatest {v : ℝ | ∃ y : Fin n → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
      ∑ j, p j * y j ≤ 1 ∧ v = ∑ j, u j * y j} m := by
  let K : Set (Fin n → ℝ) := {y | (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧ ∑ j, p j * y j ≤ 1}
  have closed : IsClosed K := by
    unfold K
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const))
  have compact : IsCompact K := by
    apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset closed
    intro y hy
    refine ⟨hy.1, fun j => ?_⟩
    exact (single_le_sum (f := y) (fun l _ => hy.1 l) (mem_univ j)).trans hy.2.1.le
  obtain ⟨j, hj⟩ := h
  have ne : K.Nonempty := by
    refine ⟨fun l => if l = j then 1 else 0, fun l => by dsimp; split <;> norm_num, by simp, ?_⟩
    simpa using hj
  obtain ⟨y, hy, hm⟩ := compact.exists_isMaxOn ne
    (show Continuous (fun w : Fin n → ℝ => ∑ j, u j * w j) by fun_prop).continuousOn
  refine ⟨_, ⟨y, hy.1, hy.2.1, hy.2.2, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, hsum, hc, rfl⟩
  exact hm (show w ∈ K from ⟨hw, hsum, hc⟩)


private lemma block {n k : ℕ} {E : Type} [Fintype E] (hk : 0 < (k:ℝ)) (hn : 0 < (n:ℝ))
    (he : Fintype.card E ≤ k / n)
    (w : Fin k → ((Fin n × Fin k) ⊕ E) → ℝ) (hw : ∀ c g, 0 ≤ w c g)
    (row : ∀ c, ∑ g, w c g = 1) (col : ∀ z, ∑ c, w c (.inr z) ≤ 1) :
    1 - 1/(n:ℝ) ≤ ∑ j : Fin n, (1/(k:ℝ)) * ∑ c, ∑ r, w c (.inl (j,r)) ∧
    ∑ j : Fin n, (1/(k:ℝ)) * ∑ c, ∑ r, w c (.inl (j,r)) ≤ 1 := by
  have ht := congrArg (fun f : Fin k → ℝ => ∑ c, f c) (funext row)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
  have hl : 0 ≤ ∑ c, ∑ z, w c (.inr z) :=
    sum_nonneg fun c _ => sum_nonneg fun z _ => hw _ _
  have hu : ∑ c, ∑ z, w c (.inr z) ≤ (k:ℝ)/n := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _z : E, (1:ℝ) := sum_le_sum fun z _ => col z
      _ = (Fintype.card E : ℝ) := by simp
      _ ≤ (k:ℝ)/n := (le_div_iff₀ hn).mpr (by exact_mod_cast
        ((Nat.mul_le_mul_right n he).trans (Nat.div_mul_le_self k n)))
  rw [← mul_sum, sum_comm, one_div (k:ℝ)]
  constructor
  · rw [le_inv_mul_iff₀ hk, mul_sub, mul_one, ← mul_div_assoc, mul_one]
    linarith
  · rw [inv_mul_le_iff₀ hk]; linarith

private lemma partialBlock {n k : ℕ} {E : Type} [Fintype E]
    (w : ((Fin n × Fin k) ⊕ E) → ℝ) (hw : ∀ g, 0 ≤ w g) (h : ∑ g, w g = 1)
    (i : Fin n) : ∑ c, w (.inl (i,c)) ≤ 1 := by
  rw [← h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact (single_le_sum (f := fun j => ∑ c, w (.inl (j,c)))
    (fun _ _ => sum_nonneg fun _ _ => hw _) (mem_univ i)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => hw _))


theorem solution {n : ℕ} (P : ModParams n) (x : P.Agent → P.Good → ℝ) (α : P.Agent → ℝ)
    (p : P.Good → ℝ) (q : P.Agent → ℝ) (hC : P.IsStep2Context x α p q)
    (hR : P.IsRescaled x α q) (hε : P.ε ≤ 1 / (5 * (n : ℝ) ^ 5)) :
    IsApproxHZ P.u (3 / (n : ℝ)) (P.xhat x) (P.phat p) := by
  obtain ⟨had, ⟨hr, hc, hx⟩, _, _, ha, _, ⟨hf, ho⟩, hp, _⟩ := id hC
  have hn : 0 < (n:ℝ) := by exact_mod_cast had.1
  have hk : 0 < (P.k:ℝ) := by exact_mod_cast had.2.2.1
  let c₀ : Fin P.k := ⟨0, had.2.2.1⟩
  let i₀ : Fin n := ⟨0, had.1⟩
  have price (j : Fin n) (c : Fin P.k) : P.phat p j = p (.inl (j,c)) := by
    unfold ModParams.phat
    have h (r : Fin P.k) : p (.inl (j,r)) = p (.inl (j,c)) := by
      apply lemma_14 P x α p q hC
      rintro (⟨_,_⟩|(_|_)) <;> rfl
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have cheap : ∃ j, P.phat p j ≤ 1 := by
    have hmin : ∃ g, p g ≤ 1 := by
      by_contra! hh
      let a : P.Agent := .inl (i₀,c₀)
      have hcost := (lemma_13 P x α p q hC a).2.2.2.1
      obtain ⟨g,hg⟩ : ∃ g, 0 < x a g := by
        by_contra! h
        have h0 := sum_nonpos (s := univ) (fun g _ => h g)
        rw [hr] at h0
        norm_num at h0
      have hl : ∑ j, x a j < ∑ j, p j * x a j := by
        apply sum_lt_sum
        · exact fun j _ => le_mul_of_one_le_left (hx _ _) (hh j).le
        · exact ⟨g, mem_univ _, lt_mul_of_one_lt_left hg (hh g)⟩
      rw [hr] at hl
      exact (not_lt_of_ge (hcost.trans (hR.1 a (by simp [a, ModParams.IsDummy])))) hl
    obtain ⟨⟨j,c⟩|z, hz⟩ := hmin
    · exact ⟨j, (price j c).trans_le hz⟩
    refine ⟨i₀, (price i₀ c₀).trans_le ?_⟩
    have hd := ho (fun g => min (p g) (p (.inr z))) q (by
      intro a g
      rw [← min_add_add_left]
      exact le_min (hf a g) ((mul_le_mul_of_nonneg_left (awesome P had a g z)
        (ha a).le).trans (hf a (.inr z))))
    by_contra! hh
    have hs : ∑ g, min (p g) (p (.inr z)) < ∑ g, p g :=
      sum_lt_sum (fun _ _ => min_le_left _ _)
        ⟨.inl (i₀,c₀), mem_univ _, lt_of_le_of_lt (min_le_right _ _) (hz.trans_lt hh)⟩
    exact (not_lt_of_ge hd) (add_lt_add_right hs _)
  have avg (i : Fin n) (w : Fin n → ℝ) :
      ∑ j, w j * P.xhat x i j =
      1/(P.k:ℝ) * ∑ c, ∑ j, ∑ r, w j * x (.inl (i,c)) (.inl (j,r)) := by
    rw [sum_comm (f := fun c j => ∑ r, w j * x (.inl (i,c)) (.inl (j,r))), Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    unfold ModParams.xhat
    rw [mul_left_comm]
    simp only [Finset.mul_sum]
  have one3 : (1:ℝ)/n ≤ 3/n := by gcongr; norm_num
  have rows (i : Fin n) : 1 - 1/(n:ℝ) ≤ ∑ j, P.xhat x i j ∧ ∑ j, P.xhat x i j ≤ 1 := by
    apply block hk hn (E := Fin (P.k/n)) (by simp) (fun c => x (.inl (i,c)))
      (fun _ _ => hx _ _) (fun _ => hr _)
    exact fun z => partialBlock (fun a => x a (.inr z)) (fun _ => hx _ _) (hc _) i
  refine ⟨fun i j => mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hx _ _), fun j => by rw [price j c₀]; exact hp _,
    fun i => ⟨(sub_le_sub_left one3 _).trans (rows i).1, (rows i).2⟩, ?_, ?_, ?_⟩
  · intro j
    have size := (lemma_12 P had).1
    simp only [ModParams.Agent, ModParams.Good, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin] at size
    have h := block hk hn (E := Fin P.interp.length ⊕ Fin (P.k/n - P.interp.length))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (fun c a => x a (.inl (j,c))) (fun _ _ => hx _ _) (fun _ => hc _)
      (fun z => partialBlock (x (.inr z)) (hx _) (hr _) j)
    have eq (i : Fin n) : P.xhat x i j =
        1/(P.k:ℝ) * ∑ r, ∑ c, x (.inl (i,c)) (.inl (j,r)) := by
      unfold ModParams.xhat
      rw [sum_comm]
    simp only [eq]
    exact ⟨(sub_le_sub_left one3 _).trans h.1, h.2⟩

  · intro i
    rw [avg]
    rw [one_div, inv_mul_le_iff₀ hk, mul_one]
    refine le_trans (b := ∑ _ : Fin P.k, (1:ℝ)) (sum_le_sum ?_) (by simp)
    intro c _
    let a : P.Agent := .inl (i,c)
    have hcost := (lemma_13 P x α p q hC a).2.2.2.1.trans
      (hR.1 a (by simp [a, ModParams.IsDummy]))
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hcost
    refine le_trans ?_ ((le_add_of_nonneg_right (sum_nonneg (fun z _ =>
      mul_nonneg (hp (.inr z)) (hx a (.inr z))))).trans hcost)
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro r _
    rw [price j r]
  · intro i
    obtain ⟨m, hm⟩ := max_bundle (P.u i) (P.phat p) cheap
    refine ⟨m, hm, ?_⟩
    obtain ⟨y, hy, hys, hpy, rfl⟩ := hm.1
    let v := ∑ j, P.u i j * y j
    have hv : v ≤ 1 := by
      calc
        v ≤ ∑ j, y j := sum_le_sum fun j _ =>
          mul_le_of_le_one_left (hy j) (had.2.1 i j).2
        _ = _ := hys
    let δ := 1/(n:ℝ)
    have hδ : 0 ≤ δ := by unfold δ; positivity
    have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast had.1) hn.le)
    have low (a : P.Agent) (hadum : ¬ P.IsDummy a) : 1 - δ ≤ P.budget x α q a := by
      obtain ⟨b, hb, hb'⟩ := hR.2
      have hbnd := (le_abs_self _).trans (lemma_23 P x α p q hC hR b a hb hadum)
      rw [hb'] at hbnd
      have hs : 5 * P.ε * (n:ℝ)^4 ≤ δ := by
        calc
          _ ≤ 5 * (1/(5*(n:ℝ)^5)) * (n:ℝ)^4 := by gcongr
          _ = _ := by unfold δ; field_simp
      linarith
    have bound (c : Fin P.k) :
        v - δ - 2 ≤ ∑ j, ∑ r, (P.u i j - 2) * x (.inl (i,c)) (.inl (j,r)) := by
      let a : P.Agent := .inl (i,c)
      have hb := low a (by simp [a, ModParams.IsDummy])
      have hd : α a * v ≤ q a + 1 := by
        unfold v
        rw [Finset.mul_sum]
        calc
          _ ≤ ∑ j, (q a + P.phat p j) * y j := by
            apply sum_le_sum
            intro j _
            rw [← mul_assoc, price j c₀]
            exact mul_le_mul_of_nonneg_right (hf a (.inl (j,c₀))) (hy j)
          _ ≤ _ := by
            simp only [add_mul, sum_add_distrib, ← Finset.mul_sum, hys, mul_one]
            linarith
      have hq := hC.2.2.2.2.2.2.2.2 a
      have ht : v - δ ≤ ∑ g, P.util a g * x a g := by
        apply le_of_mul_le_mul_left _ (ha a)
        unfold ModParams.budget at hb
        calc
          _ ≤ α a * ((1-δ)*v) := mul_le_mul_of_nonneg_left (by nlinarith) (ha a).le
          _ = (1-δ)*(α a*v) := by ring
          _ ≤ (1-δ)*(q a+1) := mul_le_mul_of_nonneg_left hd h1
          _ ≤ _ := by nlinarith
      have ht' : v - δ - 2 ≤ ∑ g, (P.util a g - 2) * x a g := by
        simp only [sub_mul, sum_sub_distrib, ← Finset.mul_sum, hr a, mul_one]
        linarith
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at ht'
      simpa [a, ModParams.util] using ht'
    have hsum := sum_le_sum (s := univ) (fun c _ => bound c)
    have hfinal : v - δ - 2 ≤ ∑ j, (P.u i j - 2) * P.xhat x i j := by
      rw [avg, one_div, le_inv_mul_iff₀ hk]
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
    simp only [sub_mul, sum_sub_distrib, ← Finset.mul_sum] at hfinal
    unfold δ v at hfinal
    rw [show (3:ℝ)/n = 3*(1/n) by ring]
    linarith only [hfinal, (rows i).1]

