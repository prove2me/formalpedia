-- Prove2me | solution 1 for SignFreeOracle.Separation.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:04:59.326817+00:00
-- url     : https://prove2.me/submissions/b496134b-6aac-4749-955c-4b48cc1c69ae

import Theorems.hex_5e.hex_0e.Thm_SignFreeOracle_Separation_proposition_4_1
import Theorems.hex_74.hex_3b.Thm_SignFreeOracle_Separation_lemma_4_2
import Theorems.hex_89.hex_7e.Thm_SignFreeOracle_Separation_Indist_boundary_exploration

set_option autoImplicit false


open SignFreeOracle.Separation QAlgorithms.Complexity DynOracleConn

namespace LBG44

lemma transcript_snd {Q Ans R : Type} (t : ProbeTree Q Ans R) (O : Q → Ans) :
    ∀ e ∈ t.transcript O, e.2 = O e.1 := by
  induction t with
  | done r => simp [ProbeTree.transcript]
  | probe q k ih =>
    intro e he
    simp only [ProbeTree.transcript, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact ih _ e he

lemma run_eq_of_agree {Q Ans R : Type} (t : ProbeTree Q Ans R) (O1 O2 : Q → Ans)
    (h : ∀ e ∈ t.transcript O1, O2 e.1 = O1 e.1) : t.run O1 = t.run O2 := by
  induction t with
  | done r => rfl
  | probe q k ih =>
    simp only [ProbeTree.transcript, List.mem_cons] at h
    have hq : O2 q = O1 q := h _ (Or.inl rfl)
    simp only [ProbeTree.run]
    rw [hq]
    exact ih _ (fun e he => h e (Or.inr he))

lemma getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some a => left; simp only [Option.getD_some]; exact List.mem_of_getElem? h

lemma anyGraphQuery_spec {N : ℕ} (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N))
    (x : Fin N) (i : ℕ) :
    G.Adj (π.symm x) (π.symm (anyGraphQuery G π (x, i))) ∨ anyGraphQuery G π (x, i) = x := by
  classical
  unfold anyGraphQuery
  rcases getD_mem_or ((Finset.univ.filter fun y => G.Adj (π.symm x) (π.symm y)).sort (· ≤ ·)) i x
    with h | h
  · left
    rw [Finset.mem_sort, Finset.mem_filter] at h
    exact h.2
  · right; exact h

lemma anyGraphQuery_isolated {N : ℕ} (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N))
    (x : Fin N) (i : ℕ) (hx : ¬ ∃ v, G.Adj (π.symm x) v) : anyGraphQuery G π (x, i) = x := by
  rcases anyGraphQuery_spec G π x i with h | h
  · exact absurd ⟨_, h⟩ hx
  · exact h

lemma oracle_agree {N : ℕ} (Yes No : SimpleGraph (Fin N)) (R Bd : Set (Fin N))
    (hle : ∀ u v, No.Adj u v → Yes.Adj u v)
    (hd : ∀ (π : Equiv.Perm (Fin N)) x i, π.symm x ∈ R \ Bd →
      anyGraphQuery No π (x, i) = anyGraphQuery Yes π (x, i))
    (π : Equiv.Perm (Fin N)) (x : Fin N) (i : ℕ)
    (hx : ¬ (π.symm x ∈ Bd ∨ (π.symm x ∉ R ∧ ∃ v, Yes.Adj (π.symm x) v))) :
    anyGraphQuery No π (x, i) = anyGraphQuery Yes π (x, i) := by
  push Not at hx
  by_cases hR : π.symm x ∈ R
  · exact hd π x i ⟨hR, hx.1⟩
  · have hiso : ¬ ∃ v, Yes.Adj (π.symm x) v := by
      rintro ⟨v, hv⟩; exact hx.2 hR v hv
    have hiso' : ¬ ∃ v, No.Adj (π.symm x) v := by
      rintro ⟨v, hv⟩; exact hiso ⟨v, hle _ _ hv⟩
    rw [anyGraphQuery_isolated _ _ _ _ hiso, anyGraphQuery_isolated _ _ _ _ hiso']

lemma first_bad {N : ℕ} (Yes : SimpleGraph (Fin N)) (R Bd : Set (Fin N))
    (π : Equiv.Perm (Fin N)) (seed : Set (Fin N))
    (hF1 : ∀ v ∈ R \ Bd, ∀ w, Yes.Adj v w → w ∈ R)
    (hseed : ∀ x ∈ seed, π.symm x ∈ R ∨ ¬ ∃ v, Yes.Adj (π.symm x) v)
    (h : List ((Fin N × ℕ) × Fin N))
    (hans : ∀ e ∈ h, e.2 = anyGraphQuery Yes π e.1)
    (hbad : ∃ e ∈ h, π.symm e.1.1 ∈ Bd ∨ (π.symm e.1.1 ∉ R ∧ ∃ v, Yes.Adj (π.symm e.1.1) v)) :
    FreshNonisolated Yes π seed h ∨ ∃ e ∈ h, π.symm e.1.1 ∈ Bd := by
  classical
  by_cases hBd : ∃ e ∈ h, π.symm e.1.1 ∈ Bd
  · exact Or.inr hBd
  left
  push Not at hBd
  have hex : ∃ k : ℕ, ∃ e : (Fin N × ℕ) × Fin N, h[k]? = some e ∧
      (π.symm e.1.1 ∈ Bd ∨ (π.symm e.1.1 ∉ R ∧ ∃ v, Yes.Adj (π.symm e.1.1) v)) := by
    obtain ⟨e, he, hb⟩ := hbad
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    exact ⟨k, e, hk, hb⟩
  obtain ⟨e, hk, hb⟩ := Nat.find_spec hex
  have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  have heh : e ∈ h := List.mem_of_getElem? hk
  have hbR : π.symm e.1.1 ∉ R ∧ ∃ v, Yes.Adj (π.symm e.1.1) v := by
    rcases hb with hb | hb
    · exact absurd hb (hBd e heh)
    · exact hb
  refine ⟨Nat.find hex, e, hk, ?_, ?_, hbR.2⟩
  · intro hs
    rcases hseed _ hs with h1 | h1
    · exact hbR.1 h1
    · exact h1 hbR.2
  · intro old hold heq
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hold
    rw [List.getElem?_take] at hj
    split_ifs at hj with hjk
    have hnb := hmin j hjk
    push Not at hnb
    have hnb' := hnb old hj
    have holdh : old ∈ h := List.mem_of_getElem? hj
    have hans' := hans old holdh
    rcases anyGraphQuery_spec Yes π old.1.1 old.1.2 with ha | ha
    · rw [← hans'] at ha
      have hR : π.symm old.1.1 ∈ R := by
        by_contra hR
        exact hnb'.2 hR _ ha
      have := hF1 _ ⟨hR, hBd old holdh⟩ _ ha
      rw [← heq] at this
      exact hbR.1 this
    · rw [← hans'] at ha
      rw [ha] at heq
      rw [heq] at hbR
      obtain ⟨v, hv⟩ := hbR.2
      exact hnb'.2 hbR.1 v hv

lemma acc_diff {N : ℕ} {Input : Type} (A : RandomQuery (Fin N × ℕ) (Fin N) Input) (inp : Input)
    (Yes No : SimpleGraph (Fin N)) (R Bd : Set (Fin N)) (π : Equiv.Perm (Fin N))
    (seed : Set (Fin N))
    (hle : ∀ u v, No.Adj u v → Yes.Adj u v)
    (hd : ∀ (π : Equiv.Perm (Fin N)) x i, π.symm x ∈ R \ Bd →
      anyGraphQuery No π (x, i) = anyGraphQuery Yes π (x, i))
    (hF1 : ∀ v ∈ R \ Bd, ∀ w, Yes.Adj v w → w ∈ R)
    (hseed : ∀ x ∈ seed, π.symm x ∈ R ∨ ¬ ∃ v, Yes.Adj (π.symm x) v)
    (Ev : List ((Fin N × ℕ) × Fin N) → Prop)
    (hEv : ∀ h, FreshNonisolated Yes π seed h → Ev h) :
    |A.accept (anyGraphQuery Yes π) inp - A.accept (anyGraphQuery No π) inp| ≤
      traceProbability A (anyGraphQuery Yes π) inp Ev +
      traceProbability A (anyGraphQuery Yes π) inp
        (fun h => ∃ e ∈ h, π.symm e.1.1 ∈ Bd) := by
  classical
  have key : ∀ r, (A.tree inp r).run (anyGraphQuery Yes π) ≠ (A.tree inp r).run (anyGraphQuery No π) →
      Ev ((A.tree inp r).transcript (anyGraphQuery Yes π)) ∨
      ∃ e ∈ (A.tree inp r).transcript (anyGraphQuery Yes π), π.symm e.1.1 ∈ Bd := by
    intro r hne
    have hex : ∃ e ∈ (A.tree inp r).transcript (anyGraphQuery Yes π),
        anyGraphQuery No π e.1 ≠ anyGraphQuery Yes π e.1 := by
      by_contra hc
      push Not at hc
      exact hne (run_eq_of_agree _ _ _ hc)
    obtain ⟨e, he, hne'⟩ := hex
    have hbad : π.symm e.1.1 ∈ Bd ∨ (π.symm e.1.1 ∉ R ∧ ∃ v, Yes.Adj (π.symm e.1.1) v) := by
      by_contra hc
      exact hne' (oracle_agree Yes No R Bd hle hd π e.1.1 e.1.2 hc)
    rcases first_bad Yes R Bd π seed hF1 hseed _ (transcript_snd _ _) ⟨e, he, hbad⟩ with h1 | h1
    · exact Or.inl (hEv _ h1)
    · exact Or.inr h1
  unfold RandomQuery.accept traceProbability
  beta_reduce
  have hc : (0:ℝ) < 2 ^ A.coins := by positivity
  rw [← sub_div, abs_div, abs_of_pos hc, ← add_div, div_le_div_iff_of_pos_right hc]
  set S1 := Finset.univ.filter fun r => (A.tree inp r).run (anyGraphQuery Yes π) = true
  set S2 := Finset.univ.filter fun r => (A.tree inp r).run (anyGraphQuery No π) = true
  set F := Finset.univ.filter fun r => Ev ((A.tree inp r).transcript (anyGraphQuery Yes π))
  set D := Finset.univ.filter fun r =>
    ∃ e ∈ (A.tree inp r).transcript (anyGraphQuery Yes π), π.symm e.1.1 ∈ Bd
  have h1 : S1.card ≤ S2.card + F.card + D.card := by
    have : S1 ⊆ S2 ∪ F ∪ D := by
      intro r hr
      simp only [S1, S2, F, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      by_cases h2 : (A.tree inp r).run (anyGraphQuery No π) = true
      · exact Or.inl (Or.inl h2)
      · rcases key r (by rw [hr]; exact fun h => h2 h.symm) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    calc S1.card ≤ (S2 ∪ F ∪ D).card := Finset.card_le_card this
      _ ≤ (S2 ∪ F).card + D.card := Finset.card_union_le _ _
      _ ≤ S2.card + F.card + D.card := by
        have := Finset.card_union_le S2 F; omega
  have h2 : S2.card ≤ S1.card + F.card + D.card := by
    have : S2 ⊆ S1 ∪ F ∪ D := by
      intro r hr
      simp only [S1, S2, F, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      by_cases h2 : (A.tree inp r).run (anyGraphQuery Yes π) = true
      · exact Or.inl (Or.inl h2)
      · rcases key r (by rw [hr]; exact h2) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    calc S2.card ≤ (S1 ∪ F ∪ D).card := Finset.card_le_card this
      _ ≤ (S1 ∪ F).card + D.card := Finset.card_union_le _ _
      _ ≤ S1.card + F.card + D.card := by
        have := Finset.card_union_le S1 F; omega
  have h1' : (S1.card : ℝ) ≤ S2.card + F.card + D.card := by exact_mod_cast h1
  have h2' : (S2.card : ℝ) ≤ S1.card + F.card + D.card := by exact_mod_cast h2
  rw [abs_sub_le_iff]
  constructor
  · have : (S1.card : ℝ) - S2.card ≤ F.card + D.card := by linarith
    refine le_of_le_of_eq this ?_
    congr 3; ext r; simp [D]
  · have : (S2.card : ℝ) - S1.card ≤ F.card + D.card := by linarith
    refine le_of_le_of_eq this ?_
    congr 3; ext r; simp [D]

lemma extMean_abs_sub_le {N : ℕ} (σ : PartialLabel N) (f g h1 h2 : Equiv.Perm (Fin N) → ℝ)
    (h : ∀ π, Extends σ π → |f π - g π| ≤ h1 π + h2 π) :
    |extensionMean σ f - extensionMean σ g| ≤ extensionMean σ h1 + extensionMean σ h2 := by
  classical
  unfold extensionMean
  rw [← sub_div, ← add_div, abs_div, Nat.abs_cast]
  gcongr
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun π hπ => h π (Finset.mem_filter.1 hπ).2)

def TWF (t : TreeShape) : Prop := 1 ≤ t.size ∧ ∀ e ∈ t.edges, e.1 < t.size ∧ e.2 < t.size

lemma place_bound : ∀ (ts : List TreeShape) (o : ℕ), (∀ t ∈ ts, TWF t) →
    ∀ e ∈ (placeChildren o ts).1,
      e.1 < o + (ts.map TreeShape.size).sum ∧ e.2 < o + (ts.map TreeShape.size).sum
  | [], o, _, e, he => by simp [placeChildren] at he
  | t :: ts, o, h, e, he => by
    have ht := h t (List.mem_cons_self ..)
    have hts : ∀ t ∈ ts, TWF t := fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    have ih := place_bound ts (o + t.size) hts
    simp only [placeChildren, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    simp only [List.map_cons, List.sum_cons]
    rcases he with rfl | ⟨e0, he0, rfl⟩ | he
    · have := ht.1; constructor <;> simp <;> omega
    · have := ht.2 e0 he0; constructor <;> simp <;> omega
    · have := ih e he; omega

lemma treeNode_wf (b : Bool) (cs : List TreeShape) (h : ∀ t ∈ cs, TWF t) : TWF (treeNode b cs) := by
  refine ⟨by simp [treeNode], ?_⟩
  intro e he
  have := place_bound cs 1 h e he
  simpa [treeNode] using this

lemma perfectDecorated_wf (br : ℕ) (att : List TreeShape) (hatt : ∀ t ∈ att, TWF t) :
    ∀ d, TWF (perfectDecorated br att d)
  | 0 => by simp only [perfectDecorated]; exact treeNode_wf _ _ (by simp)
  | d + 1 => by
    simp only [perfectDecorated]
    refine treeNode_wf _ _ ?_
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]; exact perfectDecorated_wf br att hatt d
    · exact hatt t ht

lemma treeList_wf (n : ℕ) : ∀ k, ∀ t ∈ treeList n k, TWF t
  | 0 => by simp [treeList]
  | k + 1 => by
    intro t ht
    simp only [treeList, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact treeList_wf n k t ht
    · apply perfectDecorated_wf
      intro t' ht'
      simp only [List.mem_flatMap, List.mem_replicate] at ht'
      obtain ⟨t0, ht0, -, h⟩ := ht'
      rw [h]
      exact treeList_wf n k t0 ht0

lemma baseForest_wf (n : ℕ) : ∀ t ∈ baseForest n, TWF t := by
  intro t ht
  simp only [baseForest, List.mem_flatMap, List.mem_replicate] at ht
  obtain ⟨t0, ht0, -, h⟩ := ht
  rw [h]
  exact treeList_wf n _ t0 ht0

lemma deco_bound (n NB : ℕ) : ∀ e ∈ decorationEdges n NB,
    e.1 < nonisolatedSize n NB ∧ e.2 < nonisolatedSize n NB := by
  intro e he
  simp only [decorationEdges, List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨u, hu, e0, he0, rfl⟩ := he
  have hb := place_bound (baseForest n) 1 (baseForest_wf n) e0 he0
  have hfs : ((baseForest n).map TreeShape.size).sum = forestSize n := rfl
  rw [hfs] at hb
  have tr : ∀ j, j < 1 + forestSize n →
      (if j = 0 then u else NB + u * forestSize n + j - 1) < nonisolatedSize n NB := by
    intro j hj
    unfold nonisolatedSize
    have h1 : (u + 1) * forestSize n ≤ NB * forestSize n := Nat.mul_le_mul_right _ hu
    have h2 : (u + 1) * forestSize n = u * forestSize n + forestSize n := by ring
    have h3 : NB * (1 + forestSize n) = NB + NB * forestSize n := by ring
    rw [h3]
    split_ifs with h0
    · omega
    · omega
  exact ⟨tr _ hb.1, tr _ hb.2⟩

lemma adj_lt (n NB : ℕ) (B : SimpleGraph (Fin NB)) (v w : Fin (2 ^ bits n))
    (h : (yesGraph n NB B).Adj v w) : v.val < nonisolatedSize n NB := by
  rcases h.2 with ⟨hv, -, -⟩ | he | he
  · unfold nonisolatedSize
    have : NB ≤ NB * (1 + forestSize n) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · exact (deco_bound n NB _ he).1
  · exact (deco_bound n NB _ he).2

lemma U_retained (n NB : ℕ) (B : SimpleGraph (Fin NB)) (U : Set (Fin (2 ^ bits n)))
    (v : Fin (2 ^ bits n)) (hv : v ∈ U) (w : Fin (2 ^ bits n))
    (h : (yesGraph n NB B).Adj v w) : v ∈ retained n NB B U := by
  have hlt := adj_lt n NB B v w h
  obtain ⟨w0, hw0⟩ : ∃ w0, baseProjection n NB v = some w0 := by
    unfold baseProjection
    by_cases h1 : v.val < NB
    · exact ⟨_, dif_pos h1⟩
    · rw [dif_neg h1, if_pos hlt]
      have hj : (v.val - NB) / forestSize n < NB := by
        unfold nonisolatedSize at hlt
        have h3 : NB * (1 + forestSize n) = NB + NB * forestSize n := by ring
        rw [h3] at hlt
        have hpos : 0 < forestSize n := by
          rcases Nat.eq_zero_or_pos (forestSize n) with h0 | h0
          · rw [h0] at hlt; omega
          · exact h0
        rw [Nat.div_lt_iff_lt_mul hpos]
        omega
      exact ⟨_, dif_pos hj⟩
  have hmem : w0 ∈ seedClosure n NB B U := by
    unfold seedClosure SignFreeOracle.Separation.closure
    exact Set.mem_iInter₂.2 fun S hS => hS.1 ⟨v, hv, hw0⟩
  left
  show baseDistance n NB B (seedClosure n NB B U) v ≤ _
  unfold baseDistance
  rw [hw0]
  simp only
  refine (iInf_le _ ⟨w0, hmem⟩).trans ?_
  simp

end LBG44

open SignFreeOracle.Separation QAlgorithms.Complexity LBG44

theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
    ∀ (U : Set (Fin (2 ^ bits n))) (σ : PartialLabel (2 ^ bits n)),
      U.ncard ≤ 2 ^ Nat.sqrt n → (∀ v, (σ.val v).isSome ↔ v ∈ U) →
    ∀ (q : ℕ) (A : RandomQuery (Fin (2 ^ bits n) × ℕ) (Fin (2 ^ bits n))
        (Finset (Fin (2 ^ bits n)))), q < 2 ^ Nat.sqrt n → A.budget q →
      |extensionMean σ (fun π => A.accept (anyGraphQuery (yesGraph n NB B) π) (fixedSeed σ)) -
        extensionMean σ (fun π => A.accept (anyGraphQuery (noGraph n NB B U) π) (fixedSeed σ))| ≤
          (2 : ℝ) ^ (-(n : ℝ) * logN n) := by
  obtain ⟨n1, h41⟩ := proposition_4_1
  obtain ⟨n2, h42⟩ := lemma_4_2
  obtain ⟨n3, hbd⟩ := SignFreeOracle.Separation.Indist.boundary_exploration
  refine ⟨max (max n1 n2) (max n3 2), ?_⟩
  intro n hn hadm NB B hB U σ hU hσU q A hq hA
  have hn1 : n1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : n2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : n3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn4 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hL : 1 ≤ logN n := by
    unfold logN
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (2:ℝ) ≤ n := by exact_mod_cast hn4
    simpa using this
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn4
  -- |U| ≤ 2^bits / 2
  have hUhalf : U.ncard ≤ 2 ^ bits n / 2 := by
    have hb : Nat.sqrt n + 1 ≤ bits n := by
      have h1 : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ n + 1 := by
        push_cast; have := Nat.sqrt_le_self n
        have : (Nat.sqrt n : ℝ) ≤ n := by exact_mod_cast this
        linarith
      have h2 : (n:ℝ) + 1 ≤ bits n := by
        rw [hadm.2.2.2]
        have hL2 : (1:ℝ) ≤ (logN n) ^ 2 := one_le_pow₀ hL
        have hn3' : (n:ℝ) ≤ (n:ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        nlinarith
      exact_mod_cast h1.trans h2
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc U.ncard * 2 ≤ 2 ^ Nat.sqrt n * 2 := Nat.mul_le_mul_right _ hU
      _ = 2 ^ (Nat.sqrt n + 1) := by rw [pow_succ]
      _ ≤ 2 ^ bits n := Nat.pow_le_pow_right (by norm_num) hb
  obtain ⟨hN, -, -, hD, -⟩ := h41 n hn1 hadm NB B hB U
  set Yes := yesGraph n NB B
  set No := noGraph n NB B U
  set R := retained n NB B U
  set Bd := boundary n NB B U
  have hle : ∀ u v, No.Adj u v → Yes.Adj u v := fun u v h => h.1
  have hd : ∀ (π : Equiv.Perm (Fin (2 ^ bits n))) x i, π.symm x ∈ R \ Bd →
      anyGraphQuery No π (x, i) = anyGraphQuery Yes π (x, i) := fun π x i h => hD π x i h
  have hF1 : ∀ v ∈ R \ Bd, ∀ w, Yes.Adj v w → w ∈ R := by
    intro v hv w hw
    have : w ∈ No.neighborSet v := by
      rw [hN v hv]; exact hw
    exact this.2.2
  have hstep : ∀ π, Extends σ π →
      |A.accept (anyGraphQuery Yes π) (fixedSeed σ) - A.accept (anyGraphQuery No π) (fixedSeed σ)| ≤
        traceProbability A (anyGraphQuery Yes π) (fixedSeed σ)
          (fun history => FreshNonisolated Yes π (fixedSeed σ : Set _) history ∨
            ¬ RootedAddresses Yes π (fixedSeed σ : Set _) history) +
        traceProbability A (anyGraphQuery Yes π) (fixedSeed σ)
          (fun history => ∃ e ∈ history, π.symm e.1.1 ∈ Bd) := by
    intro π hπ
    refine acc_diff A (fixedSeed σ) Yes No R Bd π (fixedSeed σ : Set _) hle hd hF1 ?_ _
      (fun h hf => Or.inl hf)
    intro x hx
    classical
    have hx' : x ∈ fixedSeed σ := hx
    unfold fixedSeed at hx'
    obtain ⟨v, hv⟩ := (Finset.mem_filter.1 hx').2
    have hπv : π v = x := hπ v x hv
    have hvU : v ∈ U := (hσU v).1 (by rw [hv]; rfl)
    have hsv : π.symm x = v := by rw [← hπv]; simp
    rw [hsv]
    by_cases hiso : ∃ w, Yes.Adj v w
    · obtain ⟨w, hw⟩ := hiso
      exact Or.inl (U_retained n NB B U v hvU w hw)
    · exact Or.inr hiso
  have hmain := extMean_abs_sub_le σ _ _ _ _ hstep
  have h42' := h42 n hn2 hadm NB B hB U σ hUhalf hσU Yes (Or.inl rfl) q A hA
  have hbd' := hbd n hn3 hadm NB B hB U σ hU hσU q A hq hA
  -- arithmetic
  have harith : (q : ℝ) * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * (logN n) ^ 2) ≤
      (2 : ℝ) ^ (-(n : ℝ) * logN n) / 2 := by
    have hq' : (q : ℝ) ≤ (2:ℝ) ^ (n:ℝ) := by
      rw [Real.rpow_natCast]
      have : q < 2 ^ n := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (Nat.sqrt_le_self n))
      exact_mod_cast this.le
    have hpos : (0:ℝ) < (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * (logN n) ^ 2) := by positivity
    calc (q : ℝ) * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * (logN n) ^ 2)
        ≤ (2:ℝ) ^ (n:ℝ) * (2 : ℝ) ^ (-2 * (n : ℝ) ^ 3 * (logN n) ^ 2) :=
          mul_le_mul_of_nonneg_right hq' hpos.le
      _ = (2:ℝ) ^ ((n:ℝ) + -2 * (n : ℝ) ^ 3 * (logN n) ^ 2) := by
          rw [Real.rpow_add (by norm_num)]
      _ ≤ (2:ℝ) ^ (-(n : ℝ) * logN n - 1) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          set L := logN n
          have hx : (n:ℝ) ≤ n * L := by nlinarith
          have hx2 : (2:ℝ) ≤ n * L := by nlinarith
          have hy : (4:ℝ) ≤ n ^ 2 * L := by nlinarith
          have hz : (n:ℝ) ^ 3 * L ^ 2 = (n * L) * (n ^ 2 * L) := by ring
          nlinarith
      _ = (2 : ℝ) ^ (-(n : ℝ) * logN n) / 2 := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  linarith
