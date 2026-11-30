-- Prove2me | solution 1 for GeneralAgentsPO.lemma1_incompatible_goals_add
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:16:28.560124+00:00
-- url     : https://prove2.me/submissions/fe1e0123-8f3d-4e61-b027-5cbf61879a03

import Mathlib
import Definitions.hex_d1.hex_8c.Def_GeneralAgentsPO_Basic

open GeneralAgentsWorldModels

namespace GeneralAgentsPO

theorem _root_.solution {S A : Type*} [Fintype S] [Fintype A]
    (M : CMP S A) (φ₁ φ₂ : CompGoal S A) (h : IsIncompatible φ₁ φ₂) :
    (∀ (π : StochPolicy S A) (s : S),
      goalProb M π (φ₁ ++ φ₂) s = goalProb M π φ₁ s + goalProb M π φ₂ s) ∧
    ∀ s : S, optValue M (φ₁ ++ φ₂) s ≤ optValue M φ₁ s + optValue M φ₂ s := by
  classical
  have hsat (τ : ℕ → S × A) :
      compSat (φ₁ ++ φ₂) τ ↔ compSat φ₁ τ ∨ compSat φ₂ τ := by
    simp only [compSat, List.mem_append]
    grind
  have extension {T : ℕ} (u : Fin T → S × A) (x : S × A) :
      ∃ τ : ℕ → S × A, ∀ i (hi : i < (List.ofFn u).length), τ i = (List.ofFn u)[i] := by
    refine ⟨fun i => if hi : i < T then u ⟨i, hi⟩ else x, ?_⟩
    intro i hi
    have hiT : i < T := by simpa using hi
    simp [hiT]
  have disjoint {T : ℕ} (u : Fin T → S × A) (x : S × A) :
      Decides φ₁ (List.ofFn u) → ¬ Decides φ₂ (List.ofFn u) := by
    obtain ⟨τ, hτ⟩ := extension u x
    exact fun h₁ h₂ => h τ (h₁ τ hτ) (h₂ τ hτ)
  have witness (τ : ℕ → S × A) (q : SeqGoal S A) (t : ℕ)
      (ht : seqSat τ q t) : ∃ N : ℕ, ∀ σ : ℕ → S × A,
        (∀ i < N, σ i = τ i) → seqSat σ q t := by
    induction q generalizing t with
    | nil => exact ⟨0, fun _ _ => trivial⟩
    | cons g q ih =>
      simp only [seqSat] at ht ⊢
      split at ht
      next he =>
        obtain ⟨N, hN⟩ := ih t ht.2
        refine ⟨max N (t+1), fun σ hs => ?_⟩
        rw [if_pos he]
        exact ⟨(hs t (by omega)).symm ▸ ht.1, hN σ (fun i hi => hs i (by omega))⟩
      next he =>
        simp only [if_neg he]
        split at ht
        next hn =>
          obtain ⟨N, hN⟩ := ih (t+1) ht.2
          refine ⟨max N (t+2), fun σ hs => ?_⟩
          rw [if_pos hn]
          exact ⟨(hs (t+1) (by omega)).symm ▸ ht.1, hN σ (fun i hi => hs i (by omega))⟩
        next hn =>
          obtain ⟨u, htu, avoid, hit, tail⟩ := ht
          obtain ⟨N, hN⟩ := ih u tail
          refine ⟨max N (u+1), fun σ hs => ?_⟩
          rw [if_neg hn]
          refine ⟨u, htu, ?_, (hs u (by omega)).symm ▸ hit, hN σ (fun i hi => hs i (by omega))⟩
          intro v hv hvu
          rw [hs v (by omega)]
          exact avoid v hv hvu
  have uniform_refinement (x : ℕ → S × A) (T : ℕ)
      (hx : ∀ τ ∈ PiNat.cylinder x T, compSat (φ₁ ++ φ₂) τ) :
      ∃ N, ∀ τ ∈ PiNat.cylinder x T,
        (∀ σ ∈ PiNat.cylinder τ N, compSat φ₁ σ) ∨
        (∀ σ ∈ PiNat.cylinder τ N, compSat φ₂ σ) := by
    letI : TopologicalSpace (S × A) := ⊥
    letI : DiscreteTopology (S × A) := discreteTopology_bot _
    let K := PiNat.cylinder x T
    have compact : IsCompact K := by
      apply IsClosed.isCompact
      change IsClosed (PiNat.cylinder x T)
      rw [PiNat.cylinder_eq_pi]
      exact isClosed_set_pi (fun _ _ => isClosed_singleton)
    have branch (ψ : CompGoal S A) (τ : ℕ → S × A) (hτ : compSat ψ τ) :
        ∃ N, ∀ σ ∈ PiNat.cylinder τ N, compSat ψ σ := by
      obtain ⟨q,hq,ht⟩ := hτ
      obtain ⟨N,hN⟩ := witness τ q 0 ht
      exact ⟨N, fun σ hσ => ⟨q,hq,hN σ hσ⟩⟩
    have localN (y : K) : ∃ N,
        (∀ σ ∈ PiNat.cylinder y.val N, compSat φ₁ σ) ∨
        (∀ σ ∈ PiNat.cylinder y.val N, compSat φ₂ σ) := by
      rcases (hsat _).mp (hx _ y.prop) with h₁ | h₂
      · obtain ⟨N,hN⟩ := branch _ _ h₁
        exact ⟨N, Or.inl hN⟩
      · obtain ⟨N,hN⟩ := branch _ _ h₂
        exact ⟨N, Or.inr hN⟩
    choose radius side using localN
    let U (y : K) := PiNat.cylinder y.val (radius y)
    obtain ⟨F,hF⟩ := compact.elim_finite_subcover U
      (fun y => PiNat.isOpen_cylinder (fun _ => S × A) _ _)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩, PiNat.self_mem_cylinder _ _⟩)
    refine ⟨F.sup radius, fun τ hτ => ?_⟩
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hF hτ)
    obtain ⟨hyF,hyτ⟩ := Set.mem_iUnion.mp hy
    have inclusion : PiNat.cylinder τ (F.sup radius) ⊆ U y := by
      intro σ hσ i hi
      exact (hσ i (hi.trans_le (Finset.le_sup hyF))).trans (hyτ i hi)
    exact (side y).imp (fun h σ hσ => h σ (inclusion hσ)) (fun h σ hσ => h σ (inclusion hσ))
  by_cases he : Nonempty A
  · haveI := he
    have lower (π : StochPolicy S A) (s : S) (T : ℕ) :
        probUpTo M π φ₁ s T + probUpTo M π φ₂ s T ≤ probUpTo M π (φ₁ ++ φ₂) s T := by
      unfold probUpTo
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro u _
      have hn : 0 ≤ prefixProb M π s u := by
        unfold prefixProb
        apply mul_nonneg
        · split <;> norm_num
        · apply Finset.prod_nonneg
          intro i _
          apply mul_nonneg (π.nonneg ..)
          split
          · apply M.nonneg
          · norm_num
      have hd := disjoint u (s, Classical.choice he)
      have hu : Decides φ₁ (List.ofFn u) ∨ Decides φ₂ (List.ofFn u) →
          Decides (φ₁ ++ φ₂) (List.ofFn u) := by
        intro hg τ ht
        exact (hsat τ).2 (hg.imp (fun h => h τ ht) (fun h => h τ ht))
      by_cases h₁ : Decides φ₁ (List.ofFn u)
      · simp only [if_pos h₁, if_neg (hd h₁), if_pos (hu (Or.inl h₁)), add_zero, le_refl]
      · by_cases h₂ : Decides φ₂ (List.ofFn u)
        · simp only [if_neg h₁, if_pos h₂, if_pos (hu (Or.inr h₂)), zero_add, le_refl]
        · simp only [if_neg h₁, if_neg h₂, add_zero]
          split <;> first | exact hn | exact le_rfl
    let cut {n m : ℕ} (hm : n ≤ m) (v : Fin m → S × A) (i : Fin n) := v (Fin.castLE hm i)
    have step (π : StochPolicy S A) (s : S) (n : ℕ) (v : Fin (n+1) → S × A) :
        prefixProb M π s v = prefixProb M π s (cut n.le_succ v) *
          ((if hn : 0 < n then M.P (v ⟨n-1,by omega⟩).1 (v ⟨n-1,by omega⟩).2
              (v (Fin.last n)).1 else if (v (Fin.last n)).1 = s then 1 else 0) *
            π.act (List.ofFn (cut n.le_succ v)) (v (Fin.last n)).1 (v (Fin.last n)).2) := by
      cases n with
      | zero =>
        simp [prefixProb, histBefore, Fin.last_zero, cut, Fin.prod_univ_one, mul_comm]
      | succ k =>
        let w := cut (Nat.le_succ (k+1)) v
        have transEq :
            (∏ i : Fin (k+1), M.P (v i.castSucc).1 (v i.castSucc).2 (v ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩).1) =
            (∏ i : Fin (k+1), if hi : i.val+1 < k+1 then
              M.P (w i).1 (w i).2 (w ⟨i.val+1,hi⟩).1 else 1) *
              M.P (v ⟨k,by omega⟩).1 (v ⟨k,by omega⟩).2 (v (Fin.last (k+1))).1 := by
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i : Fin (k+1) =>
            if hi : i.val+1 < k+1 then M.P (w i).1 (w i).2 (w ⟨i.val+1,hi⟩).1 else 1)]
          simp only [Fin.val_last, lt_irrefl, dite_false, mul_one]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          rw [dif_pos (show i.castSucc.val+1 < k+1 by have := i.isLt; exact Nat.succ_lt_succ this)]
          rfl
        unfold prefixProb
        simp only [Finset.prod_mul_distrib]
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i : Fin (k+1+1) =>
          if hi : i.val+1 < k+1+1 then M.P (v i).1 (v i).2 (v ⟨i.val+1, hi⟩).1 else 1)]
        simp only [Fin.val_last, lt_irrefl, dite_false, mul_one, Fin.val_castSucc,
          Nat.succ_lt_succ_iff, Fin.is_lt, dite_true, Nat.zero_lt_succ, Nat.add_one_sub_one]
        simp only [Nat.succ_lt_succ_iff] at transEq
        rw [transEq]
        simp only [cut, w, histBefore, Fin.castLE, Fin.castSucc, Fin.cast]
        ac_rfl
    have mass (π : StochPolicy S A) (s : S) {n : ℕ} (u : Fin n → S × A) :
        (∑ x : S × A, prefixProb M π s (Fin.snoc u x)) = prefixProb M π s u := by
      have rest (x : S × A) : cut n.le_succ (Fin.snoc u x) = u := by
        funext i
        exact Fin.snoc_castSucc ..
      simp_rw [step π s n, rest, Fin.snoc_last]
      rw [← Finset.mul_sum]
      suffices hs : (∑ x : S × A, (if hn : 0 < n then M.P (((Fin.snoc u x : Fin (n+1) → S × A)) ⟨n-1,by omega⟩).1
          (((Fin.snoc u x : Fin (n+1) → S × A)) ⟨n-1,by omega⟩).2 x.1 else if x.1 = s then 1 else 0) *
          π.act (List.ofFn u) x.1 x.2) = 1 by rw [hs, mul_one]
      rw [Fintype.sum_prod_type]
      by_cases hn : 0 < n
      · have prv (x : S × A) : (Fin.snoc u x : Fin (n+1) → S × A) ⟨n-1,by omega⟩ = u ⟨n-1,by omega⟩ :=
          Fin.snoc_castSucc (α := fun _ : Fin (n+1) => S × A) x u ⟨n-1,by omega⟩
        simp_rw [dif_pos hn, prv, ← Finset.mul_sum, π.sum_one, mul_one]
        exact M.sum_one ..
      · simp [hn, ← Finset.mul_sum, π.sum_one]
    have pos (π : StochPolicy S A) (s : S) {n : ℕ} (v : Fin n → S × A) :
        0 ≤ prefixProb M π s v := by
      unfold prefixProb
      apply mul_nonneg
      · split <;> norm_num
      · apply Finset.prod_nonneg
        intro i _
        apply mul_nonneg (π.nonneg ..)
        split
        · apply M.nonneg
        · norm_num
    let E (π : StochPolicy S A) (s : S) {n : ℕ} (f : (Fin n → S × A) → ℝ) :=
      ∑ u, f u * prefixProb M π s u
    have liftE (π : StochPolicy S A) (s : S) {n m : ℕ} (hm : n ≤ m)
        (f : (Fin n → S × A) → ℝ) :
        E π s (fun v => f (cut hm v)) = E π s f := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        unfold E at ih ⊢
        rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => S × A)).sum_comp, Fintype.sum_prod_type,
          Finset.sum_comm]
        have eq (u : Fin m → S × A) (x : S × A) :
            cut (Nat.le_succ_of_le hm) (Fin.snoc u x) = cut hm u := by
          funext i
          exact Fin.snoc_castSucc (α := fun _ : Fin (m+1) => S × A) x u (Fin.castLE hm i)
        change (∑ u : Fin m → S × A, ∑ x : S × A,
          f (cut _ (Fin.snoc u x)) * prefixProb M π s (Fin.snoc u x)) = _
        simp_rw [eq, ← Finset.mul_sum, mass]
        exact ih
    let I (ψ : CompGoal S A) {n : ℕ} (v : Fin n → S × A) : ℝ :=
      if Decides ψ (List.ofFn v) then 1 else 0
    have asE (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) (n : ℕ) :
        probUpTo M π ψ s n = E π s (@I ψ n) := by
      simp [E, I, probUpTo, ite_mul]
    have compareE (π : StochPolicy S A) (s : S) {n m : ℕ} (hm : n ≤ m)
        (f : (Fin n → S × A) → ℝ) (g : (Fin m → S × A) → ℝ)
        (hle : ∀ v, f (cut hm v) ≤ g v) : E π s f ≤ E π s g := by
      rw [← liftE π s hm f]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hle v) (pos π s v)
    have bound (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) (n : ℕ) :
        probUpTo M π ψ s n ≤ 1 := by
      have heq := liftE π s (Nat.zero_le n) (fun _ => (1 : ℝ))
      rw [asE]
      calc
        _ ≤ E π s (fun _ : Fin n → S × A => (1 : ℝ)) := by
          apply compareE π s (le_refl n)
          intro v
          unfold I
          split <;> norm_num
        _ = _ := heq.trans (by simp [E, prefixProb])
    have dec (ψ : CompGoal S A) {n : ℕ} (v : Fin n → S × A) :
        Decides ψ (List.ofFn v) ↔ ∀ τ, (∀ i : Fin n, τ i = v i) → compSat ψ τ := by
      unfold Decides
      constructor
      · intro h τ ht
        apply h τ
        intro i hi
        simpa using ht ⟨i,by simpa using hi⟩
      · intro h τ ht
        apply h τ
        intro i
        simpa using ht i (by simpa using i.isLt)
    have mono (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) :
        Monotone (probUpTo M π ψ s) := by
      intro n m hm
      rw [asE, asE]
      apply compareE π s hm
      intro v
      have hd : Decides ψ (List.ofFn (cut hm v)) → Decides ψ (List.ofFn v) := by
        rw [dec, dec]
        exact fun h τ ht => h τ (fun i => ht (Fin.castLE hm i))
      by_cases hh : Decides ψ (List.ofFn (cut hm v))
      · simp [I, hh, hd hh]
      · simp only [I, if_neg hh]
        split <;> norm_num
    have below (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) (n : ℕ) :
        probUpTo M π ψ s n ≤ goalProb M π ψ s :=
      le_ciSup (show BddAbove _ from ⟨1, Set.forall_mem_range.mpr (bound π s ψ)⟩) n
    have add (π : StochPolicy S A) (s : S) :
        goalProb M π (φ₁ ++ φ₂) s = goalProb M π φ₁ s + goalProb M π φ₂ s := by
      apply le_antisymm
      · apply ciSup_le
        intro n
        let rep (u : Fin n → S × A) (i : ℕ) :=
          if hi : i < n then u ⟨i,hi⟩ else (s,Classical.choice he)
        have localBound (u : Fin n → S × A) : ∃ N, Decides (φ₁ ++ φ₂) (List.ofFn u) →
            ∀ τ ∈ PiNat.cylinder (rep u) n,
              (∀ σ ∈ PiNat.cylinder τ N, compSat φ₁ σ) ∨
              (∀ σ ∈ PiNat.cylinder τ N, compSat φ₂ σ) := by
          by_cases hd : Decides (φ₁ ++ φ₂) (List.ofFn u)
          · obtain ⟨N,hN⟩ := uniform_refinement (rep u) n (by
              intro τ ht
              apply (dec _ _).mp hd τ
              intro i
              simpa [rep, i.isLt] using ht i i.isLt)
            exact ⟨N,fun _ => hN⟩
          · exact ⟨0,fun hh => (hd hh).elim⟩
        choose N hN using localBound
        let m := max n (Finset.univ.sup N)
        have hm : n ≤ m := le_max_left ..
        have side (v : Fin m → S × A) (hd : Decides (φ₁ ++ φ₂) (List.ofFn (cut hm v))) :
            Decides φ₁ (List.ofFn v) ∨ Decides φ₂ (List.ofFn v) := by
          let τ (i : ℕ) := if hi : i < m then v ⟨i,hi⟩ else (s,Classical.choice he)
          let u := cut hm v
          have ht : τ ∈ PiNat.cylinder (rep u) n := by
            intro i hi
            simp [τ,rep,hi,hi.trans_le hm,u,cut]
          have hNm : N u ≤ m := (Finset.le_sup (f := N) (Finset.mem_univ u)).trans (le_max_right ..)
          have toD (ψ : CompGoal S A) (hh : ∀ σ ∈ PiNat.cylinder τ (N u), compSat ψ σ) :
              Decides ψ (List.ofFn v) := by
            apply (dec _ _).mpr
            intro σ hσ
            apply hh
            intro i hi
            simpa [τ, hi.trans_le hNm] using hσ ⟨i,hi.trans_le hNm⟩
          exact (hN u hd τ ht).imp (toD _) (toD _)
        calc
          _ ≤ E π s (fun v : Fin m → S × A => I φ₁ v + I φ₂ v) := by
            rw [asE]
            apply compareE π s hm
            intro v
            have := side v
            unfold I
            split_ifs <;> norm_num <;> tauto
          _ = probUpTo M π φ₁ s m + probUpTo M π φ₂ s m := by
            simp only [asE, E, add_mul, Finset.sum_add_distrib]
          _ ≤ _ := add_le_add (below π s φ₁ m) (below π s φ₂ m)
      · apply le_of_sub_nonneg
        suffices h₁ : goalProb M π φ₁ s ≤ goalProb M π (φ₁ ++ φ₂) s - goalProb M π φ₂ s by linarith
        apply ciSup_le
        intro n
        suffices h₂ : goalProb M π φ₂ s ≤ goalProb M π (φ₁ ++ φ₂) s - probUpTo M π φ₁ s n by linarith
        apply ciSup_le
        intro m
        have hnm := add_le_add (mono π s φ₁ (le_max_left n m)) (mono π s φ₂ (le_max_right n m))
        linarith [lower π s (max n m), below π s (φ₁ ++ φ₂) (max n m)]
    refine ⟨add, fun s => ?_⟩
    letI : Nonempty (StochPolicy S A) := ⟨{
      act := fun _ _ a => if a = Classical.choice he then 1 else 0
      nonneg := by intros; split <;> norm_num
      sum_one := by intros; simp }⟩
    apply ciSup_le
    intro π
    rw [add]
    have leOpt (ψ : CompGoal S A) : goalProb M π ψ s ≤ optValue M ψ s :=
      le_ciSup (show BddAbove _ from ⟨1,Set.forall_mem_range.mpr (fun μ => ciSup_le (bound μ s ψ))⟩) π
    exact add_le_add (leOpt _) (leOpt _)
  · constructor
    · intro π s
      haveI : IsEmpty A := not_nonempty_iff.mp he
      simpa using π.sum_one [] s
    · intro s
      haveI : IsEmpty A := not_nonempty_iff.mp he
      haveI : IsEmpty (StochPolicy S A) := ⟨fun π => by simpa using π.sum_one [] s⟩
      simp [optValue, iSup_of_empty', Real.sSup_empty]

end GeneralAgentsPO
