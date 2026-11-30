-- Prove2me | solution 1 for ArcKayles192.PSPACE.QBFH.run_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:28:04.859468+00:00
-- url     : https://prove2.me/submissions/2d262ad4-2d39-46c3-b1db-d72f0e95693a

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem ucode_count (B j : ℕ) (hj : j ≤ B) : (ucode B j).count true = j := by
  simp [ucode, List.count_replicate, Nat.min_eq_left hj]

theorem ucode_inj {B j j' : ℕ} (hj : j ≤ B) (hj' : j' ≤ B) (h : ucode B j = ucode B j') :
    j = j' := by
  rw [← ucode_count B j hj, ← ucode_count B j' hj', h]

theorem flatMap_inj_of_length {α β : Type*} (f g : α → List β) (c : ℕ)
    (hf : ∀ a, (f a).length = c) (hg : ∀ a, (g a).length = c) :
    ∀ (l : List α), l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro h a ha
    simp only [List.flatMap_cons] at h
    have h2 := List.append_inj h (by rw [hf, hg])
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h2.1
    · exact ih h2.2 a ha

theorem symCard_le_width (M : FinTM2) (k : M.K) : symCard M k ≤ width M := by
  have : symCard M k ≤ ∑ k, symCard M k :=
    Finset.single_le_sum (f := fun k => symCard M k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  unfold width; omega

theorem labIdx_le (M : FinTM2) (l : Option M.Λ) : labIdx M l ≤ width M := by
  cases l with
  | none => simp [labIdx]
  | some l =>
    simp only [labIdx]
    have := (Fintype.equivFin M.Λ l).isLt
    unfold width; omega

theorem labIdx_inj (M : FinTM2) {l l' : Option M.Λ} (h : labIdx M l = labIdx M l') : l = l' := by
  cases l <;> cases l' <;> simp_all [labIdx]
  exact (Fintype.equivFin M.Λ).injective (Fin.ext h)

theorem stIdx_le (M : FinTM2) (v : M.σ) : stIdx M v ≤ width M := by
  simp only [stIdx]
  have := (Fintype.equivFin M.σ v).isLt
  unfold width; omega

theorem stIdx_inj (M : FinTM2) {v v' : M.σ} (h : stIdx M v = stIdx M v') : v = v' := by
  simp only [stIdx] at h
  exact (Fintype.equivFin M.σ).injective (Fin.ext h)

theorem symIdx_spec (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) (γ : M.Γ k)
    (hγ : γ ∈ Sym M k) : 1 ≤ symIdx M k γ ∧ symIdx M k γ ≤ symCard M k := by
  classical
  unfold symIdx symCard
  rw [dif_pos ⟨hfin, hγ⟩, dif_pos hfin]
  have := ((@Fintype.equivFin _ hfin.fintype) ⟨γ, hγ⟩).isLt
  constructor <;> omega

theorem symIdx_inj (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) {γ γ' : M.Γ k}
    (hγ : γ ∈ Sym M k) (hγ' : γ' ∈ Sym M k) (h : symIdx M k γ = symIdx M k γ') : γ = γ' := by
  classical
  unfold symIdx at h
  rw [dif_pos ⟨hfin, hγ⟩, dif_pos ⟨hfin, hγ'⟩] at h
  have h2 := (@Fintype.equivFin _ hfin.fintype).injective
    (a₁ := ⟨γ, hγ⟩) (a₂ := ⟨γ', hγ'⟩) (Fin.ext (by omega))
  exact congrArg Subtype.val h2

theorem cellIdx_le (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) (o : Option (M.Γ k))
    (ho : ∀ γ ∈ o, γ ∈ Sym M k) : cellIdx M k o ≤ width M := by
  cases o with
  | none => simp [cellIdx]
  | some γ =>
    simp only [cellIdx]
    exact (symIdx_spec M k hfin γ (ho γ rfl)).2.trans (symCard_le_width M k)

theorem cellIdx_inj (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) {o o' : Option (M.Γ k)}
    (ho : ∀ γ ∈ o, γ ∈ Sym M k) (ho' : ∀ γ ∈ o', γ ∈ Sym M k)
    (h : cellIdx M k o = cellIdx M k o') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some γ' =>
      simp only [cellIdx] at h
      have := (symIdx_spec M k hfin γ' (ho' γ' rfl)).1; omega
  | some γ =>
    cases o' with
    | none =>
      simp only [cellIdx] at h
      have := (symIdx_spec M k hfin γ (ho γ rfl)).1; omega
    | some γ' =>
      simp only [cellIdx] at h
      rw [symIdx_inj M k hfin (ho γ rfl) (ho' γ' rfl) h]

end ArcKayles192.PSPACE.QBFH
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem ucode_length (B j : ℕ) : (ucode B j).length = B := by
  simp only [ucode, List.length_append, List.length_replicate]; omega

theorem flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, h, ih]; ring

theorem encCfg_length (M : FinTM2) (P : ℕ) (c : CfgT M) :
    (encCfg M P c).length = encLen M P := by
  unfold encCfg encLen
  rw [List.length_append, List.length_append, ucode_length, ucode_length,
    flatMap_const_length _ _ (P * width M)]
  · have : (kList M).length = Fintype.card M.K := by simp [kList]
    rw [this]; ring
  · intro k
    rw [flatMap_const_length _ _ (width M)]
    · simp
    · intro i; exact ucode_length _ _

theorem pushed_finite (M : FinTM2) : ∀ q : Turing.TM2.Stmt M.Γ M.Λ M.σ, (pushed M q).Finite := by
  intro q
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

theorem sym_finite (M : FinTM2) [Finite (M.Γ M.k₁)] (k : M.K) : (Sym M k).Finite := by
  apply Set.Finite.union
  · have hU : (⋃ l, pushed M (M.m l)).Finite := Set.finite_iUnion (fun l => pushed_finite M _)
    exact hU.preimage (fun _ _ _ _ h => by simpa using h)
  · by_cases h0 : k = M.k₀
    · subst h0; exact Set.toFinite _
    · by_cases h1 : k = M.k₁
      · subst h1; exact Set.toFinite _
      · convert Set.finite_empty
        ext γ; simp [h0, h1]

theorem encCfg_inj (M : FinTM2) [Finite (M.Γ M.k₁)] (P : ℕ) (c c' : CfgT M)
    (hc : Good M P c) (hc' : Good M P c') (h : encCfg M P c = encCfg M P c') : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  have hfin := sym_finite M
  unfold encCfg at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [ucode_length, ucode_length])
  obtain ⟨h2, h3⟩ := List.append_inj h2 (by rw [ucode_length, ucode_length])
  have hl := labIdx_inj M (ucode_inj (labIdx_le M _) (labIdx_le M _) h1)
  have hv := stIdx_inj M (ucode_inj (stIdx_le M _) (stIdx_le M _) h2)
  have hlen : ∀ (T : ∀ k, List (M.Γ k)) (k : M.K),
      ((List.range P).flatMap (fun i => ucode (width M) (cellIdx M k (T k)[i]?))).length =
        P * width M := by
    intro T k
    rw [flatMap_const_length _ _ (width M)]
    · simp
    · intro i; exact ucode_length _ _
  have hS : S = S' := by
    funext k
    have hk := flatMap_inj_of_length _ _ (P * width M) (hlen S) (hlen S') (kList M) h3 k
      (by simp [kList])
    have hi := flatMap_inj_of_length _ _ (width M) (fun _ => ucode_length _ _)
      (fun _ => ucode_length _ _) _ hk
    have hsz : ∀ (T : ∀ k, List (M.Γ k)), stackSize M ⟨l, v, T⟩ ≤ P → (T k).length ≤ P := by
      intro T hT
      have : (T k).length ≤ ∑ k, (T k).length :=
        Finset.single_le_sum (f := fun k => (T k).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      exact this.trans hT
    have hsz' : ∀ (T : ∀ k, List (M.Γ k)), stackSize M ⟨l', v', T⟩ ≤ P → (T k).length ≤ P := by
      intro T hT
      have : (T k).length ≤ ∑ k, (T k).length :=
        Finset.single_le_sum (f := fun k => (T k).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      exact this.trans hT
    have hL := hsz S hc.2
    have hL' := hsz' S' hc'.2
    apply List.ext_getElem?
    intro i
    by_cases hiP : i < P
    · have := hi i (List.mem_range.mpr hiP)
      have ho : ∀ γ ∈ (S k)[i]?, γ ∈ Sym M k := fun γ hγ =>
        hc.1 k γ (List.mem_of_getElem? hγ)
      have ho' : ∀ γ ∈ (S' k)[i]?, γ ∈ Sym M k := fun γ hγ =>
        hc'.1 k γ (List.mem_of_getElem? hγ)
      exact cellIdx_inj M k (hfin k) ho ho'
        (ucode_inj (cellIdx_le M k (hfin k) _ ho) (cellIdx_le M k (hfin k) _ ho') this)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst hl hv hS
  rfl

end ArcKayles192.PSPACE.QBFH
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem run_some (M : FinTM2) (c0 cf : CfgT M) (s : ℕ)
    (hs : (flip bind M.step)^[s] (some c0) = some cf) :
    ∀ t ≤ s, (flip bind M.step)^[t] (some c0) = some ((stepTotal M)^[t] c0) ∧
      StateTransition.Reaches M.step c0 ((stepTotal M)^[t] c0) ∧
      (t < s → M.step ((stepTotal M)^[t] c0) = some ((stepTotal M)^[t + 1] c0)) := by
  have hnone : ∀ t, (flip bind M.step)^[t] (some c0) = none →
      ∀ r, (flip bind M.step)^[t + r] (some c0) = none := by
    intro t ht r
    induction r with
    | zero => simpa using ht
    | succ r ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]; rfl
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, Relation.ReflTransGen.refl, fun h0 => ?_⟩

    by_cases hst : M.step c0 = none
    · exfalso
      have h1 : (flip bind M.step)^[1] (some c0) = none := by
        simp only [Function.iterate_one, flip]; exact hst
      have := hnone 1 h1 (s - 1)
      rw [show 1 + (s - 1) = s by omega, hs] at this
      exact Option.some_ne_none _ this
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hst
      show M.step c0 = some ((M.step c0).getD c0)
      rw [hy]; rfl
  | succ t ih =>
    intro hts
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hstep := h3 (by omega)
    have e1 : (flip bind M.step)^[t + 1] (some c0) = some ((stepTotal M)^[t + 1] c0) := by
      rw [Function.iterate_succ_apply', h1]
      exact hstep
    refine ⟨e1, Relation.ReflTransGen.tail h2 (by rw [hstep]; rfl), fun hlt => ?_⟩
    by_cases hst : M.step ((stepTotal M)^[t + 1] c0) = none
    · exfalso
      have h1' : (flip bind M.step)^[t + 2] (some c0) = none := by
        rw [Function.iterate_succ_apply', e1]; exact hst
      have := hnone (t + 2) h1' (s - (t + 2))
      rw [show t + 2 + (s - (t + 2)) = s by omega, hs] at this
      exact Option.some_ne_none _ this
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hst
      rw [Function.iterate_succ_apply' (stepTotal M) (t + 1)]
      generalize (stepTotal M)^[t + 1] c0 = x at hy ⊢
      show M.step x = some ((M.step x).getD x)
      rw [hy]; rfl

theorem stepTotal_halted (M : FinTM2) (c : CfgT M) (hc : c.l = none) : stepTotal M c = c := by
  obtain ⟨l, v, S⟩ := c
  simp only at hc
  subst hc
  rfl

theorem iterate_fixed {α : Type*} (f : α → α) (a : α) (ha : f a = a) (n : ℕ) : f^[n] a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, ha]

end ArcKayles192.PSPACE.QBFH
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem run_bound (M : FinTM2) [Finite (M.Γ M.k₁)] (P : ℕ) (c0 cf : CfgT M)
    (hgood : ∀ c, StateTransition.Reaches M.step c0 c → Good M P c)
    (hev : StateTransition.EvalsTo M.step c0 (some cf)) (hcf : cf.l = none) :
    (stepTotal M)^[2 ^ encLen M P] c0 = cf := by
  obtain ⟨s, hs⟩ := hev
  have hrun := run_some M c0 cf s hs
  have hTs : (stepTotal M)^[s] c0 = cf := by
    have h := (hrun s le_rfl).1
    rw [hs] at h
    exact (Option.some_inj.mp h).symm
  have hcfix : stepTotal M cf = cf := stepTotal_halted M cf hcf
  have hnh : ∀ t < s, (stepTotal M)^[t] c0 ≠ cf := by
    intro t ht he
    have h := (hrun t ht.le).2.2 ht
    rw [he] at h
    obtain ⟨l, v, S⟩ := cf
    simp only at hcf
    subst hcf
    exact Option.some_ne_none _ h.symm
  have hdist : ∀ i j : ℕ, i < j → j ≤ s →
      (stepTotal M)^[i] c0 = (stepTotal M)^[j] c0 → False := by
    intro i j hij hjs he
    have h : (stepTotal M)^[(s - j) + i] c0 = (stepTotal M)^[s] c0 := by
      rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
        show s - j + j = s by omega]
    exact hnh _ (by omega) (h.trans hTs)
  let e : Fin (s + 1) → List.Vector Bool (encLen M P) := fun t =>
    ⟨encCfg M P ((stepTotal M)^[(t : ℕ)] c0), encCfg_length M P _⟩
  have he : Function.Injective e := by
    intro i j hij
    have h1 : encCfg M P ((stepTotal M)^[(i : ℕ)] c0) =
        encCfg M P ((stepTotal M)^[(j : ℕ)] c0) := congrArg Subtype.val hij
    have h2 := encCfg_inj M P _ _ (hgood _ (hrun i (by omega)).2.1)
      (hgood _ (hrun j (by omega)).2.1) h1
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact (hdist _ _ h (by omega) h2).elim
    · exact Fin.ext h
    · exact (hdist _ _ h (by omega) h2.symm).elim
  have hcard := Fintype.card_le_of_injective e he
  rw [Fintype.card_fin, card_vector, Fintype.card_bool] at hcard
  rw [show 2 ^ encLen M P = (2 ^ encLen M P - s) + s by omega, Function.iterate_add_apply, hTs]
  exact iterate_fixed _ _ hcfix _

end ArcKayles192.PSPACE.QBFH
end


open ArcKayles192.PSPACE.QBFH Turing

theorem solution (M : FinTM2) [Finite (M.Γ M.k₁)] (P : ℕ) (c0 cf : CfgT M)
    (hgood : ∀ c, StateTransition.Reaches M.step c0 c → Good M P c)
    (hev : StateTransition.EvalsTo M.step c0 (some cf)) (hcf : cf.l = none) :
    (stepTotal M)^[2 ^ encLen M P] c0 = cf :=
  ArcKayles192.PSPACE.QBFH.run_bound M P c0 cf hgood hev hcf
