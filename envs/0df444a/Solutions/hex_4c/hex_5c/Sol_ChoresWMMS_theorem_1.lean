-- Prove2me | solution 1 for ChoresWMMS.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:49:34.603641+00:00
-- url     : https://prove2.me/submissions/a870aaa6-a1e4-41a7-b120-2dd53fd5691f

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical
import Theorems.hex_9d.hex_c9.Thm_SublinearChoresMMS_Disposal_lemma_2_2


set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS

open Finset

section Relabel

variable {N M N' M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
  [Fintype N'] [DecidableEq N'] [Nonempty N'] [Fintype M'] [DecidableEq M']

/-- Relabel agents by `σ`, items by `τ`, and scale all weights by `c`. -/
def relabel (I : Instance N M) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ) : Instance N' M' :=
  ⟨fun a => c * I.w (σ a), fun a e => I.v (σ a) (τ e)⟩

/-- The allocation of `I` corresponding to an allocation of the relabelled instance. -/
def relAlloc (σ : N' ≃ N) (τ : M' ≃ M) (A' : M' → N') : M → N := fun e => σ (A' (τ.symm e))

theorem cost_relabel (I : Instance N M) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ) (A' : M' → N')
    (a j : N') :
    (relabel I σ τ c).cost a (bundle A' j) = I.cost (σ a) (bundle (relAlloc σ τ A') (σ j)) := by
  unfold Instance.cost bundle relabel relAlloc
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp τ]
  apply Finset.sum_congr rfl
  intro e _
  simp [σ.injective.eq_iff]

theorem unfairness_relabel (I : Instance N M) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ) (hc : 0 < c)
    (A' : M' → N') (a : N') :
    unfairness (relabel I σ τ c) a A' = unfairness I (σ a) (relAlloc σ τ A') / c := by
  unfold unfairness
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    rw [cost_relabel]
    show I.cost (σ a) (bundle (relAlloc σ τ A') (σ j)) / (c * I.w (σ j)) ≤ _
    rw [mul_comm c, ← div_div]
    apply div_le_div_of_nonneg_right _ hc.le
    exact Finset.le_sup' (fun j => I.cost (σ a) (bundle (relAlloc σ τ A') j) / I.w j)
      (Finset.mem_univ (σ j))
  · rw [div_le_iff₀ hc]
    apply Finset.sup'_le
    intro j _
    have h := Finset.le_sup' (fun j' => (relabel I σ τ c).cost a (bundle A' j') /
      (relabel I σ τ c).w j') (Finset.mem_univ (σ.symm j))
    beta_reduce at h
    rw [cost_relabel, Equiv.apply_symm_apply] at h
    show I.cost (σ a) (bundle (relAlloc σ τ A') j) / I.w j ≤ _ * c
    have hw : (relabel I σ τ c).w (σ.symm j) = c * I.w j := by
      show c * I.w (σ (σ.symm j)) = _; rw [Equiv.apply_symm_apply]
    rw [hw, mul_comm c, ← div_div, div_le_iff₀ hc] at h
    exact h

theorem relAlloc_surj (σ : N' ≃ N) (τ : M' ≃ M) (A : M → N) :
    relAlloc σ τ (fun e' => σ.symm (A (τ e'))) = A := by
  funext e; simp [relAlloc]

theorem wmms_relabel (I : Instance N M) (hI : I.Valid) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ)
    (hc : 0 < c) (a : N') : WMMS (relabel I σ τ c) a = WMMS I (σ a) := by
  unfold WMMS
  show c * I.w (σ a) * _ = _
  have hinf : (univ : Finset (M' → N')).inf' univ_nonempty (fun A' => unfairness (relabel I σ τ c) a A')
      = (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I (σ a) A) / c := by
    apply le_antisymm
    · obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
        (fun A => unfairness I (σ a) A)
      rw [hA]
      have := Finset.inf'_le (fun A' => unfairness (relabel I σ τ c) a A')
        (Finset.mem_univ (fun e' => σ.symm (A (τ e'))))
      beta_reduce at this
      rw [unfairness_relabel I σ τ c hc, relAlloc_surj] at this
      exact this
    · apply Finset.le_inf'
      intro A' _
      rw [unfairness_relabel I σ τ c hc]
      apply div_le_div_of_nonneg_right _ hc.le
      exact Finset.inf'_le _ (Finset.mem_univ _)
  rw [hinf]
  field_simp

theorem noBetter_relabel (I : Instance N M) (hI : I.Valid) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ)
    (hc : 0 < c) (ρ : ℝ) (h : NoAllocationBetterThan I ρ) :
    NoAllocationBetterThan (relabel I σ τ c) ρ := by
  intro A' β hβ hA'
  apply h (relAlloc σ τ A') β hβ
  intro b
  have := hA' (σ.symm b)
  rw [cost_relabel, wmms_relabel I hI σ τ c hc, Equiv.apply_symm_apply] at this
  exact this

theorem relabel_valid (I : Instance N M) (hI : I.Valid) (σ : N' ≃ N) (τ : M' ≃ M) (c : ℝ)
    (hc : 0 < c) : (relabel I σ τ c).Valid :=
  ⟨fun a => mul_pos hc (hI.1 _), fun a e => hI.2 _ _⟩

end Relabel

/-- Any instance can be relabelled onto `Fin n`, `Fin m` with weights normalized to sum `1`
and sorted decreasingly, preserving "no allocation better than `ρ`". -/
theorem exists_sorted_normalized {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    [Fintype M] [DecidableEq M] (I : Instance N M) (hI : I.Valid) (ρ : ℝ)
    (h : NoAllocationBetterThan I ρ) :
    ∃ (n m : ℕ) (_ : NeZero n) (J : Instance (Fin n) (Fin m)),
      J.Valid ∧ J.Normalized ∧ Antitone J.w ∧ NoAllocationBetterThan J ρ := by
  set n := Fintype.card N
  set m := Fintype.card M
  have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : Fin n ≃ N := (Fintype.equivFin N).symm
  let τ : Fin m ≃ M := (Fintype.equivFin M).symm
  let g : Fin n → ℝ := fun i => - I.w (e i)
  let σ : Fin n ≃ N := (Tuple.sort g).trans e
  have hS : 0 < ∑ b, I.w b := Finset.sum_pos (fun b _ => hI.1 b) univ_nonempty
  set c := 1 / ∑ b, I.w b with hc_def
  have hc : 0 < c := by positivity
  refine ⟨n, m, hn, relabel I σ τ c, relabel_valid I hI σ τ c hc, ?_, ?_,
    noBetter_relabel I hI σ τ c hc ρ h⟩
  · show ∑ a, c * I.w (σ a) = 1
    rw [← Finset.mul_sum, Equiv.sum_comp σ (fun b => I.w b), hc_def]
    field_simp
  · intro i j hij
    have hm := Tuple.monotone_sort g hij
    show c * I.w (σ j) ≤ c * I.w (σ i)
    apply mul_le_mul_of_nonneg_left _ hc.le
    simp only [Function.comp, g] at hm
    show I.w (e (Tuple.sort g j)) ≤ I.w (e (Tuple.sort g i))
    linarith

end ChoresWMMS


set_option linter.unusedSectionVars false

namespace ChoresWMMS.T1

open Finset

/-- Binary expansion: a number below `2^Q` is a sum of at most `Q` powers of two. -/
theorem binary_pieces : ∀ Q G : ℕ, G < 2 ^ Q → ∃ k ≤ Q, ∃ a : Fin k → ℕ, ∑ l, 2 ^ a l = G := by
  intro Q
  induction Q with
  | zero =>
    intro G hG
    refine ⟨0, le_rfl, Fin.elim0, ?_⟩
    simp at hG; simp [hG]
  | succ Q ih =>
    intro G hG
    obtain ⟨k, hk, a, ha⟩ := ih (G / 2) (by rw [pow_succ] at hG; omega)
    rcases Nat.mod_two_eq_zero_or_one G with h | h
    · refine ⟨k, by omega, fun l => a l + 1, ?_⟩
      simp only [pow_succ, ← Finset.sum_mul, ha]
      omega
    · refine ⟨k + 1, by omega, Fin.snoc (fun l => a l + 1) 0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, pow_succ, ← Finset.sum_mul, ha, pow_zero]
      omega

/-- Splitting one piece `2^(a+1)` into two pieces `2^a`. -/
theorem split_pieces (L G : ℕ) (a : Fin L → ℕ) (h : ∑ l, 2 ^ a l = G) (hL : L < G) :
    ∃ a' : Fin (L + 1) → ℕ, ∑ l, 2 ^ a' l = G := by
  have hex : ∃ l0, 1 ≤ a l0 := by
    by_contra hne
    push Not at hne
    have : ∑ l, 2 ^ a l = L := by
      rw [Finset.sum_congr rfl (fun l _ => by rw [show a l = 0 by have := hne l; omega])]
      simp
    omega
  obtain ⟨l0, hl0⟩ := hex
  refine ⟨Fin.snoc (Function.update a l0 (a l0 - 1)) (a l0 - 1), ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hupd : ∑ l, 2 ^ Function.update a l0 (a l0 - 1) l =
      ∑ l, 2 ^ a l - 2 ^ a l0 + 2 ^ (a l0 - 1) := by
    have h1 := Finset.sum_update_of_mem (Finset.mem_univ l0) (fun l => 2 ^ a l) (2 ^ (a l0 - 1))
    have h2 : ∑ l, 2 ^ Function.update a l0 (a l0 - 1) l =
        ∑ l, Function.update (fun l => 2 ^ a l) l0 (2 ^ (a l0 - 1)) l := by
      apply Finset.sum_congr rfl; intro l _
      by_cases hl : l = l0
      · subst hl; simp
      · simp [Function.update_of_ne hl]
    rw [h2, h1]
    have h3 := Finset.add_sum_erase univ (fun l => 2 ^ a l) (Finset.mem_univ l0)
    rw [Finset.sdiff_singleton_eq_erase]
    omega
  rw [hupd]
  have hle : 2 ^ a l0 ≤ ∑ l, 2 ^ a l :=
    Finset.single_le_sum (f := fun l => 2 ^ a l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l0)
  have hp : 2 ^ a l0 = 2 * 2 ^ (a l0 - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

/-- A number `G` with `G < 2^Q` is a sum of exactly `L` powers of two for every `Q ≤ L ≤ G`. -/
theorem exact_pieces (Q G L : ℕ) (hG : G < 2 ^ Q) (hQL : Q ≤ L) (hLG : L ≤ G) :
    ∃ a : Fin L → ℕ, ∑ l, 2 ^ a l = G := by
  obtain ⟨k, hk, a, ha⟩ := binary_pieces Q G hG
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans hk hQL)
  clear hQL
  induction d with
  | zero => exact ⟨a, ha⟩
  | succ d ih =>
    obtain ⟨a', ha'⟩ := ih (by omega)
    exact split_pieces (k + d) G a' ha' (by omega)

end ChoresWMMS.T1


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.T1

open Finset

section Generic

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem cost_split (I : Instance N M) (i : N) (A : M → N) :
    I.cost i univ = ∑ j, I.cost i (bundle A j) := by
  unfold Instance.cost bundle
  rw [Finset.sum_fiberwise_of_maps_to (g := A) (fun _ _ => Finset.mem_univ _)]

/-- An exact packing of agent `k`'s costs into the weights pins `WMMS_k = w_k` (weights summing
to `1`). -/
theorem wmms_eq_of_exact (J : Instance N M) (hw : ∀ j, 0 < J.w j) (hnorm : J.Normalized) (k : N)
    (P : M → N) (hP : ∀ j, J.cost k (bundle P j) = J.w j) :
    WMMS J k = J.w k ∧ J.cost k univ = 1 := by
  have htot : J.cost k univ = 1 := by
    rw [cost_split J k P, Finset.sum_congr rfl (fun j _ => hP j)]; exact hnorm
  refine ⟨le_antisymm ?_ ?_, htot⟩
  · unfold WMMS
    calc J.w k * (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness J k A)
        ≤ J.w k * unfairness J k P :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ P)) (hw k).le
      _ ≤ J.w k * 1 := by
          apply mul_le_mul_of_nonneg_left _ (hw k).le
          apply Finset.sup'_le
          intro j _
          rw [hP j, div_self (hw j).ne']
      _ = J.w k := mul_one _
  · unfold WMMS
    have : 1 ≤ (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness J k A) := by
      apply Finset.le_inf'
      intro A _
      have hsplit := cost_split J k A
      have key : J.cost k univ ≤ unfairness J k A * ∑ j, J.w j := by
        rw [hsplit, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        have h := Finset.le_sup' (fun j => J.cost k (bundle A j) / J.w j) (Finset.mem_univ j)
        have : J.cost k (bundle A j) / J.w j ≤ unfairness J k A := h
        rwa [div_le_iff₀ (hw j)] at this
      rw [htot] at key
      unfold Instance.Normalized at hnorm
      rw [hnorm, mul_one] at key
      exact key
    calc J.w k = J.w k * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this (hw k).le

end Generic

/-- From an instance with dyadic weights and dyadic positive costs whose every agent can pack
her costs exactly into the weights, the hypothesis on canonical instances gives an allocation in
which every agent pays at most `α` times her weight. -/
theorem reduce_to_canonical {n : ℕ} [NeZero n] {X : Type} [Fintype X] [DecidableEq X]
    (J : Instance (Fin n) X) (α : ℝ)
    (hw : ∀ j, 0 < J.w j) (hanti : Antitone J.w) (hnorm : J.Normalized)
    (hwd : ∀ j, ∃ p : ℕ, J.w j = J.w 0 / 2 ^ p)
    (hvd : ∀ k x, ∃ p : ℕ, J.v k x = J.w 0 / 2 ^ p)
    (hpack : ∀ k, ∃ P : X → Fin n, ∀ j, J.cost k (bundle P j) = J.w j)
    (hcan : ∀ (n m : ℕ) [NeZero n] (J : Instance (Fin n) (Fin m)),
      IsCanonical J → ∃ A : Fin m → Fin n, IsApproxWMMS J α A) :
    ∃ A : X → Fin n, ∀ k, J.cost k (bundle A k) ≤ α * J.w k := by
  set m' := Fintype.card X
  let τ : Fin m' ≃ X := (Fintype.equivFin X).symm
  let c : SublinearChoresMMS.Disposal.Cost n m' := fun k r => J.v k (τ r)
  have hw0 : 0 < J.w 0 := hw 0
  have hvpos : ∀ k x, 0 < J.v k x := by
    intro k x; obtain ⟨p, hp⟩ := hvd k x; rw [hp]; positivity
  have hc : SublinearChoresMMS.Disposal.Nonnegative c := fun k r => (hvpos k (τ r)).le
  obtain ⟨d, ρ, hIDO, hd, -, htrans⟩ :=
    SublinearChoresMMS.Disposal.lemma_2_2 (Nat.pos_of_ne_zero (NeZero.ne n)) c hc
  let J5 : Instance (Fin n) (Fin m') := ⟨J.w, d⟩
  have hpack5 : ∀ k, ∃ P : Fin m' → Fin n, ∀ j, J5.cost k (bundle P j) = J5.w j := by
    intro k
    obtain ⟨P, hP⟩ := hpack k
    refine ⟨fun r => P (τ (ρ k r)), fun j => ?_⟩
    rw [← hP j]
    unfold Instance.cost bundle
    rw [Finset.sum_filter, Finset.sum_filter]
    show (∑ r, if P (τ (ρ k r)) = j then d k r else 0) = ∑ x, if P x = j then J.v k x else 0
    simp only [hd]
    rw [Equiv.sum_comp (ρ k) (fun r => if P (τ r) = j then c k r else 0)]
    exact Equiv.sum_comp τ (fun x => if P x = j then J.v k x else 0)
  have hcan5 : IsCanonical J5 := by
    refine ⟨⟨hw, fun k r => ?_⟩, hanti, hnorm, hwd, fun k => ?_, fun k r => ?_, hIDO, fun k => ?_⟩
    · show 0 ≤ d k r
      rw [hd]; exact hc _ _
    · obtain ⟨P, hP⟩ := hpack5 k
      exact (wmms_eq_of_exact J5 hw hnorm k P hP).2
    · show ∃ p : ℕ, d k r = J.w 0 / 2 ^ p
      rw [hd]; exact hvd k _
    · obtain ⟨P, hP⟩ := hpack5 k
      exact (wmms_eq_of_exact J5 hw hnorm k P hP).1
  obtain ⟨A5, hA5⟩ := hcan n m' J5 hcan5
  obtain ⟨σ, -, hσ⟩ := htrans A5
  refine ⟨fun x => A5 (σ.symm (τ.symm x)), fun k => ?_⟩
  have h1 := hσ k
  have h2 := hA5 k
  obtain ⟨P, hP⟩ := hpack5 k
  rw [(wmms_eq_of_exact J5 hw hnorm k P hP).1] at h2
  calc J.cost k (bundle (fun x => A5 (σ.symm (τ.symm x))) k)
      = SublinearChoresMMS.Disposal.cost c k
          (SublinearChoresMMS.Disposal.bundle (fun e => A5 (σ.symm e)) k) := by
        unfold Instance.cost bundle SublinearChoresMMS.Disposal.cost
          SublinearChoresMMS.Disposal.bundle ChoresEFX.cost ChoresEFX.bundle
        rw [Finset.sum_filter, Finset.sum_filter]
        exact (Equiv.sum_comp τ (fun x => if A5 (σ.symm (τ.symm x)) = k then J.v k x else 0)).symm.trans
          (by simp [c])
    _ ≤ SublinearChoresMMS.Disposal.cost d k (SublinearChoresMMS.Disposal.bundle A5 k) := h1
    _ = J5.cost k (bundle A5 k) := rfl
    _ ≤ α * J.w k := h2

end ChoresWMMS.T1


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.T1

open Finset

/-- `2K + 1 ≤ 2^(K+1)`. -/
theorem two_mul_add_one_le (K : ℕ) : 2 * K + 1 ≤ 2 ^ (K + 1) := by
  have := Nat.lt_two_pow_self (n := K)
  rw [pow_succ]; omega

/-- A dyadic exponent `Q ≥ P` with `B (Q + 1) 2^P ≤ η 2^Q`. -/
theorem choose_Q (P B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ Q : ℕ, P ≤ Q ∧ (B : ℝ) * (Q + 1) * 2 ^ P ≤ η * 2 ^ Q := by
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt (2 * (B : ℝ) * 2 ^ P / η) (by norm_num : (1 : ℝ) < 2)
  set K := max K0 P
  have hK : 2 * (B : ℝ) * 2 ^ P / η < 2 ^ K :=
    lt_of_lt_of_le hK0 (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  refine ⟨2 * K, by omega, ?_⟩
  have h1 : ((2 * K : ℕ) : ℝ) + 1 ≤ 2 ^ (K + 1) := by exact_mod_cast two_mul_add_one_le K
  have h2 : 2 * (B : ℝ) * 2 ^ P < η * 2 ^ K := by
    rw [div_lt_iff₀ hη] at hK; linarith
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hpK : (0 : ℝ) < 2 ^ K := by positivity
  calc (B : ℝ) * ((2 * K : ℕ) + 1) * 2 ^ P ≤ B * 2 ^ (K + 1) * 2 ^ P := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h1 hB
    _ = (2 * B * 2 ^ P) * 2 ^ K := by rw [pow_succ]; ring
    _ ≤ (η * 2 ^ K) * 2 ^ K := mul_le_mul_of_nonneg_right h2.le hpK.le
    _ = η * 2 ^ (2 * K) := by rw [two_mul, pow_add]; ring

open Classical in
/-- Rounding a weight `0 < x ≤ ω₀` up to a dyadic fraction of `ω₀`. -/
theorem round_up_facts (ω₀ x : ℝ) (hω : 0 < ω₀) (hx : 0 < x) (hxω : x ≤ ω₀)
    (hex : ∃ p : ℕ, ω₀ / 2 ^ (p + 1) < x) :
    x ≤ ω₀ / 2 ^ Nat.find hex ∧ ω₀ / 2 ^ Nat.find hex < 2 * x := by
  have hspec := Nat.find_spec hex
  constructor
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, pow_zero, div_one]; exact hxω
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
  · rw [pow_succ, ← div_div] at hspec
    linarith

open Classical in
/-- Rounding a cost `0 ≤ s ≤ ω` down to a dyadic fraction `ω/2^q` of `ω`, with `q ≤ Q`. -/
theorem round_down_facts (ω s : ℝ) (Q : ℕ) (hω : 0 < ω) (hs : 0 ≤ s) (hsω : s ≤ ω)
    (hex : ∃ p : ℕ, ω / 2 ^ p ≤ s ∨ p = Q) :
    Nat.find hex ≤ Q ∧ ω / 2 ^ Nat.find hex ≤ s + ω / 2 ^ Q ∧ s < 2 * (ω / 2 ^ Nat.find hex) := by
  have hle : Nat.find hex ≤ Q := Nat.find_min' hex (Or.inr rfl)
  refine ⟨hle, ?_, ?_⟩
  · rcases Nat.find_spec hex with h | h
    · have : 0 < ω / 2 ^ Q := by positivity
      linarith
    · rw [h]; linarith
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, pow_zero, div_one]; linarith
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      have key : ∀ q : ℕ, 1 ≤ q → ω / 2 ^ (q - 1) = 2 * (ω / 2 ^ q) := by
        intro q hq
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
        rw [show 1 + r - 1 = r by omega, pow_add]
        field_simp
      have h2 := key (Nat.find hex) h
      rw [← h2]; exact this.1

/-- The instance `J₄` of the reduction: original items cost `ε u_k(e)`; the compensating item
`(i, j, l)` costs `ε 2^{a_{ij}(l)}` to its owner `i` and `ε` to everybody else. -/
def J4 {n m L : ℕ} (Jw : Fin n → ℝ) (ε : ℝ) (u : Fin n → Fin m → ℕ)
    (a : Fin n → Fin n → Fin L → ℕ) : Instance (Fin n) (Fin m ⊕ (Fin n × Fin n × Fin L)) where
  w := Jw
  v k x := match x with
    | Sum.inl e => ε * u k e
    | Sum.inr (i, j, l) => if k = i then ε * 2 ^ a i j l else ε

/-- Agent `k`'s packing of `J₄`: original items by her partition `P`, own compensating items
`(k, j, l)` into bundle `j`, all foreign compensating items into bundle `0`. -/
def pack {n m L : ℕ} [NeZero n] (P : Fin m → Fin n) (k : Fin n) :
    Fin m ⊕ (Fin n × Fin n × Fin L) → Fin n
  | Sum.inl e => P e
  | Sum.inr (i, j, _) => if k = i then j else 0

theorem pack_inl {n m L : ℕ} [NeZero n] (P : Fin m → Fin n) (k : Fin n) (e : Fin m) :
    pack (L := L) P k (Sum.inl e) = P e := rfl

theorem pack_inr {n m L : ℕ} [NeZero n] (P : Fin m → Fin n) (k i j : Fin n) (l : Fin L) :
    pack (L := L) P k (Sum.inr (i, j, l)) = if k = i then j else 0 := rfl

theorem J4_inl {n m L : ℕ} (Jw : Fin n → ℝ) (ε : ℝ) (u : Fin n → Fin m → ℕ)
    (a : Fin n → Fin n → Fin L → ℕ) (k : Fin n) (e : Fin m) :
    (J4 Jw ε u a).v k (Sum.inl e) = ε * u k e := rfl

theorem J4_inr {n m L : ℕ} (Jw : Fin n → ℝ) (ε : ℝ) (u : Fin n → Fin m → ℕ)
    (a : Fin n → Fin n → Fin L → ℕ) (k i j : Fin n) (l : Fin L) :
    (J4 Jw ε u a).v k (Sum.inr (i, j, l)) = if k = i then ε * 2 ^ a i j l else ε := rfl

theorem pack_cost {n m L : ℕ} [NeZero n] (Jw : Fin n → ℝ) (ε : ℝ) (u : Fin n → Fin m → ℕ)
    (a : Fin n → Fin n → Fin L → ℕ) (P : Fin m → Fin n) (k j : Fin n) :
    (J4 Jw ε u a).cost k (bundle (pack (L := L) P k) j) =
      ε * ((∑ e ∈ bundle P j, (u k e : ℝ)) + (∑ l, (2 : ℝ) ^ a k j l) +
        (if j = 0 then ((n - 1) * (n * L) : ℕ) else 0)) := by
  unfold Instance.cost bundle
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  have hinl : (∑ x : Fin m, if pack (L := L) P k (Sum.inl x) = j then
      (J4 Jw ε u a).v k (Sum.inl x) else 0) =
      ε * ∑ e ∈ univ.filter (fun e => P e = j), (u k e : ℝ) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [pack_inl, J4_inl]
    split_ifs <;> simp
  have hinr : (∑ y : Fin n × Fin n × Fin L, if pack (L := L) P k (Sum.inr y) = j then
      (J4 Jw ε u a).v k (Sum.inr y) else 0) =
      ε * ((∑ l, (2 : ℝ) ^ a k j l) + (if j = 0 then ((n - 1) * (n * L) : ℕ) else 0)) := by
    have h1 : ∀ y : Fin n × Fin n × Fin L, (if pack (L := L) P k (Sum.inr y) = j then
        (J4 Jw ε u a).v k (Sum.inr y) else 0) =
        if (if k = y.1 then y.2.1 else 0) = j then
          (if k = y.1 then ε * 2 ^ a y.1 y.2.1 y.2.2 else ε) else 0 := by
      rintro ⟨i, j', l⟩
      rw [pack_inr, J4_inr]
    rw [Finset.sum_congr rfl (fun y _ => h1 y)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ k)]
    simp only [if_true]
    have hown : (∑ j' : Fin n, ∑ l : Fin L, if j' = j then ε * 2 ^ a k j' l else 0) =
        ε * ∑ l, (2 : ℝ) ^ a k j l := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.mul_sum]
    have hfor : ∀ i ∈ univ.erase k, (∑ j' : Fin n, ∑ l : Fin L,
        if (if k = i then j' else 0) = j then (if k = i then ε * 2 ^ a i j' l else ε) else 0) =
        if j = 0 then ε * (n * L : ℕ) else 0 := by
      intro i hi
      have hki : k ≠ i := fun h => (Finset.mem_erase.mp hi).1 (h ▸ rfl)
      simp only [hki, if_false]
      by_cases hj : (0 : Fin n) = j
      · subst hj; simp; ring
      · simp [hj, Ne.symm hj]
    rw [hown, Finset.sum_congr rfl hfor]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
    by_cases hj : j = 0
    · simp only [hj, if_true, nsmul_eq_mul]; push_cast; ring
    · simp [hj]
  rw [hinl, hinr]
  ring

end ChoresWMMS.T1


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.T1

open Finset

section Generic2

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem exists_opt' (I : Instance N M) (i : N) :
    ∃ B : M → N, WMMS I i = I.w i * unfairness I i B := by
  obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
    (fun A => unfairness I i A)
  exact ⟨B, by unfold WMMS; rw [hB]⟩

theorem wmms_nonneg' (I : Instance N M) (hI : I.Valid) (i : N) : 0 ≤ WMMS I i := by
  unfold WMMS
  apply mul_nonneg (hI.1 i).le
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
    (fun A => unfairness I i A)
  rw [hA]
  obtain ⟨j⟩ := ‹Nonempty N›
  exact le_trans (div_nonneg (Finset.sum_nonneg (fun e _ => hI.2 i e)) (hI.1 j).le)
    (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (Finset.mem_univ j))

end Generic2

open Classical in
/-- Theorem 1 for an instance on `Fin n`, `Fin m` with weights sorted decreasingly. -/
theorem core {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    (hanti : Antitone I.w) (α : ℝ) (hα : 0 ≤ α)
    (hcan : ∀ (n m : ℕ) [NeZero n] (J : Instance (Fin n) (Fin m)),
      IsCanonical J → ∃ A : Fin m → Fin n, IsApproxWMMS J α A) :
    ∃ A : Fin m → Fin n, IsApproxWMMS I (4 * α) A := by
  -- Step 1: dyadic weights
  have hω₀ : 0 < I.w 0 := hI.1 0
  have hwle : ∀ j, I.w j ≤ I.w 0 := fun j => hanti (Fin.zero_le j)
  have hexw : ∀ j, ∃ p : ℕ, I.w 0 / 2 ^ (p + 1) < I.w j := by
    intro j
    obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (I.w 0 / I.w j) (by norm_num : (1 : ℝ) < 2)
    refine ⟨p, ?_⟩
    rw [div_lt_iff₀ (hI.1 j)] at hp
    rw [div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ^ p ≤ 2 ^ (p + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [hI.1 j]
  let pw : Fin n → ℕ := fun j => Nat.find (hexw j)
  have hrw : ∀ j, I.w j ≤ I.w 0 / 2 ^ pw j ∧ I.w 0 / 2 ^ pw j < 2 * I.w j :=
    fun j => round_up_facts (I.w 0) (I.w j) hω₀ (hI.1 j) (hwle j) (hexw j)
  have hpw_mono : ∀ i j : Fin n, i ≤ j → pw i ≤ pw j := by
    intro i j hij
    exact Nat.find_min' (hexw i) (lt_of_lt_of_le (Nat.find_spec (hexw j)) (hanti hij))
  have hpw0 : pw 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.find_min' (hexw 0)
    rw [zero_add, pow_one]; linarith
  set W : ℝ := ∑ j, I.w 0 / 2 ^ pw j with hW
  have hWpos : 0 < W := Finset.sum_pos (fun j _ => by positivity) univ_nonempty
  set ω : ℝ := I.w 0 / W with hω
  have hωpos : 0 < ω := by positivity
  set Jw : Fin n → ℝ := fun j => ω / 2 ^ pw j with hJw
  have hJw_eq : ∀ j, Jw j = (I.w 0 / 2 ^ pw j) / W := by intro j; simp only [hJw, hω]; ring
  have hJw_pos : ∀ j, 0 < Jw j := fun j => by positivity
  have hJw_le : ∀ j, Jw j ≤ ω := fun j => div_le_self hωpos.le (one_le_pow₀ (by norm_num))
  have hJw_sum : ∑ j, Jw j = 1 := by
    simp only [hJw_eq]; rw [← Finset.sum_div, ← hW, div_self hWpos.ne']
  have hJw0 : Jw 0 = ω := by simp [hJw, hpw0]
  -- Step 2: the slack η
  set r : Fin n → ℝ := fun i => (I.w 0 / 2 ^ pw i) / I.w i with hr
  have hr_lt : ∀ i, r i < 2 := fun i => by
    simp only [hr]; rw [div_lt_iff₀ (hI.1 i)]; exact (hrw i).2
  have hr_ge : ∀ i, 1 ≤ r i := fun i => by
    simp only [hr]; rw [le_div_iff₀ (hI.1 i), one_mul]; exact (hrw i).1
  set η : ℝ := univ.inf' univ_nonempty (fun i => 1 - r i / 2) with hη
  have hη_pos : 0 < η := by
    rw [hη, Finset.lt_inf'_iff]; intro i _; linarith [hr_lt i]
  have hη_le : ∀ i, η ≤ 1 - r i / 2 := fun i => Finset.inf'_le _ (mem_univ i)
  have hη_lt : η < 1 := by have := hη_le 0; have := hr_ge 0; linarith
  -- Step 3: WMMS-defining partitions and scaled costs
  have hμ : ∀ i, 0 ≤ WMMS I i := fun i => wmms_nonneg' I hI i
  have hopt : ∀ i, ∃ B : Fin m → Fin n, WMMS I i = I.w i * unfairness I i B :=
    fun i => exists_opt' I i
  choose P hP using hopt
  have hPb : ∀ i j, I.cost i (bundle (P i) j) ≤ WMMS I i * I.w j / I.w i := by
    intro i j
    have h := Finset.le_sup' (fun j => I.cost i (bundle (P i) j) / I.w j) (mem_univ j)
    have h' : I.cost i (bundle (P i) j) / I.w j ≤ unfairness I i (P i) := h
    have hu : unfairness I i (P i) = WMMS I i / I.w i := by
      rw [hP i]; field_simp [(hI.1 i).ne']
    rw [hu, div_le_div_iff₀ (hI.1 j) (hI.1 i)] at h'
    rw [le_div_iff₀ (hI.1 i)]
    linarith
  set cc : Fin n → ℝ := fun i => if WMMS I i = 0 then 0 else (1 - η) * I.w i / (WMMS I i * W)
    with hcc
  have hcc_nonneg : ∀ i, 0 ≤ cc i := by
    intro i; simp only [hcc]; split_ifs
    · exact le_rfl
    · have := hμ i; have := hI.1 i
      apply div_nonneg (mul_nonneg (by linarith) this.le) (mul_nonneg (hμ i) hWpos.le)
  set s : Fin n → Fin m → ℝ := fun i e => cc i * I.v i e with hs
  have hs_nonneg : ∀ i e, 0 ≤ s i e := fun i e => mul_nonneg (hcc_nonneg i) (hI.2 i e)
  have hs_bundle : ∀ i j, ∑ e ∈ bundle (P i) j, s i e ≤ (1 - η) * Jw j := by
    intro i j
    rw [← Finset.mul_sum]
    change cc i * I.cost i (bundle (P i) j) ≤ _
    by_cases h0 : WMMS I i = 0
    · simp only [hcc, h0, if_true, zero_mul]
      exact mul_nonneg (by linarith) (hJw_pos j).le
    · have hpos : 0 < WMMS I i := lt_of_le_of_ne (hμ i) (Ne.symm h0)
      calc cc i * I.cost i (bundle (P i) j) ≤ cc i * (WMMS I i * I.w j / I.w i) :=
            mul_le_mul_of_nonneg_left (hPb i j) (hcc_nonneg i)
        _ = (1 - η) * I.w j / W := by
            simp only [hcc, h0, if_false]
            field_simp [(hI.1 i).ne']
        _ ≤ (1 - η) * Jw j := by
            rw [hJw_eq, mul_div_assoc]
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact div_le_div_of_nonneg_right (hrw j).1 hWpos.le
  have hs_le : ∀ i e, s i e ≤ ω := by
    intro i e
    have h1 : s i e ≤ ∑ e' ∈ bundle (P i) (P i e), s i e' :=
      Finset.single_le_sum (fun e' _ => hs_nonneg i e') (by simp [bundle])
    have h2 := hs_bundle i (P i e)
    have h3 := hJw_le (P i e)
    have h4 := hJw_pos (P i e)
    nlinarith
  -- Step 4: the dyadic resolution Q
  set P0 : ℕ := univ.sup' univ_nonempty pw with hP0
  have hpwP0 : ∀ j, pw j ≤ P0 := fun j => Finset.le_sup' pw (mem_univ j)
  obtain ⟨Q, hPQ, hQ⟩ := choose_Q P0 (m + n * n + 1) η hη_pos
  set L : ℕ := Q + 1 with hL
  set ε : ℝ := ω / 2 ^ Q with hε
  have hεpos : 0 < ε := by positivity
  have hpwQ : ∀ j, pw j ≤ Q := fun j => le_trans (hpwP0 j) hPQ
  have hJwε : ∀ j, Jw j = ε * 2 ^ (Q - pw j) := by
    intro j
    simp only [hJw, hε]
    have : (2 : ℝ) ^ Q = 2 ^ (Q - pw j) * 2 ^ (pw j) := by
      rw [← pow_add]; congr 1; have := hpwQ j; omega
    rw [this]; field_simp
  -- Step 5: rounded costs
  have hexq : ∀ i e, ∃ p : ℕ, ω / 2 ^ p ≤ s i e ∨ p = Q := fun i e => ⟨Q, Or.inr rfl⟩
  let q : Fin n → Fin m → ℕ := fun i e => Nat.find (hexq i e)
  have hqf : ∀ i e, q i e ≤ Q ∧ ω / 2 ^ q i e ≤ s i e + ε ∧ s i e < 2 * (ω / 2 ^ q i e) :=
    fun i e => round_down_facts ω (s i e) Q hωpos (hs_nonneg i e) (hs_le i e) (hexq i e)
  let u : Fin n → Fin m → ℕ := fun i e => 2 ^ (Q - q i e)
  have hu : ∀ i e, ε * (u i e : ℝ) = ω / 2 ^ q i e := by
    intro i e
    simp only [u, hε]
    push_cast
    have : (2 : ℝ) ^ Q = 2 ^ (Q - q i e) * 2 ^ (q i e) := by
      rw [← pow_add]; congr 1; have := (hqf i e).1; omega
    rw [this]; field_simp
  -- Step 6: gaps
  set F : Fin n → Fin n → ℕ := fun i j =>
    ∑ e ∈ bundle (P i) j, u i e + (if j = 0 then (n - 1) * (n * L) else 0) with hF
  have hgap : ∀ i j, F i j + L ≤ 2 ^ (Q - pw j) := by
    intro i j
    have hsum : ε * (∑ e ∈ bundle (P i) j, (u i e : ℝ)) ≤ (1 - η) * Jw j + m * ε := by
      rw [Finset.mul_sum]
      calc ∑ e ∈ bundle (P i) j, ε * (u i e : ℝ) ≤ ∑ e ∈ bundle (P i) j, (s i e + ε) :=
            Finset.sum_le_sum (fun e _ => by rw [hu]; exact (hqf i e).2.1)
        _ = ∑ e ∈ bundle (P i) j, s i e + (bundle (P i) j).card * ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 - η) * Jw j + m * ε := by
            have hc : ((bundle (P i) j).card : ℝ) ≤ m := by
              have := Finset.card_le_univ (bundle (P i) j)
              rw [Fintype.card_fin] at this
              exact_mod_cast this
            nlinarith [hs_bundle i j, hεpos]
    have hbig : ((m : ℝ) + (n * n + 1) * L) * ε ≤ η * Jw j := by
      have h1 : ((m : ℝ) + (n * n + 1) * L) ≤ ((m + n * n + 1 : ℕ) : ℝ) * ((Q : ℝ) + 1) := by
        rw [hL]; push_cast
        have : (0 : ℝ) ≤ m * Q := by positivity
        nlinarith
      have h2 : ((m + n * n + 1 : ℕ) : ℝ) * ((Q : ℝ) + 1) * ε ≤ η * (ω / 2 ^ P0) := by
        have hQ' := hQ
        calc ((m + n * n + 1 : ℕ) : ℝ) * ((Q : ℝ) + 1) * ε
            = (((m + n * n + 1 : ℕ) : ℝ) * ((Q : ℝ) + 1) * 2 ^ P0) * (ω / (2 ^ Q * 2 ^ P0)) := by
              rw [hε]; field_simp
          _ ≤ (η * 2 ^ Q) * (ω / (2 ^ Q * 2 ^ P0)) :=
              mul_le_mul_of_nonneg_right hQ' (by positivity)
          _ = η * (ω / 2 ^ P0) := by field_simp
      have h3 : ω / 2 ^ P0 ≤ Jw j :=
        div_le_div_of_nonneg_left hωpos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (hpwP0 j))
      calc ((m : ℝ) + (n * n + 1) * L) * ε ≤ ((m + n * n + 1 : ℕ) : ℝ) * ((Q : ℝ) + 1) * ε :=
            mul_le_mul_of_nonneg_right h1 hεpos.le
        _ ≤ η * (ω / 2 ^ P0) := h2
        _ ≤ η * Jw j := mul_le_mul_of_nonneg_left h3 hη_pos.le
    have hext : (((if j = 0 then (n - 1) * (n * L) else 0 : ℕ)) : ℝ) ≤ n * n * L := by
      have : (if j = 0 then (n - 1) * (n * L) else 0 : ℕ) ≤ n * n * L := by
        split_ifs
        · have : (n - 1) * (n * L) ≤ n * (n * L) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
          linarith
        · exact Nat.zero_le _
      exact_mod_cast this
    have hreal : ((F i j + L : ℕ) : ℝ) ≤ ((2 ^ (Q - pw j) : ℕ) : ℝ) := by
      have hFc : ((F i j : ℕ) : ℝ) = ∑ e ∈ bundle (P i) j, (u i e : ℝ) +
          (((if j = 0 then (n - 1) * (n * L) else 0 : ℕ)) : ℝ) := by
        simp only [hF]; push_cast; rfl
      rw [Nat.cast_add, hFc, Nat.cast_pow, Nat.cast_ofNat]
      have hJ := hJwε j
      have key : ε * (∑ e ∈ bundle (P i) j, (u i e : ℝ) +
          (((if j = 0 then (n - 1) * (n * L) else 0 : ℕ)) : ℝ) + L) ≤ ε * 2 ^ (Q - pw j) := by
        rw [← hJ]
        nlinarith [hsum, hbig, hext, hεpos]
      exact le_of_mul_le_mul_left key hεpos
    exact_mod_cast hreal
  -- Step 7: compensating pieces
  have hpieces : ∀ i j, ∃ a : Fin L → ℕ, ∑ l, 2 ^ a l = 2 ^ (Q - pw j) - F i j := by
    intro i j
    have h := hgap i j
    apply exact_pieces (Q + 1) _ L _ le_rfl (by omega)
    have h1 : 2 ^ (Q - pw j) ≤ 2 ^ Q := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ Q < 2 ^ (Q + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  choose a ha using hpieces
  have ha_le : ∀ i j l, a i j l ≤ Q := by
    intro i j l
    have h1 : 2 ^ a i j l ≤ ∑ l', 2 ^ a i j l' :=
      Finset.single_le_sum (f := fun l' => 2 ^ a i j l') (fun _ _ => Nat.zero_le _) (mem_univ l)
    rw [ha] at h1
    have h2 : 2 ^ (Q - pw j) ≤ 2 ^ Q := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ a i j l ≤ 2 ^ Q := le_trans h1 (le_trans (Nat.sub_le _ _) h2)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3
  -- Step 8: the instance J₄ and the canonical reduction
  clear_value cc s ε η r Jw ω W
  obtain ⟨A4, hA4⟩ := reduce_to_canonical (J4 Jw ε u a) α hJw_pos
    (fun i j hij => by
      show Jw j ≤ Jw i
      simp only [hJw]
      exact div_le_div_of_nonneg_left hωpos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (hpw_mono i j hij)))
    hJw_sum
    (fun j => ⟨pw j, by show Jw j = Jw 0 / 2 ^ pw j; rw [hJw0]; simp only [hJw]⟩)
    (by
      intro k x
      rcases x with e | ⟨i, j, l⟩
      · exact ⟨q k e, by show ε * (u k e : ℝ) = Jw 0 / 2 ^ q k e; rw [hJw0, hu]⟩
      · rw [J4_inr]
        show ∃ p : ℕ, _ = Jw 0 / 2 ^ p
        rw [hJw0]
        split_ifs
        · refine ⟨Q - a i j l, ?_⟩
          rw [hε]
          have : (2 : ℝ) ^ Q = 2 ^ (Q - a i j l) * 2 ^ (a i j l) := by
            rw [← pow_add]; congr 1; have := ha_le i j l; omega
          rw [this]; field_simp
        · exact ⟨Q, hε⟩)
    (by
      intro k
      refine ⟨pack (L := L) (P k) k, fun j => ?_⟩
      rw [pack_cost]
      have hsum_nat : (∑ e ∈ bundle (P k) j, u k e) + (∑ l, 2 ^ a k j l) +
          (if j = 0 then (n - 1) * (n * L) else 0) = 2 ^ (Q - pw j) := by
        rw [ha]
        have := hgap k j
        have hFk : F k j = ∑ e ∈ bundle (P k) j, u k e +
            (if j = 0 then (n - 1) * (n * L) else 0) := rfl
        omega
      have hcast := congrArg (Nat.cast (R := ℝ)) hsum_nat
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hcast
      show _ = Jw j
      rw [hJwε j, ← hcast])
    hcan
  -- Step 9: back to I
  refine ⟨fun e => A4 (Sum.inl e), fun i => ?_⟩
  by_cases h0 : WMMS I i = 0
  · rw [h0, mul_zero]
    apply Finset.sum_nonpos
    intro e _
    have h1 : I.v i e ≤ I.cost i (bundle (P i) (P i e)) :=
      Finset.single_le_sum (fun e' _ => hI.2 i e') (by simp [bundle])
    have h2 := hPb i (P i e)
    rw [h0, zero_mul, zero_div] at h2
    linarith
  · have hpos : 0 < WMMS I i := lt_of_le_of_ne (hμ i) (Ne.symm h0)
    have hccpos : 0 < cc i := by
      simp only [hcc, h0, if_false]
      have := hI.1 i
      apply div_pos (mul_pos (by linarith) this) (mul_pos hpos hWpos)
    have hitem : ∀ e, I.v i e ≤ (2 / cc i) * (J4 Jw ε u a).v i (Sum.inl e) := by
      intro e
      rw [J4_inl, hu]
      have h1 := (hqf i e).2.2
      simp only [hs] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hccpos]
      linarith
    have hJ4 : ∑ e ∈ univ.filter (fun e => A4 (Sum.inl e) = i), (J4 Jw ε u a).v i (Sum.inl e)
        ≤ (J4 Jw ε u a).cost i (bundle A4 i) := by
      unfold Instance.cost bundle
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
      have : 0 ≤ ∑ y, if A4 (Sum.inr y) = i then (J4 Jw ε u a).v i (Sum.inr y) else 0 := by
        apply Finset.sum_nonneg
        rintro ⟨i', j', l⟩ _
        split_ifs
        · rw [J4_inr]
          split_ifs
          · exact mul_nonneg hεpos.le (pow_nonneg (by norm_num) _)
          · exact hεpos.le
        · exact le_rfl
      linarith
    have hfin : (2 / cc i) * (α * Jw i) ≤ 4 * α * WMMS I i := by
      have hr_i : I.w 0 / 2 ^ pw i = r i * I.w i := by
        simp only [hr]; field_simp [(hI.1 i).ne']
      have key : r i ≤ 2 * (1 - η) := by have := hη_le i; linarith
      have heq : (2 / cc i) * (α * Jw i) = 2 * α * WMMS I i * r i / (1 - η) := by
        rw [hJw_eq, hr_i]
        simp only [hcc, h0, if_false]
        field_simp [(hI.1 i).ne', hWpos.ne', hpos.ne']
      rw [heq, div_le_iff₀ (by linarith)]
      have h2 := mul_le_mul_of_nonneg_left key
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hα (hμ i)))
      linarith
    calc I.cost i (bundle (fun e => A4 (Sum.inl e)) i)
        = ∑ e ∈ univ.filter (fun e => A4 (Sum.inl e) = i), I.v i e := rfl
      _ ≤ ∑ e ∈ univ.filter (fun e => A4 (Sum.inl e) = i),
            (2 / cc i) * (J4 Jw ε u a).v i (Sum.inl e) :=
          Finset.sum_le_sum (fun e _ => hitem e)
      _ = (2 / cc i) * ∑ e ∈ univ.filter (fun e => A4 (Sum.inl e) = i),
            (J4 Jw ε u a).v i (Sum.inl e) := by rw [Finset.mul_sum]
      _ ≤ (2 / cc i) * (J4 Jw ε u a).cost i (bundle A4 i) :=
          mul_le_mul_of_nonneg_left hJ4 (div_pos two_pos hccpos).le
      _ ≤ (2 / cc i) * (α * Jw i) :=
          mul_le_mul_of_nonneg_left (hA4 i) (div_pos two_pos hccpos).le
      _ ≤ 4 * α * WMMS I i := hfin

end ChoresWMMS.T1


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.T1

open Finset

theorem theorem_1_proof (α : ℝ) (hα : 1 ≤ α)
    (hcan : ∀ (n m : ℕ) [NeZero n] (J : Instance (Fin n) (Fin m)),
      IsCanonical J → ∃ A : Fin m → Fin n, IsApproxWMMS J α A) :
    ∀ (N M : Type) [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
      (I : Instance N M), I.Valid → ∃ A : M → N, IsApproxWMMS I (4 * α) A := by
  intro N M _ _ _ _ _ I hI
  set n := Fintype.card N
  set m := Fintype.card M
  have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : Fin n ≃ N := (Fintype.equivFin N).symm
  let τ : Fin m ≃ M := (Fintype.equivFin M).symm
  let g : Fin n → ℝ := fun i => - I.w (e i)
  let σ : Fin n ≃ N := (Tuple.sort g).trans e
  have hc : (0 : ℝ) < 1 := one_pos
  set I' := relabel I σ τ 1 with hI'
  have hV' : I'.Valid := relabel_valid I hI σ τ 1 hc
  have hanti : Antitone I'.w := by
    intro i j hij
    have hm := Tuple.monotone_sort g hij
    show 1 * I.w (σ j) ≤ 1 * I.w (σ i)
    rw [one_mul, one_mul]
    simp only [Function.comp, g] at hm
    show I.w (e (Tuple.sort g j)) ≤ I.w (e (Tuple.sort g i))
    linarith
  obtain ⟨A', hA'⟩ := core I' hV' hanti α (by linarith) hcan
  refine ⟨relAlloc σ τ A', fun b => ?_⟩
  have h := hA' (σ.symm b)
  rw [cost_relabel, wmms_relabel I hI σ τ 1 hc, Equiv.apply_symm_apply] at h
  exact h

end ChoresWMMS.T1


open ChoresWMMS

theorem solution (α : ℝ) (hα : 1 ≤ α)
    (hcan : ∀ (n m : ℕ) [NeZero n] (J : Instance (Fin n) (Fin m)),
      IsCanonical J → ∃ A : Fin m → Fin n, IsApproxWMMS J α A) :
    ∀ (N M : Type) [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
      (I : Instance N M), I.Valid → ∃ A : M → N, IsApproxWMMS I (4 * α) A :=
  T1.theorem_1_proof α hα hcan
