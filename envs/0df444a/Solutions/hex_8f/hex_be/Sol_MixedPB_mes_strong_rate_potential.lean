-- Prove2me | solution 1 for MixedPB.mes_strong_rate_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:25:50.061448+00:00
-- url     : https://prove2.me/submissions/f418c9bc-d13b-49b0-ae4c-4b8de4deb2a7

import Theorems.hex_8e.hex_2a.Thm_MixedPB_mes_run_split_at_first_over_cap
import Theorems.hex_bf.hex_c2.Thm_MixedPB_mes_run_monotone

set_option autoImplicit false

namespace MixedPB.StrongPot

open MixedPB
open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (x : ℝ)
    (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p)) :
    ∃ ρ, ρ ≤ x ∧ MESRate I μ s p ρ := by
  have hc : ContinuousOn (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p))
      (Set.Icc 0 x) := by
    apply Continuous.continuousOn
    exact continuous_finsetSum _ (fun i _ => continuous_const.min
      (continuous_id.mul continuous_const))
  have h0 : (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p)) 0 ≤ I.cost p := by
    have : ∀ i ∈ supporters I p, min (s.remaining i) (0 * μ p) = 0 := by
      intro i _; rw [zero_mul]; exact min_eq_right (hr i)
    simp only
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    exact (I.cost_pos p).le
  obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc hx hc ⟨h0, hf⟩
  exact ⟨ρ, h2, h1, h3⟩

theorem least_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P)
    (x : ℝ) (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p)) :
    ∃ σ, IsLeastMESRate I μ s p σ ∧ σ ≤ x := by
  obtain ⟨ρ0, hle, hrate⟩ := rate_le I μ s p x hx hr hf
  set S : Set ℝ := {ρ | MESRate I μ s p ρ} with hS
  have hne : S.Nonempty := ⟨ρ0, hrate⟩
  have hbdd : BddBelow S := ⟨0, fun ρ h => h.1⟩
  have hclosed : IsClosed S := by
    have : S = {ρ : ℝ | 0 ≤ ρ} ∩
        (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p)) ⁻¹' {I.cost p} := by
      ext ρ; simp [hS, MESRate]
    rw [this]
    refine (isClosed_le continuous_const continuous_id).inter (isClosed_singleton.preimage ?_)
    exact continuous_finsetSum _ (fun i _ => continuous_const.min
      (continuous_id.mul continuous_const))
  refine ⟨sInf S, ⟨hclosed.csInf_mem hne hbdd, fun q hq => csInf_le hbdd hq⟩, ?_⟩
  exact (csInf_le hbdd hrate).trans hle

theorem vs_mono (I : Instance n P) (w : P → ℝ) (hw : ∀ q, 0 ≤ w q) (i : Fin n)
    {S T : Finset P} (h : S ⊆ T) :
    voterSatisfaction I w i S ≤ voterSatisfaction I w i T := by
  unfold voterSatisfaction
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun q _ _ => by split_ifs <;> simp [hw q])

theorem vs_scale (I : Instance n P) (μ f : P → ℝ) (c : ℝ) (i : Fin n) (S : Finset P) :
    voterSatisfaction I (fun q => μ q * (c * f q)) i S =
      c * voterSatisfaction I (fun q => μ q * f q) i S := by
  unfold voterSatisfaction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

/-- Sum over a subgroup of supporters is at most the supporters' funds. -/
theorem sub_sum_le (I : Instance n P) (s : MESState n P) (hr : ∀ i, 0 ≤ s.remaining i)
    (N' : Finset (Fin n)) (q : P) (f : Fin n → ℝ) (hf : ∀ i ∈ N' ∩ supporters I q, f i ≤ s.remaining i)
    (x : ℝ) (hx : 0 ≤ x) :
    ∑ i ∈ N' ∩ supporters I q, min (f i) x ≤ ∑ i ∈ supporters I q, min (s.remaining i) x := by
  calc ∑ i ∈ N' ∩ supporters I q, min (f i) x
      ≤ ∑ i ∈ N' ∩ supporters I q, min (s.remaining i) x :=
        Finset.sum_le_sum fun i hi => min_le_min_right _ (hf i hi)
    _ ≤ ∑ i ∈ supporters I q, min (s.remaining i) x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        intro i _ _
        exact le_min (hr i) hx


/-- Group cap `A(q) = c(q) / (|N' ∩ N_q| μ(q))`. -/
noncomputable def Acap (I : Instance n P) (μ : P → ℝ) (N' : Finset (Fin n)) (q : P) : ℝ :=
  I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q)

/-- Strong weight `ν(q) = μ(q) min(A(q), A(p))`. -/
noncomputable def nu (I : Instance n P) (μ : P → ℝ) (N' : Finset (Fin n)) (p q : P) : ℝ :=
  μ q * min (Acap I μ N' q) (Acap I μ N' p)

theorem Acap_nonneg (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (N' : Finset (Fin n))
    (q : P) : 0 ≤ Acap I μ N' q := by
  unfold Acap
  apply div_nonneg (I.cost_pos q).le
  exact mul_nonneg (Nat.cast_nonneg _) (hμ q).le

theorem nu_nonneg (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (N' : Finset (Fin n))
    (p q : P) : 0 ≤ nu I μ N' p q :=
  mul_nonneg (hμ q).le (le_min (Acap_nonneg I μ hμ N' q) (Acap_nonneg I μ hμ N' p))

theorem potential (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i) (u : MESState n P) (hrun : MESRun I μ ⟨P₀, b⟩ u)
    (hterm : MESTerminal I u) (p : P) (hp : p ∉ u.chosen) (N' : Finset (Fin n))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hP : I.cost p ≤ ∑ i ∈ N' ∩ supporters I p, min (max 0 (b i - lam *
      (voterSatisfaction I (nu I μ N' p) i u.chosen - voterSatisfaction I (nu I μ N' p) i P₀)))
      (lam * nu I μ N' p p))
    (hQ : ∀ q ∈ u.chosen, q ∉ P₀ → (N' ∩ supporters I q).Nonempty →
      Acap I μ N' q ≤ Acap I μ N' p →
      I.cost q ≤ ∑ i ∈ N' ∩ supporters I q, min (max 0 (b i - lam *
        (voterSatisfaction I (nu I μ N' p) i (u.chosen.erase q) -
          voterSatisfaction I (nu I μ N' p) i P₀))) (lam * nu I μ N' p q)) :
    False := by
  have hμ0 : ∀ q, 0 ≤ μ q := fun q => (hμ q).le
  have hν0 := nu_nonneg I μ hμ N' p
  set m : P → ℝ := fun q => min (Acap I μ N' q) (Acap I μ N' p) with hm
  have hνm : ∀ q, nu I μ N' p q = μ q * m q := fun q => rfl
  have hscale : ∀ i S, voterSatisfaction I (fun q => μ q * (lam * m q)) i S =
      lam * voterSatisfaction I (nu I μ N' p) i S := fun i S => vs_scale I μ m lam i S
  have hmono := mes_run_monotone I μ hμ0 _ _ hrun hb0
  have hm0 : ∀ q, 0 ≤ m q := fun q => le_min (Acap_nonneg I μ hμ N' q) (Acap_nonneg I μ hμ N' p)
  rcases mes_run_split_at_first_over_cap I μ hμ0 N' (fun q => lam * m q) ⟨P₀, b⟩ u hrun with
    h1 | ⟨t, q, ρ, hst, htu, hsel, hne, hlt, hspent⟩
  · -- no over-cap selection: `p` is affordable at the end
    have hfund := hterm p hp
    apply absurd hfund
    rw [not_lt]
    refine hP.trans ?_
    unfold SupporterFunds
    calc ∑ i ∈ N' ∩ supporters I p, min (max 0 (b i - lam *
          (voterSatisfaction I (nu I μ N' p) i u.chosen -
            voterSatisfaction I (nu I μ N' p) i P₀))) (lam * nu I μ N' p p)
        ≤ ∑ i ∈ N' ∩ supporters I p, u.remaining i := by
          refine Finset.sum_le_sum fun i hi => (min_le_left _ _).trans ?_
          refine max_le (hmono.2.2 i) ?_
          have := h1 i (Finset.mem_inter.1 hi).1
          simp only at this
          rw [hscale, hscale] at this
          linarith
      _ ≤ ∑ i ∈ supporters I p, u.remaining i :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun i _ _ => hmono.2.2 i)
  · -- first over-cap selection of `q` at state `t`
    have hmt := mes_run_monotone I μ hμ0 _ _ hst hb0
    have hrt : ∀ i, 0 ≤ t.remaining i := hmt.2.2
    have hqt : q ∉ t.chosen := hsel.1.1
    have htu_sub : insert q t.chosen ⊆ u.chosen := by
      have hb' : ∀ i, 0 ≤ (mesNext I μ t q ρ).remaining i := by
        intro i; simp only [mesNext]
        split_ifs
        · linarith [min_le_left (t.remaining i) (ρ * μ q)]
        · exact hrt i
      exact (mes_run_monotone I μ hμ0 _ _ htu hb').1
    have hP0t : P₀ ⊆ t.chosen := hmt.1
    have hqu : q ∈ u.chosen := htu_sub (Finset.mem_insert_self _ _)
    have hqP0 : q ∉ P₀ := fun h => hqt (hP0t h)
    have hpt : p ∉ t.chosen := fun h => hp (htu_sub (Finset.mem_insert_of_mem h))
    have hspent' : ∀ i ∈ N', b i - lam * (voterSatisfaction I (nu I μ N' p) i t.chosen -
        voterSatisfaction I (nu I μ N' p) i P₀) ≤ t.remaining i := by
      intro i hi
      have := hspent i hi
      simp only at this
      rw [hscale, hscale] at this
      linarith
    by_cases hA : Acap I μ N' q ≤ Acap I μ N' p
    · have hmq : m q = Acap I μ N' q := min_eq_left hA
      have hcq := hQ q hqu hqP0 hne hA
      have hsub : t.chosen ⊆ u.chosen.erase q := by
        intro x hx
        exact Finset.mem_erase.2 ⟨fun h => hqt (h ▸ hx), htu_sub (Finset.mem_insert_of_mem hx)⟩
      have hfund : I.cost q ≤ ∑ i ∈ supporters I q, min (t.remaining i) ((lam * m q) * μ q) := by
        refine hcq.trans ?_
        have hx : lam * nu I μ N' p q = (lam * m q) * μ q := by rw [hνm]; ring
        rw [hx]
        apply sub_sum_le I t hrt N' q _ _ _ (mul_nonneg (mul_nonneg hlam (hm0 q)) (hμ0 q))
        intro i hi
        refine max_le (hrt i) ?_
        have h1 := hspent' i (Finset.mem_inter.1 hi).1
        have h2 := vs_mono I (nu I μ N' p) hν0 i hsub
        nlinarith
      obtain ⟨σ, hσle, hσ⟩ := rate_le I μ t q (lam * m q) (mul_nonneg hlam (hm0 q)) hrt hfund
      have := hsel.2.1.2 σ hσ
      try simp only at hlt
      linarith
    · push Not at hA
      have hmq : m q = Acap I μ N' p := min_eq_right hA.le
      have hmp : m p = Acap I μ N' p := min_self _
      have hfund : I.cost p ≤ ∑ i ∈ supporters I p, min (t.remaining i) ((lam * m p) * μ p) := by
        refine hP.trans ?_
        have hx : lam * nu I μ N' p p = (lam * m p) * μ p := by rw [hνm]; ring
        rw [hx]
        apply sub_sum_le I t hrt N' p _ _ _ (mul_nonneg (mul_nonneg hlam (hm0 p)) (hμ0 p))
        intro i hi
        refine max_le (hrt i) ?_
        have h1 := hspent' i (Finset.mem_inter.1 hi).1
        have h2 := vs_mono I (nu I μ N' p) hν0 i
          (htu_sub.trans' (Finset.subset_insert q t.chosen))
        nlinarith
      obtain ⟨σ, hleast, hσle⟩ := least_rate_le I μ t p (lam * m p)
        (mul_nonneg hlam (hm0 p)) hrt hfund
      have hpur : MESPurchasable I t p := by
        refine ⟨hpt, hfund.trans ?_⟩
        unfold SupporterFunds
        exact Finset.sum_le_sum fun i _ => min_le_left _ _
      have := hsel.2.2 p σ hpur hleast
      try simp only at hlt
      rw [hmq] at hlt
      rw [hmp] at hσle
      linarith

end MixedPB.StrongPot

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i) (u : MESState n P) (hrun : MESRun I μ ⟨P₀, b⟩ u)
    (hterm : MESTerminal I u) (p : P) (hp : p ∉ u.chosen) (N' : Finset (Fin n))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hP : I.cost p ≤ ∑ i ∈ N' ∩ supporters I p, min (max 0 (b i - lam *
      (voterSatisfaction I (fun r => μ r * min (I.cost r / (((N' ∩ supporters I r).card : ℝ) * μ r)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))) i u.chosen -
        voterSatisfaction I (fun r => μ r * min (I.cost r / (((N' ∩ supporters I r).card : ℝ) * μ r)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))) i P₀)))
      (lam * (μ p * min (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)))))
    (hQ : ∀ q ∈ u.chosen, q ∉ P₀ → (N' ∩ supporters I q).Nonempty →
      I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q) ≤ I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p) →
      I.cost q ≤ ∑ i ∈ N' ∩ supporters I q, min (max 0 (b i - lam *
        (voterSatisfaction I (fun r => μ r * min (I.cost r / (((N' ∩ supporters I r).card : ℝ) * μ r)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))) i (u.chosen.erase q) -
          voterSatisfaction I (fun r => μ r * min (I.cost r / (((N' ∩ supporters I r).card : ℝ) * μ r)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))) i P₀)))
        (lam * (μ q * min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q)) (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))))) :
    False :=
  MixedPB.StrongPot.potential I μ hμ P₀ b hb0 u hrun hterm p hp N' lam hlam hP hQ
