-- Prove2me | solution 1 for MixedPB.theorem_5_strong_ejr_plus_dominated_payments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:16:34.886126+00:00
-- url     : https://prove2.me/submissions/f7b715d2-0d14-4abc-be1d-5d4cce197109

import Theorems.hex_4c.hex_90.Thm_MixedPB_mixed_stage_nested
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace MixedPB.VST5
open MixedPB

open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- If supporters can pay `c(p)` at per-unit rate `x`, some MES rate for `p` lies in `[0, x]`. -/
theorem core_exists_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (x : ℝ)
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

/-- Existence of the least MES rate, bounded by any rate at which supporters can pay. -/
theorem core_exists_least_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P)
    (x : ℝ) (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p)) :
    ∃ σ, IsLeastMESRate I μ s p σ ∧ σ ≤ x := by
  obtain ⟨ρ0, hle, hrate⟩ := core_exists_rate_le I μ s p x hx hr hf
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

/-- A least rate is at most any rate at which supporters can pay. -/
theorem core_least_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P)
    (x ρ : ℝ) (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p))
    (hρ : IsLeastMESRate I μ s p ρ) : ρ ≤ x := by
  obtain ⟨ρ0, hle, hrate⟩ := core_exists_rate_le I μ s p x hx hr hf
  exact (hρ.2 ρ0 hrate).trans hle

theorem core_run_chosen_mono (I : Instance n P) (μ : P → ℝ) {s u : MESState n P}
    (h : MESRun I μ s u) : s.chosen ⊆ u.chosen := by
  induction h with
  | refl s => exact subset_rfl
  | step s t u p ρ _ ht _ ih =>
    subst ht
    exact (Finset.subset_insert p s.chosen).trans ih

/-- The Strong-EJR+ payment cap of a project `q` relative to a group `N'` and project `p`. -/
noncomputable def coreTerm (I : Instance n P) (μ : P → ℝ) (N' : Finset (Fin n)) (p q : P) : ℝ :=
  μ q * min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q))
    (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p))

theorem coreTerm_nonneg (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q)
    (N' : Finset (Fin n)) (p q : P) : 0 ≤ coreTerm I μ N' p q := by
  unfold coreTerm
  apply mul_nonneg (hμ q).le
  apply le_min
  · exact div_nonneg (I.cost_pos q).le (mul_nonneg (Nat.cast_nonneg _) (hμ q).le)
  · exact div_nonneg (I.cost_pos p).le (mul_nonneg (Nat.cast_nonneg _) (hμ p).le)

/-- If `N'` meets `N_q` and every voter of `N' ∩ N_q` holds at least `coreTerm q` with
`coreTerm q = c(q)/|N' ∩ N_q|`, then supporters can fund `q` at rate `c(q)/(|N'∩N_q| μ q)`. -/
theorem core_fund (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (s : MESState n P)
    (hr : ∀ i, 0 ≤ s.remaining i) (N' : Finset (Fin n)) (q : P)
    (hne : (N' ∩ supporters I q).Nonempty)
    (hrem : ∀ j ∈ N' ∩ supporters I q,
      I.cost q / ((N' ∩ supporters I q).card : ℝ) ≤ s.remaining j) :
    I.cost q ≤ ∑ i ∈ supporters I q, min (s.remaining i)
      ((I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q)) * μ q) := by
  set k : ℝ := ((N' ∩ supporters I q).card : ℝ) with hk
  have hkpos : 0 < k := by rw [hk]; exact_mod_cast hne.card_pos
  have hmuq := hμ q
  have heq : (I.cost q / (k * μ q)) * μ q = I.cost q / k := by
    field_simp
  rw [heq]
  have hsub : N' ∩ supporters I q ⊆ supporters I q := Finset.inter_subset_right
  calc I.cost q = ∑ _i ∈ N' ∩ supporters I q, I.cost q / k := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hk]; field_simp
    _ = ∑ i ∈ N' ∩ supporters I q, min (s.remaining i) (I.cost q / k) := by
        apply Finset.sum_congr rfl
        intro j hj; exact (min_eq_right (hrem j hj)).symm
    _ ≤ ∑ i ∈ supporters I q, min (s.remaining i) (I.cost q / k) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _
        exact le_min (hr i) (div_nonneg (I.cost_pos q).le hkpos.le)

/-- The core MES argument (Skowron-style): if every voter of `N'` has endowment at least `A`,
has paid for `pre` at most the capped amounts, and the capped value of `P* ∪ {p}` is at most
`A`, then a terminal MES run cannot leave `p` unselected. -/
theorem core_mes_gen (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (pre : Finset P)
    (b π : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (Pstar : Finset P)
    (hmes : IsMESOutcome I μ pre b Pstar)
    (p : P) (hp : p ∉ Pstar) (N' : Finset (Fin n)) (hne : (N' ∩ supporters I p).Nonempty)
    (A : ℝ) (hA : ∀ i ∈ N', A ≤ π i + b i)
    (hπ : ∀ i ∈ N', (i ∈ supporters I p ∨ ∃ q ∈ Pstar, q ∉ pre ∧ i ∈ supporters I q ∧
        I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q) ≤
          I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)) →
      π i ≤ ∑ q ∈ pre ∩ I.approvals i, coreTerm I μ N' p q)
    (hviol : ∀ i ∈ N', ∑ q ∈ insert p Pstar ∩ I.approvals i, coreTerm I μ N' p q ≤ A) :
    False := by
  obtain ⟨u, hrun, hterm, hchosen⟩ := hmes
  have htn := coreTerm_nonneg I μ hμ N' p
  -- lower bound on remaining budgets under the invariant
  have lower : ∀ s : MESState n P, pre ⊆ s.chosen → s.chosen ⊆ Pstar →
      (∀ i ∈ N', b i - s.remaining i ≤
        ∑ q ∈ (s.chosen \ pre) ∩ I.approvals i, coreTerm I μ N' p q) →
      ∀ j ∈ N', (j ∈ supporters I p ∨ ∃ q ∈ Pstar, q ∉ pre ∧ j ∈ supporters I q ∧
        I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q) ≤
          I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)) →
      ∀ r, r ∈ insert p Pstar → r ∈ I.approvals j → r ∉ s.chosen →
        coreTerm I μ N' p r ≤ s.remaining j := by
    intro s hpre hsub hinv j hj hgood r hr hrj hrc
    have h1 := hinv j hj
    have h2 := hA j hj
    have h3 := hπ j hj hgood
    have hsplit : ∑ q ∈ s.chosen ∩ I.approvals j, coreTerm I μ N' p q =
        ∑ q ∈ pre ∩ I.approvals j, coreTerm I μ N' p q +
          ∑ q ∈ (s.chosen \ pre) ∩ I.approvals j, coreTerm I μ N' p q := by
      rw [← Finset.sum_union]
      · congr 1
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hx1, hx2⟩
          by_cases hxp : x ∈ pre
          · exact Or.inl ⟨hxp, hx2⟩
          · exact Or.inr ⟨⟨hx1, hxp⟩, hx2⟩
        · rintro (⟨hx1, hx2⟩ | ⟨⟨hx1, _⟩, hx2⟩)
          · exact ⟨hpre hx1, hx2⟩
          · exact ⟨hx1, hx2⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2
        exact hx2.1.2 hx1.1
    have h4 : ∑ q ∈ insert r (s.chosen ∩ I.approvals j), coreTerm I μ N' p q ≤
        ∑ q ∈ insert p Pstar ∩ I.approvals j, coreTerm I μ N' p q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Finset.mem_inter.2 ⟨hr, hrj⟩
        · rw [Finset.mem_inter] at hx ⊢
          exact ⟨Finset.mem_insert_of_mem (hsub hx.1), hx.2⟩
      · intro x _ _; exact htn x
    rw [Finset.sum_insert (fun h => hrc (Finset.mem_inter.1 h).1)] at h4
    have h5 := hviol j hj
    linarith
  have key : ∀ s v : MESState n P, MESRun I μ s v →
      (∀ i, 0 ≤ s.remaining i) → pre ⊆ s.chosen → v.chosen = Pstar → MESTerminal I v →
      (∀ i ∈ N', b i - s.remaining i ≤
        ∑ q ∈ (s.chosen \ pre) ∩ I.approvals i, coreTerm I μ N' p q) → False := by
    intro s v hsv
    induction hsv with
    | refl s =>
      intro hr hpre hch hT hinv
      have hpc : p ∉ s.chosen := by rw [hch]; exact hp
      have hT' := hT p hpc
      have hsub : s.chosen ⊆ Pstar := by rw [hch]
      -- every voter of N' ∩ N_p holds at least c(p)/|N' ∩ N_p|
      have hrem : ∀ j ∈ N' ∩ supporters I p,
          I.cost p / ((N' ∩ supporters I p).card : ℝ) ≤ s.remaining j := by
        intro j hj
        have hjN : j ∈ N' := (Finset.mem_inter.1 hj).1
        have hjp : p ∈ I.approvals j := by
          have := (Finset.mem_inter.1 hj).2
          simp [supporters] at this; exact this
        have := lower s hpre hsub hinv j hjN (Or.inl (Finset.mem_inter.1 hj).2) p
          (Finset.mem_insert_self _ _) hjp hpc
        have hval : coreTerm I μ N' p p = I.cost p / ((N' ∩ supporters I p).card : ℝ) := by
          unfold coreTerm; rw [min_self]
          have hk : (0 : ℝ) < ((N' ∩ supporters I p).card : ℝ) := by exact_mod_cast hne.card_pos
          have := hμ p
          field_simp
        rwa [hval] at this
      have hf := core_fund I μ hμ s hr N' p hne hrem
      have : I.cost p ≤ SupporterFunds I s p := by
        unfold SupporterFunds
        refine hf.trans (Finset.sum_le_sum fun i _ => min_le_left _ _)
      linarith
    | step s t v q ρ hsel ht hrest ih =>
      intro hr hpre hch hT hinv
      subst ht
      have hsv' := core_run_chosen_mono I μ hrest
      have hqv : q ∈ v.chosen := hsv' (Finset.mem_insert_self _ _)
      have hsub : s.chosen ⊆ Pstar := by
        rw [← hch]; exact (Finset.subset_insert _ _).trans hsv'
      have hqP : q ∈ Pstar := by rw [← hch]; exact hqv
      have hqs : q ∉ s.chosen := hsel.1.1
      have hpc : p ∉ s.chosen := fun h => hp (hsub h)
      have hρ0 : 0 ≤ ρ := hsel.2.1.1.1
      -- the key rate bound for voters of N' ∩ N_q
      have hrate : (N' ∩ supporters I q).Nonempty →
          ρ ≤ min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q))
            (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)) := by
        intro hqne
        set Xq := I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q) with hXq
        set Xp := I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p) with hXp
        have hkq : (0 : ℝ) < ((N' ∩ supporters I q).card : ℝ) := by exact_mod_cast hqne.card_pos
        have hkp : (0 : ℝ) < ((N' ∩ supporters I p).card : ℝ) := by exact_mod_cast hne.card_pos
        have hXq0 : 0 ≤ Xq := div_nonneg (I.cost_pos q).le (by have := hμ q; positivity)
        have hXp0 : 0 ≤ Xp := div_nonneg (I.cost_pos p).le (by have := hμ p; positivity)
        rcases le_total Xq Xp with hle | hle
        · rw [min_eq_left hle]
          have hrem : ∀ j ∈ N' ∩ supporters I q,
              I.cost q / ((N' ∩ supporters I q).card : ℝ) ≤ s.remaining j := by
            intro j hj
            have hjN : j ∈ N' := (Finset.mem_inter.1 hj).1
            have hjq : q ∈ I.approvals j := by
              have := (Finset.mem_inter.1 hj).2
              simp [supporters] at this; exact this
            have := lower s hpre hsub hinv j hjN
              (Or.inr ⟨q, hqP, fun h => hqs (hpre h), (Finset.mem_inter.1 hj).2, hle⟩) q
              (Finset.mem_insert_of_mem hqP) hjq hqs
            have hval : coreTerm I μ N' p q = I.cost q / ((N' ∩ supporters I q).card : ℝ) := by
              unfold coreTerm; rw [← hXq, ← hXp, min_eq_left hle, hXq]
              have := hμ q
              field_simp
            rwa [hval] at this
          have hf := core_fund I μ hμ s hr N' q hqne hrem
          exact core_least_rate_le I μ s q Xq ρ hXq0 hr hf hsel.2.1
        · rw [min_eq_right hle]
          have hrem : ∀ j ∈ N' ∩ supporters I p,
              I.cost p / ((N' ∩ supporters I p).card : ℝ) ≤ s.remaining j := by
            intro j hj
            have hjN : j ∈ N' := (Finset.mem_inter.1 hj).1
            have hjp : p ∈ I.approvals j := by
              have := (Finset.mem_inter.1 hj).2
              simp [supporters] at this; exact this
            have := lower s hpre hsub hinv j hjN (Or.inl (Finset.mem_inter.1 hj).2) p
              (Finset.mem_insert_self _ _) hjp hpc
            have hval : coreTerm I μ N' p p = I.cost p / ((N' ∩ supporters I p).card : ℝ) := by
              unfold coreTerm; rw [min_self]
              have := hμ p
              field_simp
            rwa [hval] at this
          have hf := core_fund I μ hμ s hr N' p hne hrem
          obtain ⟨σ, hσ, hσle⟩ := core_exists_least_rate_le I μ s p Xp hXp0 hr hf
          have hpur : MESPurchasable I s p := by
            refine ⟨hpc, ?_⟩
            unfold SupporterFunds
            refine hf.trans (Finset.sum_le_sum fun i _ => min_le_left _ _)
          exact (hsel.2.2 p σ hpur hσ).trans hσle
      apply ih
      · intro i
        simp only [mesNext]
        split_ifs
        · linarith [min_le_left (s.remaining i) (ρ * μ q)]
        · exact hr i
      · exact hpre.trans (Finset.subset_insert _ _)
      · exact hch
      · exact hT
      · intro i hi
        have hold := hinv i hi
        have hq_pre : q ∉ pre := fun h => hqs (hpre h)
        simp only [mesNext]
        by_cases hiq : i ∈ supporters I q
        · rw [if_pos hiq]
          have hqa : q ∈ I.approvals i := by simp [supporters] at hiq; exact hiq
          have hins : (insert q s.chosen \ pre) ∩ I.approvals i =
              insert q ((s.chosen \ pre) ∩ I.approvals i) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨⟨hx1 | hx1, hx2⟩, hx3⟩
              · exact Or.inl hx1
              · exact Or.inr ⟨⟨hx1, hx2⟩, hx3⟩
            · rintro (rfl | ⟨⟨hx1, hx2⟩, hx3⟩)
              · exact ⟨⟨Or.inl rfl, hq_pre⟩, hqa⟩
              · exact ⟨⟨Or.inr hx1, hx2⟩, hx3⟩
          rw [hins, Finset.sum_insert (fun h => hqs (Finset.mem_sdiff.1
            (Finset.mem_inter.1 h).1).1)]
          have hqne : (N' ∩ supporters I q).Nonempty := ⟨i, Finset.mem_inter.2 ⟨hi, hiq⟩⟩
          have hb := hrate hqne
          have hpay : min (s.remaining i) (ρ * μ q) ≤ coreTerm I μ N' p q := by
            unfold coreTerm
            calc min (s.remaining i) (ρ * μ q) ≤ ρ * μ q := min_le_right _ _
              _ = μ q * ρ := mul_comm _ _
              _ ≤ _ := mul_le_mul_of_nonneg_left hb (hμ q).le
          linarith
        · rw [if_neg hiq]
          have hqa : q ∉ I.approvals i := by simpa [supporters] using hiq
          have hins : (insert q s.chosen \ pre) ∩ I.approvals i =
              (s.chosen \ pre) ∩ I.approvals i := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨⟨hx1 | hx1, hx2⟩, hx3⟩
              · subst hx1; exact absurd hx3 hqa
              · exact ⟨⟨hx1, hx2⟩, hx3⟩
            · rintro ⟨⟨hx1, hx2⟩, hx3⟩
              exact ⟨⟨Or.inr hx1, hx2⟩, hx3⟩
          rw [hins]; exact hold
  apply key ⟨pre, b⟩ u hrun hb subset_rfl hchosen hterm
  intro i _
  simp


theorem mem_supporters_iff (I : Instance n P) (p : P) (i : Fin n) :
    i ∈ supporters I p ↔ p ∈ I.approvals i := by
  simp [supporters]

theorem projectValue_pos (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (q : P) :
    0 < projectValue I μ q := by
  unfold projectValue
  have h1 : (0 : ℝ) < ((supporters I q).card : ℝ) := by
    exact_mod_cast (I.support_nonempty q).card_pos
  have := hμ q; have := I.cost_pos q
  positivity

theorem mu_div_projectValue (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (q : P) :
    μ q / projectValue I μ q = I.cost q / ((supporters I q).card : ℝ) := by
  unfold projectValue
  have h1 : (0 : ℝ) < ((supporters I q).card : ℝ) := by
    exact_mod_cast (I.support_nonempty q).card_pos
  have := hμ q; have := I.cost_pos q
  field_simp
theorem vb_le_coreTerm (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q)
    (N' : Finset (Fin n)) (p q : P) (i : Fin n) (hi : i ∈ N') (hq : q ∈ I.approvals i)
    (hne : (N' ∩ supporters I p).Nonempty) (w : ℝ) (hw : projectValue I μ p ≤ w) :
    μ q / max (projectValue I μ q) w ≤ coreTerm I μ N' p q := by
  have hvq := projectValue_pos I μ hμ q
  have hvp := projectValue_pos I μ hμ p
  have hmq := hμ q
  have hmp := hμ p
  have hqne : (N' ∩ supporters I q).Nonempty :=
    ⟨i, Finset.mem_inter.2 ⟨hi, (mem_supporters_iff I q i).2 hq⟩⟩
  have hkq : (0 : ℝ) < ((N' ∩ supporters I q).card : ℝ) := by exact_mod_cast hqne.card_pos
  have hkp : (0 : ℝ) < ((N' ∩ supporters I p).card : ℝ) := by exact_mod_cast hne.card_pos
  have hkqle : ((N' ∩ supporters I q).card : ℝ) ≤ ((supporters I q).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hkple : ((N' ∩ supporters I p).card : ℝ) ≤ ((supporters I p).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  unfold coreTerm
  rw [mul_min_of_nonneg _ _ hmq.le]
  apply le_min
  · calc μ q / max (projectValue I μ q) w ≤ μ q / projectValue I μ q :=
          div_le_div_of_nonneg_left hmq.le hvq (le_max_left _ _)
      _ = I.cost q / ((supporters I q).card : ℝ) := mu_div_projectValue I μ hμ q
      _ ≤ I.cost q / ((N' ∩ supporters I q).card : ℝ) :=
          div_le_div_of_nonneg_left (I.cost_pos q).le hkq hkqle
      _ = μ q * (I.cost q / (((N' ∩ supporters I q).card : ℝ) * μ q)) := by
          field_simp
  · calc μ q / max (projectValue I μ q) w ≤ μ q / projectValue I μ p :=
          div_le_div_of_nonneg_left hmq.le hvp (hw.trans (le_max_right _ _))
      _ = μ q * (μ p / projectValue I μ p) / μ p := by field_simp
      _ = μ q * (I.cost p / ((supporters I p).card : ℝ)) / μ p := by
          rw [mu_div_projectValue I μ hμ p]
      _ ≤ μ q * (I.cost p / ((N' ∩ supporters I p).card : ℝ)) / μ p := by
          apply div_le_div_of_nonneg_right _ hmp.le
          apply mul_le_mul_of_nonneg_left _ hmq.le
          exact div_le_div_of_nonneg_left (I.cost_pos p).le hkp hkple
      _ = μ q * (I.cost p / (((N' ∩ supporters I p).card : ℝ) * μ p)) := by
          field_simp

/-- Projects bought during an MES run cost at most the total initial budget. -/
theorem run_cost_le (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) {s u : MESState n P}
    (h : MESRun I μ s u) (hr : ∀ i, 0 ≤ s.remaining i) :
    ∀ q ∈ u.chosen, q ∉ s.chosen → I.cost q ≤ ∑ i, s.remaining i := by
  induction h with
  | refl s => intro q hq hq'; exact absurd hq hq'
  | step s t u p ρ hsel ht hrest ih =>
    subst ht
    have hρ : 0 ≤ ρ := hsel.2.1.1.1
    have hnn : ∀ i, 0 ≤ (mesNext I μ s p ρ).remaining i := by
      intro i; simp only [mesNext]; split_ifs
      · linarith [min_le_left (s.remaining i) (ρ * μ p)]
      · exact hr i
    have hle : ∀ i, (mesNext I μ s p ρ).remaining i ≤ s.remaining i := by
      intro i; simp only [mesNext]; split_ifs
      · linarith [le_min (hr i) (mul_nonneg hρ (hμ p).le)]
      · exact le_rfl
    intro q hq hqs
    by_cases hqp : q = p
    · subst hqp
      have h1 := hsel.1.2
      unfold SupporterFunds at h1
      refine h1.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hr i)
    · have := ih hnn q hq (by simp only [mesNext, Finset.mem_insert]; push Not; exact ⟨hqp, hqs⟩)
      exact this.trans (Finset.sum_le_sum fun i _ => hle i)

lemma sum_inter_split (f : P → ℝ) (S U : Finset P) (A : Finset P) (hU : U ⊆ S) :
    ∑ q ∈ S ∩ A, f q = ∑ q ∈ U ∩ A, f q + ∑ q ∈ (S \ U) ∩ A, f q := by
  rw [← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hx, ha⟩; by_cases hxU : x ∈ U
      · exact Or.inl ⟨hxU, ha⟩
      · exact Or.inr ⟨⟨hx, hxU⟩, ha⟩
    · rintro (⟨hx, ha⟩ | ⟨⟨hx, _⟩, ha⟩)
      · exact ⟨hU hx, ha⟩
      · exact ⟨hx, ha⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx').1).2 (Finset.mem_inter.1 hx).1

lemma equal_split_total (I : Instance n P) (S : Finset P) :
    ∑ i, ∑ q ∈ S ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) = costSet I S := by
  have : ∀ i, ∑ q ∈ S ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) =
      ∑ q ∈ S, if i ∈ supporters I q then I.cost q / ((supporters I q).card : ℝ) else 0 := by
    intro i
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q; simp [supporters]
  simp_rw [this]
  rw [Finset.sum_comm]
  unfold costSet
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_filter]
  have hfil : (Finset.univ.filter fun i => i ∈ supporters I q) = supporters I q := by
    ext i; simp
  rw [hfil, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < ((supporters I q).card : ℝ) := by
    exact_mod_cast (I.support_nonempty q).card_pos
  field_simp

end MixedPB.VST5

open MixedPB MixedPB.VST5 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p ∧
          projectValue I G.μ p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre q →
          projectValue I G.μ q ≤ w i))
    (x : Fin n → P → ℝ)
    (hx : ∀ i q, 0 ≤ x i q ∧ x i q ≤ G.μ q / max (projectValue I G.μ q) (w i))
    (hπ : π = fun i => ∑ q ∈ pre ∩ I.approvals i, x i q)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hprinted : α ≤ αV)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αV final := by
  classical
  obtain ⟨_, hprepost, hpost, _, _⟩ := mixed_stage_nested I rules budgets initial final R B_MES
    pre mesOut hmix hstage
  obtain ⟨_, _, ⟨⟨hbnn, hbsum⟩, _⟩⟩ := hprofile
  obtain ⟨L, hL, hαV⟩ := hmin
  set μ := G.μ with hμdef
  have hμ : ∀ q, 0 < μ q := G.positive
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hA : αV * I.budget / n = L := by rw [hαV]; field_simp
  have hαB : α * I.budget = B_MES - costSet I pre := by
    rw [hshare]; field_simp
  have hcostmono : ∀ S T : Finset P, S ⊆ T → costSet I S ≤ costSet I T := fun S T h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun q _ _ => (I.cost_pos q).le)
  have hπi : ∀ i, π i = ∑ q ∈ pre ∩ I.approvals i, x i q := by
    intro i; rw [hπ]
  have hfnn : ∀ i q, 0 ≤ μ q / max (projectValue I μ q) (w i) := fun i q =>
    div_nonneg (hμ q).le ((projectValue_pos I μ hμ q).le.trans (le_max_left _ _))
  -- thresholds dominate the values of approved eligible projects
  have hwge : ∀ i q, q ∈ I.approvals i → ThresholdEligible I μ B_MES pre q →
      projectValue I μ q ≤ w i := by
    intro i q hq hel
    rcases hw i with ⟨hno, _⟩ | ⟨_, hall⟩
    · exact absurd ⟨q, hq, hel⟩ hno
    · exact hall q hq hel
  intro p hpf N' hne
  by_contra hcon
  push Not at hcon
  have hpm : p ∉ mesOut := fun h => hpf (hpost h)
  have hpp : p ∉ pre := fun h => hpm (hprepost h)
  have htn := coreTerm_nonneg I μ hμ N' p
  have hviol : ∀ i ∈ N', ∑ q ∈ insert p mesOut ∩ I.approvals i, coreTerm I μ N' p q ≤ L := by
    intro i hi
    rw [← hA]
    refine le_trans ?_ (hcon i hi)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.inter_subset_inter_right (Finset.insert_subset_insert p hpost)
    · intro x _ _; exact htn x
  by_cases hel : ThresholdEligible I μ B_MES pre p
  · -- Case A: `p` is eligible
    -- every project bought by MES is eligible
    have hmesel : ∀ q ∈ mesOut, q ∉ pre → ThresholdEligible I μ B_MES pre q := by
      intro q hq hqp
      obtain ⟨u, hrun, _, hu⟩ := hmes
      have h1 := run_cost_le I μ hμ hrun hbnn q (hu ▸ hq) hqp
      simp only at h1
      rw [hbsum, hαB] at h1
      have h2 : costSet I (upperContour I μ pre q) ≤ costSet I pre :=
        hcostmono _ _ (Finset.filter_subset _ _)
      exact ⟨hqp, by linarith⟩
    apply core_mes_gen I μ hμ pre b π hbnn mesOut hmes p hpm N' hne L
    · intro i _; exact hL.1 i
    · intro i hi hgood
      rw [hπi i]
      apply Finset.sum_le_sum
      intro q hq
      have hqa := (Finset.mem_inter.1 hq).2
      refine le_trans (hx i q).2 ?_
      rcases hgood with hip | ⟨r, hrm, hrp, hir, hle⟩
      · exact vb_le_coreTerm I μ hμ N' p q i hi hqa hne (w i)
          (hwge i p ((mem_supporters_iff I p i).1 hip) hel)
      · have hrne : (N' ∩ supporters I r).Nonempty := ⟨i, Finset.mem_inter.2 ⟨hi, hir⟩⟩
        have h1 := vb_le_coreTerm I μ hμ N' r q i hi hqa hrne (w i)
          (hwge i r ((mem_supporters_iff I r i).1 hir) (hmesel r hrm hrp))
        refine h1.trans ?_
        unfold coreTerm
        exact mul_le_mul_of_nonneg_left (min_le_min_left _ hle) (hμ q).le
    · exact hviol
  · -- Case B: `p` is not eligible
    have hU : B_MES < costSet I (upperContour I μ pre p) + I.cost p := by
      by_contra h; push Not at h; exact hel ⟨hpp, h⟩
    set U := upperContour I μ pre p with hUdef
    have hUpre : U ⊆ pre := Finset.filter_subset _ _
    have hUval : ∀ q ∈ U, projectValue I μ p ≤ projectValue I μ q :=
      fun q hq => (Finset.mem_filter.1 hq).2
    set π' : Fin n → ℝ := fun i => ∑ q ∈ U ∩ I.approvals i, x i q with hπ'def
    have ha : ∀ i, π' i ≤ π i := by
      intro i
      rw [hπi i, sum_inter_split _ pre U _ hUpre]
      have : 0 ≤ ∑ q ∈ (pre \ U) ∩ I.approvals i, x i q :=
        Finset.sum_nonneg fun q _ => (hx i q).1
      simp only [hπ'def]
      linarith
    have hrest : ∀ i, π i - π' i ≤
        ∑ q ∈ (pre \ U) ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) := by
      intro i
      rw [hπi i, sum_inter_split _ pre U _ hUpre]
      simp only [hπ'def, add_sub_cancel_left]
      apply Finset.sum_le_sum
      intro q _
      rw [← mu_div_projectValue I μ hμ q]
      exact (hx i q).2.trans
        (div_le_div_of_nonneg_left (hμ q).le (projectValue_pos I μ hμ q) (le_max_left _ _))
    have hrestsum : ∑ i, (π i - π' i) ≤ costSet I pre - costSet I U := by
      calc ∑ i, (π i - π' i) ≤ ∑ i, ∑ q ∈ (pre \ U) ∩ I.approvals i,
            I.cost q / ((supporters I q).card : ℝ) := Finset.sum_le_sum fun i _ => hrest i
        _ = costSet I (pre \ U) := equal_split_total I _
        _ = costSet I pre - costSet I U := by
            have := Finset.sum_sdiff (f := I.cost) hUpre
            unfold costSet; linarith
    have hkp : (0 : ℝ) < ((N' ∩ supporters I p).card : ℝ) := by exact_mod_cast hne.card_pos
    have he : ∀ i ∈ N' ∩ supporters I p,
        I.cost p / ((N' ∩ supporters I p).card : ℝ) ≤ b i + π i - π' i := by
      intro i hi
      have hiN : i ∈ N' := (Finset.mem_inter.1 hi).1
      have hia : p ∈ I.approvals i := (mem_supporters_iff I p i).1 (Finset.mem_inter.1 hi).2
      have h1 : π' i ≤ ∑ q ∈ U ∩ I.approvals i, coreTerm I μ N' p q := by
        apply Finset.sum_le_sum
        intro q hq
        have hv := hUval q (Finset.mem_inter.1 hq).1
        have := vb_le_coreTerm I μ hμ N' p q i hiN (Finset.mem_inter.1 hq).2 hne
          (projectValue I μ p) le_rfl
        rw [max_eq_left hv] at this
        refine le_trans (hx i q).2 (le_trans ?_ this)
        exact div_le_div_of_nonneg_left (hμ q).le (projectValue_pos I μ hμ q) (le_max_left _ _)
      have h2 : ∑ q ∈ insert p (U ∩ I.approvals i), coreTerm I μ N' p q ≤
          ∑ q ∈ insert p mesOut ∩ I.approvals i, coreTerm I μ N' p q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, hia⟩
          · rw [Finset.mem_inter] at hx ⊢
            exact ⟨Finset.mem_insert_of_mem (hprepost (hUpre hx.1)), hx.2⟩
        · intro x _ _; exact htn x
      rw [Finset.sum_insert (fun h => hpp (hUpre (Finset.mem_inter.1 h).1))] at h2
      have hval : coreTerm I μ N' p p = I.cost p / ((N' ∩ supporters I p).card : ℝ) := by
        unfold coreTerm; rw [min_self]
        have := hμ p
        field_simp
      rw [hval] at h2
      have h3 := hviol i hiN
      have h4 := hL.1 i
      linarith
    have hsumN : I.cost p ≤ ∑ i ∈ N' ∩ supporters I p, (b i + π i - π' i) := by
      calc I.cost p = ∑ _i ∈ N' ∩ supporters I p,
            I.cost p / ((N' ∩ supporters I p).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; field_simp
        _ ≤ _ := Finset.sum_le_sum he
    have hsumall : ∑ i ∈ N' ∩ supporters I p, (b i + π i - π' i) ≤
        ∑ i, (b i + π i - π' i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _; linarith [hbnn i, ha i]
    have hall : ∑ i, (b i + π i - π' i) = α * I.budget + ∑ i, (π i - π' i) := by
      rw [← hbsum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
