-- Prove2me | solution 1 for MixedPB.corollary_1_multiwinner_guarantees
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:00:41.106862+00:00
-- url     : https://prove2.me/submissions/2b805d6d-0a90-4e0b-8681-4cc3765029ce

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB

open scoped BigOperators

section CoreLemmas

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
theorem core_mes (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (pre : Finset P)
    (b π : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (Pstar : Finset P)
    (hmes : IsMESOutcome I μ pre b Pstar)
    (p : P) (hp : p ∉ Pstar) (N' : Finset (Fin n)) (hne : (N' ∩ supporters I p).Nonempty)
    (A : ℝ) (hA : ∀ i ∈ N', A ≤ π i + b i)
    (hπ : ∀ i ∈ N', π i ≤ ∑ q ∈ pre ∩ I.approvals i, coreTerm I μ N' p q)
    (hviol : ∀ i ∈ N', ∑ q ∈ insert p Pstar ∩ I.approvals i, coreTerm I μ N' p q ≤ A) :
    False := by
  obtain ⟨u, hrun, hterm, hchosen⟩ := hmes
  have htn := coreTerm_nonneg I μ hμ N' p
  -- lower bound on remaining budgets under the invariant
  have lower : ∀ s : MESState n P, pre ⊆ s.chosen → s.chosen ⊆ Pstar →
      (∀ i ∈ N', b i - s.remaining i ≤
        ∑ q ∈ (s.chosen \ pre) ∩ I.approvals i, coreTerm I μ N' p q) →
      ∀ j ∈ N', ∀ r, r ∈ insert p Pstar → r ∈ I.approvals j → r ∉ s.chosen →
        coreTerm I μ N' p r ≤ s.remaining j := by
    intro s hpre hsub hinv j hj r hr hrj hrc
    have h1 := hinv j hj
    have h2 := hA j hj
    have h3 := hπ j hj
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
        have := lower s hpre hsub hinv j hjN p (Finset.mem_insert_self _ _) hjp hpc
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
            have := lower s hpre hsub hinv j hjN q (Finset.mem_insert_of_mem hqP) hjq hqs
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
            have := lower s hpre hsub hinv j hjN p (Finset.mem_insert_self _ _) hjp hpc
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

end CoreLemmas

end MixedPB

namespace MixedPB

section CostTermLemmas

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem mem_supporters_iff (I : Instance n P) (p : P) (i : Fin n) :
    i ∈ supporters I p ↔ p ∈ I.approvals i := by
  simp [supporters]

theorem coreTerm_cost (I : Instance n P) (N' : Finset (Fin n)) (p q : P)
    (hNp : N' ⊆ supporters I p) (hq : (N' ∩ supporters I q).Nonempty) :
    coreTerm I I.cost N' p q = I.cost q / (N'.card : ℝ) := by
  unfold coreTerm
  have hNp' : N' ∩ supporters I p = N' := Finset.inter_eq_left.2 hNp
  rw [hNp']
  have hkq : (0 : ℝ) < ((N' ∩ supporters I q).card : ℝ) := by exact_mod_cast hq.card_pos
  have hkN : ((N' ∩ supporters I q).card : ℝ) ≤ (N'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hcq := I.cost_pos q
  have hcp := I.cost_pos p
  have e1 : I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q) =
      1 / ((N' ∩ supporters I q).card : ℝ) := by field_simp
  have e2 : I.cost p / ((N'.card : ℝ) * I.cost p) = 1 / (N'.card : ℝ) := by field_simp
  rw [e1, e2, min_eq_right (one_div_le_one_div_of_le hkq hkN)]
  ring

theorem sum_coreTerm_cost (I : Instance n P) (N' : Finset (Fin n)) (p : P) (S : Finset P)
    (i : Fin n) (hi : i ∈ N') (hNp : N' ⊆ supporters I p) (hpS : p ∉ S) :
    ∑ q ∈ insert p S ∩ I.approvals i, coreTerm I I.cost N' p q =
      (costSatisfaction I i S + I.cost p) / (N'.card : ℝ) := by
  have hpa : p ∈ I.approvals i := (mem_supporters_iff I p i).1 (hNp hi)
  have hterm : ∀ q ∈ insert p S ∩ I.approvals i,
      coreTerm I I.cost N' p q = I.cost q / (N'.card : ℝ) := by
    intro q hq
    apply coreTerm_cost I N' p q hNp
    exact ⟨i, Finset.mem_inter.2 ⟨hi, (mem_supporters_iff I q i).2 (Finset.mem_inter.1 hq).2⟩⟩
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.insert_inter_of_mem hpa,
    Finset.sum_insert (fun h => hpS (Finset.mem_inter.1 h).1)]
  unfold costSatisfaction costSet
  ring

theorem costSatisfaction_mono (I : Instance n P) (i : Fin n) {S T : Finset P} (h : S ⊆ T) :
    costSatisfaction I i S ≤ costSatisfaction I i T := by
  unfold costSatisfaction costSet
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter_right h)
  intro x _ _; exact (I.cost_pos x).le

end CostTermLemmas

end MixedPB

namespace MixedPB

section MixedLemmas

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem mixed_run_props (I : Instance n P) {rs : List (VotingRule n P)} {bs : List ℝ}
    {S T : Finset P} (h : MixedRun I rs bs S T) (hrules : ∀ R ∈ rs, IsVotingRule R)
    (hbds : ∀ B ∈ bs, 0 < B ∧ B ≤ I.budget) (hpw : bs.Pairwise (· ≤ ·))
    (hhead : ∀ B, bs.head? = some B → costSet I S ≤ B) :
    S ⊆ T ∧ ∀ B', (∀ x ∈ bs, x ≤ B') → costSet I S ≤ B' → costSet I T ≤ B' := by
  induction h with
  | nil S => exact ⟨subset_rfl, fun B' _ h => h⟩
  | cons R B rs bs S T U hstep hrest ih =>
    have hR : IsVotingRule R := hrules R (List.mem_cons_self ..)
    have hB := hbds B (List.mem_cons_self ..)
    have hSB : costSet I S ≤ B := hhead B rfl
    have hadm : AdmissibleRuleInput I B S := ⟨hB.1, hB.2, hSB⟩
    obtain ⟨hST, hTB⟩ := hR I B S hadm
    rw [← hstep] at hST hTB
    have hpw' := List.pairwise_cons.1 hpw
    have ih' := ih (fun R' h => hrules R' (List.mem_cons_of_mem _ h))
      (fun B' h => hbds B' (List.mem_cons_of_mem _ h)) hpw'.2
      (fun B' hB' => hTB.trans (hpw'.1 B' (List.mem_of_mem_head? hB')))
    refine ⟨hST.trans ih'.1, fun B' hB' _ => ?_⟩
    exact ih'.2 B' (fun x hx => hB' x (List.mem_cons_of_mem _ hx))
      (hTB.trans (hB' B (List.mem_cons_self ..)))

/-- In a mixed execution, the output of any stage is contained in the final outcome, and the
stage input is admissible. -/
theorem mixed_stage_props (I : Instance n P) {rules : List (VotingRule n P)} {budgets : List ℝ}
    {initial final : Finset P} {R : VotingRule n P} {B : ℝ} {pre post : Finset P}
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B pre post) :
    pre ⊆ post ∧ post ⊆ final ∧ AdmissibleRuleInput I B pre := by
  obtain ⟨_, ⟨_, hbds, hpw⟩, hrules, hhead, _⟩ := hmix
  obtain ⟨rs₁, rs₂, bs₁, bs₂, hrules_eq, hb_eq, hrun1, hpost, hrun2⟩ := hstage
  subst hrules_eq hb_eq
  have hpw' := List.pairwise_append.1 hpw
  have hB := hbds B (List.mem_append_right _ (List.mem_cons_self ..))
  -- prefix
  have h1 := mixed_run_props I hrun1 (fun R' h => hrules R' (List.mem_append_left _ h))
    (fun B' h => hbds B' (List.mem_append_left _ h)) hpw'.1
    (fun B' hB' => hhead B' (by
      cases bs₁ with
      | nil => simp at hB'
      | cons x xs => simpa using hB'))
  have hinit : costSet I initial ≤ B := by
    cases bs₁ with
    | nil => exact hhead B (by simp)
    | cons x xs =>
      exact (hhead x (by simp)).trans (hpw'.2.2 x (List.mem_cons_self ..) B (List.mem_cons_self ..))
  have hpreB : costSet I pre ≤ B :=
    h1.2 B (fun x hx => hpw'.2.2 x hx B (List.mem_cons_self ..)) hinit
  have hadm : AdmissibleRuleInput I B pre := ⟨hB.1, hB.2, hpreB⟩
  have hR : IsVotingRule R := hrules R (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨hpp, hpB⟩ := hR I B pre hadm
  rw [← hpost] at hpp hpB
  have hpw2 := List.pairwise_cons.1 hpw'.2.1
  have h2 := mixed_run_props I hrun2
    (fun R' h => hrules R' (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
    (fun B' h => hbds B' (List.mem_append_right _ (List.mem_cons_of_mem _ h))) hpw2.2
    (fun B' hB' => hpB.trans (hpw2.1 B' (List.mem_of_mem_head? hB')))
  exact ⟨hpp, h2.1, hadm⟩

end MixedLemmas

end MixedPB

namespace MixedPB

theorem theorem_1_null_ejr_plus'
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hnull : IsNullPayment π)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I α final := by
  obtain ⟨_, hpost, _⟩ := mixed_stage_props I hmix hstage
  obtain ⟨hα, _, ⟨hbprof, L, hL, hLmax⟩⟩ := hprofile
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hLge : α * I.budget / n ≤ L := by
    apply hLmax (fun _ => α * I.budget / n) (α * I.budget / n)
    · refine ⟨fun _ => by positivity, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · refine ⟨fun i => by simp [hnull i], ⟨⟨0, I.n_pos⟩, by simp [hnull ⟨0, I.n_pos⟩]⟩⟩
  intro N' hN' p hp
  by_contra hcon
  push_neg at hcon
  have hpc : p ∈ commonApproved I N' := (Finset.mem_sdiff.1 hp).1
  have hpf : p ∉ final := (Finset.mem_sdiff.1 hp).2
  have hpm : p ∉ mesOut := fun h => hpf (hpost h)
  have hNsub : N' ⊆ supporters I p := by
    intro i hi
    rw [mem_supporters_iff]
    simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at hpc
    exact hpc i hi
  have hNe : (N' ∩ supporters I p).Nonempty := by
    rw [Finset.inter_eq_left.2 hNsub]; exact hN'
  have hcard : (0 : ℝ) < (N'.card : ℝ) := by exact_mod_cast hN'.card_pos
  apply core_mes I I.cost I.cost_pos pre b π hbprof.1 mesOut hmes p hpm N' hNe
    (α * I.budget / n)
  · intro i _; rw [hnull i, zero_add]
    have := hL.1 i; rw [hnull i, zero_add] at this; linarith
  · intro i _; rw [hnull i]
    exact Finset.sum_nonneg (fun q _ => coreTerm_nonneg I I.cost I.cost_pos N' p q)
  · intro i hi
    rw [sum_coreTerm_cost I N' p mesOut i hi hNsub hpm, div_le_iff₀ hcard]
    have h1 := hcon i hi
    have h2 := costSatisfaction_mono I i hpost
    have : α * I.budget / n * N'.card = α * N'.card * I.budget / n := by ring
    linarith

end MixedPB

namespace MixedPB

section T5Lemmas

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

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

/-- Paying `μ(q)/max(v(q), w)` with `w ≥ v(p)` respects the Strong-EJR+ cap. -/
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

theorem theorem_5_core
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hvalue : IsValueBasedPayment I G.μ B_MES pre π vstar)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αV final := by
  obtain ⟨hprepost, hpost, _⟩ := mixed_stage_props I hmix hstage
  obtain ⟨_, ⟨hπnn, hπsum⟩, ⟨⟨hbnn, hbsum⟩, _⟩⟩ := hprofile
  obtain ⟨hμpos, hthr, hπeq⟩ := hvalue
  obtain ⟨L, hL, hαV⟩ := hmin
  set μ := G.μ with hμdef
  have hμ : ∀ q, 0 < μ q := hμpos
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hA : αV * I.budget / n = L := by rw [hαV]; field_simp
  intro p hpf N' hne
  by_contra hcon
  push_neg at hcon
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
  have hπi : ∀ i, π i = ∑ q ∈ pre ∩ I.approvals i, μ q / max (projectValue I μ q) vstar := by
    intro i; rw [hπeq]; rfl
  by_cases hcase : projectValue I μ p ≤ vstar
  · -- Case 1
    apply core_mes I μ hμ pre b π hbnn mesOut hmes p hpm N' hne L
    · intro i _; exact hL.1 i
    · intro i hi
      rw [hπi i]
      apply Finset.sum_le_sum
      intro q hq
      exact vb_le_coreTerm I μ hμ N' p q i hi (Finset.mem_inter.1 hq).2 hne vstar hcase
    · exact hviol
  · -- Case 2
    push_neg at hcase
    have hnotelig : ¬ ThresholdEligible I μ B_MES pre p := by
      intro hel
      rcases hthr with ⟨hno, _⟩ | ⟨_, hall⟩
      · exact hno ⟨p, hel⟩
      · exact absurd (hall p hel) (not_le.2 hcase)
    have hU : B_MES < costSet I (upperContour I μ pre p) + I.cost p := by
      by_contra h; push_neg at h; exact hnotelig ⟨hpp, h⟩
    set U := upperContour I μ pre p with hUdef
    have hUpre : U ⊆ pre := Finset.filter_subset _ _
    set π' : Fin n → ℝ := fun i => ∑ q ∈ U ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ)
      with hπ'def
    have hUval : ∀ q ∈ U, projectValue I μ p ≤ projectValue I μ q := by
      intro q hq; exact (Finset.mem_filter.1 hq).2
    -- (a) π' ≤ π
    have ha : ∀ i, π' i ≤ π i := by
      intro i
      rw [hπi i]
      calc π' i = ∑ q ∈ U ∩ I.approvals i, μ q / max (projectValue I μ q) vstar := by
            apply Finset.sum_congr rfl
            intro q hq
            have hv := hUval q (Finset.mem_inter.1 hq).1
            rw [max_eq_left (by linarith), mu_div_projectValue I μ hμ q]
        _ ≤ ∑ q ∈ pre ∩ I.approvals i, μ q / max (projectValue I μ q) vstar := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.inter_subset_inter_right hUpre)
            intro q _ _
            exact div_nonneg (hμ q).le
              ((projectValue_pos I μ hμ q).le.trans (le_max_left _ _))
    -- (b) ∑ π' = c(U)
    have hb' : ∑ i, π' i = costSet I U := by
      simp only [hπ'def]
      have : ∀ i, ∑ q ∈ U ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) =
          ∑ q ∈ U, if i ∈ supporters I q then I.cost q / ((supporters I q).card : ℝ) else 0 := by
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
    -- (e) for i ∈ N' ∩ N_p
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
        rwa [max_eq_left hv, mu_div_projectValue I μ hμ q] at this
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
    have hall : ∑ i, (b i + π i - π' i) = α * I.budget + ∑ i, π i - costSet I U := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hbsum, hb']
    have hαB : α * I.budget = B_MES - costSet I pre := by
      rw [hshare]; field_simp
    linarith

end T5Lemmas

end MixedPB

namespace MixedPB

theorem strong_to_ejrplus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (αV : ℝ) (final : Finset P)
    (h : StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ αV final) : EJRPlus I αV final := by
  intro N' hN' p hp
  have hpc : p ∈ commonApproved I N' := (Finset.mem_sdiff.1 hp).1
  have hpf : p ∉ final := (Finset.mem_sdiff.1 hp).2
  have hNsub : N' ⊆ supporters I p := by
    intro i hi
    rw [mem_supporters_iff]
    simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at hpc
    exact hpc i hi
  have hNe : (N' ∩ supporters I p).Nonempty := by
    rw [Finset.inter_eq_left.2 hNsub]; exact hN'
  obtain ⟨i, hi, hlt⟩ := h p hpf N' hNe
  refine ⟨i, hi, ?_⟩
  have hsum : ∑ q ∈ insert p final ∩ I.approvals i,
      strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q =
      (costSatisfaction I i final + I.cost p) / (N'.card : ℝ) :=
    sum_coreTerm_cost I N' p final i hi hNsub hpf
  rw [hsum] at hlt
  have hcard : (0 : ℝ) < (N'.card : ℝ) := by exact_mod_cast hN'.card_pos
  rw [lt_div_iff₀ hcard] at hlt
  have : αV * I.budget / n * N'.card = αV * N'.card * I.budget / n := by ring
  linarith

end MixedPB

namespace MixedPB

namespace MSCor1

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem costSet_unit (I : Instance n P) (h1 : ∀ p, I.cost p = 1) (S : Finset P) :
    costSet I S = (S.card : ℝ) := by
  simp [costSet, h1]

theorem ejrplus_to_mw (I : Instance n P) (hmw : IsMultiwinnerInstance I) (α : ℝ)
    (final : Finset P) (h : EJRPlus I α final) : MultiwinnerEJRPlus I α final := by
  intro N' hN' p hp
  obtain ⟨i, hi, hlt⟩ := h N' hN' p hp
  refine ⟨i, hi, ?_⟩
  have hsat : costSatisfaction I i final = ((final ∩ I.approvals i).card : ℝ) :=
    costSet_unit I hmw.1 _
  rw [hsat, hmw.1 p] at hlt
  rw [hsat]
  have h2 : Int.floor (α * (N'.card : ℝ) * I.budget / (n : ℝ)) <
      (((final ∩ I.approvals i).card : ℤ)) + 1 := by
    rw [Int.floor_lt]; push_cast; linarith
  have h3 : Int.floor (α * (N'.card : ℝ) * I.budget / (n : ℝ)) ≤
      (((final ∩ I.approvals i).card : ℤ)) := by omega
  exact_mod_cast h3

/-- In a multiwinner instance, every project chosen by Greedy has at least the support of
every unchosen project. -/
theorem greedy_top (I : Instance n P) (h1 : ∀ p, I.cost p = 1) (B : ℝ) {v : GreedyVariant}
    {S T : Finset P} (h : GreedyRun I B v S T) :
    (∀ g ∈ S, ∀ u, u ∉ S → (supporters I u).card ≤ (supporters I g).card) →
    ∀ g ∈ T, ∀ u, u ∉ T → (supporters I u).card ≤ (supporters I g).card := by
  induction h with
  | stop S _ => exact id
  | stop_early S p _ _ _ => exact id
  | step_standard S T p _ hmax _ ih =>
    intro hinv
    apply ih
    intro g hg u hu
    have hu' : u ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 hg with rfl | hg'
    · exact hmax.2 u ⟨hu', by rw [h1 u, ← h1 g]; exact hmax.1.2⟩
    · exact hinv g hg' u hu'
  | step_early S T p _ hmax _ _ ih =>
    intro hinv
    apply ih
    intro g hg u hu
    have hu' : u ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 hg with rfl | hg'
    · exact hmax.2 u hu'
    · exact hinv g hg' u hu'

theorem projectValue_unit (I : Instance n P) (h1 : ∀ p, I.cost p = 1) (p : P) :
    projectValue I I.cost p = (supporters I p).card := by
  simp [projectValue, h1]

/-- After a multiwinner Greedy stage, Equal-Split is a Value-Based payment. -/
theorem equalSplit_valueBased (I : Instance n P) (h1 : ∀ p, I.cost p = 1) (B_MES : ℝ)
    (pre : Finset P) (π : Fin n → ℝ)
    (htop : ∀ g ∈ pre, ∀ u, u ∉ pre → (supporters I u).card ≤ (supporters I g).card)
    (hequal : IsEqualSplitPayment I pre π) :
    ∃ vstar, IsValueBasedPayment I I.cost B_MES pre π vstar := by
  classical
  set E := Finset.univ.filter (fun q => ThresholdEligible I I.cost B_MES pre q) with hE
  have key : ∀ vstar, (∀ g ∈ pre, vstar ≤ projectValue I I.cost g) →
      IsThresholdValue I I.cost B_MES pre vstar →
      IsValueBasedPayment I I.cost B_MES pre π vstar := by
    intro vstar hle hthr
    refine ⟨I.cost_pos, hthr, ?_⟩
    rw [hequal]
    funext i
    unfold equalSplitPayment valueBasedPayment
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg' := (Finset.mem_inter.1 hg).1
    rw [max_eq_left (hle g hg'), projectValue_unit I h1]
  by_cases hne : E.Nonempty
  · obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image E (projectValue I I.cost) hne
    have hq' : ThresholdEligible I I.cost B_MES pre q := (Finset.mem_filter.1 hq).2
    refine ⟨projectValue I I.cost q, key _ ?_ ?_⟩
    · intro g hg
      rw [projectValue_unit I h1, projectValue_unit I h1]
      exact_mod_cast htop g hg q hq'.1
    · right
      exact ⟨⟨q, hq', rfl⟩, fun r hr => hqmax r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)⟩
  · refine ⟨0, key 0 ?_ ?_⟩
    · intro g _
      rw [projectValue_unit I h1]; exact Nat.cast_nonneg _
    · left
      refine ⟨?_, rfl⟩
      rintro ⟨q, hq⟩
      exact hne ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩⟩

end MSCor1

end MixedPB

open MixedPB in
theorem solution :
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P) (B_MES α : ℝ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      IsMultiwinnerInstance I → IntegerBudgets budgets →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R B_MES pre mesOut →
      AvailableShare I B_MES pre α → IsPreallocationProfile I pre α π b →
      IsNullPayment π → IsCostMESOutcome I pre b mesOut →
      MultiwinnerEJRPlus I α final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P) (B_MES α αV vstar : ℝ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      IsMultiwinnerInstance I → IntegerBudgets budgets →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R B_MES pre mesOut →
      AvailableShare I B_MES pre α → IsPreallocationProfile I pre α π b →
      IsValueBasedPayment I I.cost B_MES pre π vstar →
      IsMinimumVoterBudgetShare I π b αV → α ≤ αV →
      IsCostMESOutcome I pre b mesOut → MultiwinnerEJRPlus I αV final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (GreedyR MESR : VotingRule n P)
      (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
      (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ),
      IsMultiwinnerInstance I → IntegerBudgets (B_G :: B_MES :: laterBudgets) →
      IsMixedExecution I (GreedyR :: MESR :: later) (B_G :: B_MES :: laterBudgets) ∅ final →
      GreedyR I B_G ∅ = pre → IsGreedyOutcome I .standard B_G ∅ pre →
      MESR I B_MES pre = mesOut → IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre ((B_MES - costSet I pre) / I.budget) π b →
      IsMinimumVoterBudgetShare I π b αE → IsCostMESOutcome I pre b mesOut →
      MultiwinnerEJRPlus I αE final) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n P _ _ I rules budgets initial final R B_MES α pre mesOut π b hmw _ hmix hstage hshare
      hprofile hnull hmes
    exact MSCor1.ejrplus_to_mw I hmw α final
      (theorem_1_null_ejr_plus' I rules budgets initial final R B_MES α pre mesOut π b
        hmix hstage hshare hprofile hnull hmes)
  · intro n P _ _ I rules budgets initial final R B_MES α αV vstar pre mesOut π b hmw _ hmix
      hstage hshare hprofile hvalue hmin _ hmes
    exact MSCor1.ejrplus_to_mw I hmw αV final
      (strong_to_ejrplus I αV final
        (theorem_5_core I ⟨I.cost, I.cost_pos⟩ rules budgets initial final R B_MES α αV vstar
          pre mesOut π b hmix hstage hshare hprofile hvalue hmin hmes))
  · intro n P _ _ I GreedyR MESR later B_G B_MES laterBudgets pre mesOut final π b αE hmw _ hmix
      hgreedyRule hgreedy hmesRule hequal hprofile hmin hmes
    have hrun := hmix.2.2.2.2
    have hstage : HasStage I (GreedyR :: MESR :: later) (B_G :: B_MES :: laterBudgets) ∅ final
        MESR B_MES pre mesOut := by
      cases hrun with
      | cons _ _ _ _ _ T U hstep hrest =>
        cases hrest with
        | cons _ _ _ _ _ T2 U2 hstep2 hrest2 =>
          refine ⟨[GreedyR], later, [B_G], laterBudgets, rfl, rfl, ?_, ?_, ?_⟩
          · exact MixedRun.cons _ _ _ _ _ _ _ hgreedyRule.symm (MixedRun.nil _)
          · exact hmesRule.symm
          · have hT : T = pre := hstep.trans hgreedyRule
            have hT2 : T2 = mesOut := by rw [hstep2, hT, hmesRule]
            rw [← hT2]; exact hrest2
    have htop := MSCor1.greedy_top I hmw.1 B_G hgreedy (fun g hg => absurd hg (Finset.notMem_empty g))
    obtain ⟨vstar, hvalue⟩ := MSCor1.equalSplit_valueBased I hmw.1 B_MES pre π htop hequal
    exact MSCor1.ejrplus_to_mw I hmw αE final
      (strong_to_ejrplus I αE final
        (theorem_5_core I ⟨I.cost, I.cost_pos⟩ (GreedyR :: MESR :: later)
          (B_G :: B_MES :: laterBudgets) ∅ final MESR B_MES ((B_MES - costSet I pre) / I.budget)
          αE vstar pre mesOut π b hmix hstage rfl hprofile hvalue hmin hmes))
