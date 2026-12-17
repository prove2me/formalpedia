-- Prove2me | solution 1 for CertRandQROM.lemma_4_3_reprogramming
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:24:59.522774+00:00
-- url     : https://prove2.me/submissions/ba4e3007-7253-4ba1-b3be-95af95ee49ba

import Mathlib
import Definitions.hex_af.hex_3a.Def_CertRandQROM_queryNorm
import Definitions.hex_bb.hex_5e.Def_CertRandQROM_flipOn

set_option linter.unusedSectionVars false

open CertRandQROM

section helpers
variable {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

private lemma phase_apply' (h : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) (p : U × W) :
    phaseOracle h ψ p = (if h p.1 then -1 else 1) * ψ p := rfl

private lemma phase_sub' (h : U → Bool) (ψ φ : EuclideanSpace ℂ (U × W)) :
    phaseOracle h ψ - phaseOracle h φ = phaseOracle h (ψ - φ) := by
  ext p
  simp only [PiLp.sub_apply, phase_apply']
  ring

private lemma norm_phase' (h : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) :
    ‖phaseOracle h ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [phase_apply', norm_mul]
  split_ifs <;> simp

private lemma sqrt_sum_le_sum_sqrt' {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  calc Real.sqrt (∑ i ∈ s, f i) = Real.sqrt (∑ i ∈ s, (Real.sqrt (f i)) ^ 2) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [Real.sq_sqrt (hf i hi)]
    _ ≤ Real.sqrt ((∑ i ∈ s, Real.sqrt (f i)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => Real.sqrt_nonneg _))
    _ = ∑ i ∈ s, Real.sqrt (f i) :=
        Real.sqrt_sq (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _))

private lemma norm_phase_diff' (h h' : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) :
    ‖phaseOracle h ψ - phaseOracle h' ψ‖ ≤
      2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u),
        Real.sqrt (∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
  set D := Finset.univ.filter (fun u => h u ≠ h' u) with hD
  have hsq : ‖phaseOracle h ψ - phaseOracle h' ψ‖ ^ 2 =
      4 * ∑ u ∈ D, ∑ a : W, ‖ψ (u, a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => h u ≠ h' u)]
    have h0 : ∑ u ∈ Finset.univ.filter (fun u => ¬ (h u ≠ h' u)),
        ∑ a : W, ‖(phaseOracle h ψ - phaseOracle h' ψ) (u, a)‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      apply Finset.sum_eq_zero
      intro a _
      simp [phase_apply', hu]
    rw [h0, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have e : (phaseOracle h ψ - phaseOracle h' ψ) (u, a) =
        ((if h u then -1 else 1) - (if h' u then -1 else 1)) * ψ (u, a) := by
      simp only [PiLp.sub_apply, phase_apply']
      ring
    rw [e, norm_mul, mul_pow]
    congr 1
    cases hh : h u <;> cases hh' : h' u <;> simp_all <;> norm_num
  have hS : ∀ u ∈ D, 0 ≤ ∑ a : W, ‖ψ (u, a)‖ ^ 2 :=
    fun u _ => Finset.sum_nonneg (fun a _ => by positivity)
  calc ‖phaseOracle h ψ - phaseOracle h' ψ‖
      = Real.sqrt (‖phaseOracle h ψ - phaseOracle h' ψ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = 2 * Real.sqrt (∑ u ∈ D, ∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
        rw [hsq, Real.sqrt_mul (by norm_num)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ 2 * ∑ u ∈ D, Real.sqrt (∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
        gcongr
        exact sqrt_sum_le_sum_sqrt' D _ hS

end helpers


private theorem swapping_lemma {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h h' : U → Bool) (j : ℕ)
    (hj : j ≤ Q) :
    ‖A.state h j - A.state h' j‖ ≤
      2 * ∑ j' ∈ Finset.range j,
        ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
  induction j with
  | zero => simp [QueryAlg.state]
  | succ k ih =>
    have hk : k < Q := hj
    have ih' := ih (le_of_lt hk)
    have e1 : A.state h (k + 1) = A.unitary ⟨k, hk⟩ (phaseOracle h (A.state h k)) := by
      simp [QueryAlg.state, hk]
    have e2 : A.state h' (k + 1) = A.unitary ⟨k, hk⟩ (phaseOracle h' (A.state h' k)) := by
      simp [QueryAlg.state, hk]
    rw [e1, e2, ← map_sub, LinearIsometryEquiv.norm_map]
    have hstep : ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h k)‖ ≤
        2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h k u := by
      have := norm_phase_diff' h h' (A.state h k)
      simpa [queryNorm] using this
    have hiso : ‖phaseOracle h' (A.state h k) - phaseOracle h' (A.state h' k)‖ =
        ‖A.state h k - A.state h' k‖ := by
      rw [phase_sub', norm_phase']
    calc ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h' k)‖
        ≤ ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h k)‖ +
          ‖phaseOracle h' (A.state h k) - phaseOracle h' (A.state h' k)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h k u +
          2 * ∑ j' ∈ Finset.range k,
            ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
          rw [hiso]
          exact add_le_add hstep ih'
      _ = 2 * ∑ j' ∈ Finset.range (k + 1),
            ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
          rw [Finset.sum_range_succ]
          ring


private lemma qn_eq_norm {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (j : ℕ) (u : U) :
    queryNorm A h j u = ‖(WithLp.toLp 2 (fun a : W => A.state h j (u, a)) : EuclideanSpace ℂ W)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private lemma restrict_le {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (ψ φ : EuclideanSpace ℂ (U × W)) (u : U) :
    ‖(WithLp.toLp 2 (fun a : W => ψ (u, a)) : EuclideanSpace ℂ W) -
      (WithLp.toLp 2 (fun a : W => φ (u, a)) : EuclideanSpace ℂ W)‖ ≤ ‖ψ - φ‖ := by
  have hsq : ‖(WithLp.toLp 2 (fun a : W => ψ (u, a)) : EuclideanSpace ℂ W) -
      (WithLp.toLp 2 (fun a : W => φ (u, a)) : EuclideanSpace ℂ W)‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have e : ∀ a : W, ‖((WithLp.toLp 2 (fun a : W => ψ (u, a)) : EuclideanSpace ℂ W) -
        (WithLp.toLp 2 (fun a : W => φ (u, a)) : EuclideanSpace ℂ W)) a‖ ^ 2 =
        ‖(ψ - φ) (u, a)‖ ^ 2 := fun a => rfl
    simp only [e]
    exact Finset.single_le_sum (f := fun x => ∑ a : W, ‖(ψ - φ) (x, a)‖ ^ 2)
      (fun x _ => Finset.sum_nonneg (fun a _ => by positivity)) (Finset.mem_univ u)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

private theorem local_stability {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h h' : U → Bool) (j : ℕ)
    (hj : j < Q) (u : U) :
    |queryNorm A h j u - queryNorm A h' j u| ≤
      2 * ∑ j' ∈ Finset.range j,
        ∑ u' ∈ Finset.univ.filter (fun u' => h u' ≠ h' u'), queryNorm A h j' u' := by
  rw [qn_eq_norm A h j u, qn_eq_norm A h' j u]
  calc _ ≤ _ := abs_norm_sub_norm_le _ _
    _ ≤ ‖A.state h j - A.state h' j‖ := restrict_le _ _ u
    _ ≤ _ := swapping_lemma A h h' j (le_of_lt hj)



section main
variable {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [Fintype O]
  {Q : ℕ}

private lemma tqn_nonneg (A : QueryAlg U W O Q) (g : U → Bool) (u : U) :
    0 ≤ totalQueryNorm A g u :=
  Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

/-- Equation (2) in the general form: the oracles `g, g'` differ on the filtered set. -/
private lemma eq2_gen (A : QueryAlg U W O Q) (g g' : U → Bool) (u : U) :
    |totalQueryNorm A g u - totalQueryNorm A g' u| ≤
      2 * (Q : ℝ) * ∑ u' ∈ Finset.univ.filter (fun u' => g u' ≠ g' u'),
        totalQueryNorm A g u' := by
  unfold totalQueryNorm
  rw [← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range Q, (queryNorm A g j u - queryNorm A g' j u)|
      ≤ ∑ j ∈ Finset.range Q, |queryNorm A g j u - queryNorm A g' j u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range Q, 2 * ∑ u' ∈ Finset.univ.filter (fun u' => g u' ≠ g' u'),
          ∑ j' ∈ Finset.range Q, queryNorm A g j' u' := by
        apply Finset.sum_le_sum
        intro j hj
        have hjQ : j < Q := Finset.mem_range.1 hj
        have hloc := local_stability A g g' j hjQ u
        refine hloc.trans ?_
        gcongr 2 * ?_
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro u' _
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (le_of_lt hjQ))
        intro i _ _
        exact Real.sqrt_nonneg _
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Equation (2) with the difference set enlarged to any superset `S`. -/
private lemma eq2_sub (A : QueryAlg U W O Q) (g g' : U → Bool) (S : Finset U)
    (hS : ∀ u', g u' ≠ g' u' → u' ∈ S) (u : U) :
    |totalQueryNorm A g u - totalQueryNorm A g' u| ≤
      2 * (Q : ℝ) * ∑ u' ∈ S, totalQueryNorm A g u' := by
  refine (eq2_gen A g g' u).trans ?_
  have hQ : (0 : ℝ) ≤ 2 * Q := by positivity
  apply mul_le_mul_of_nonneg_left _ hQ
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u' hu'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    exact hS u' hu'
  · intro i _ _
    exact tqn_nonneg A g i

/-- Base case: every reprogramming on a subset of `M` leaves an input of `M` with total
query norm at least `β / (4 Q |M|)`. -/
private lemma base_claim (A : QueryAlg U W O Q) (h : U → Bool) (β : ℝ) (hβ : 0 < β)
    (M : Finset U) (hM : M.Nonempty) (hMβ : ∀ u ∈ M, β ≤ totalQueryNorm A h u)
    (hQ : 1 ≤ (Q : ℝ)) (X : Finset U) (hX : X ⊆ M) :
    ∃ u ∈ M, β / (4 * (Q : ℝ) * M.card) ≤ totalQueryNorm A (flipOn h X) u := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u₀, hu₀⟩ := hM
  have hm : (1 : ℝ) ≤ M.card := by exact_mod_cast Finset.card_pos.2 ⟨u₀, hu₀⟩
  set c := β / (4 * (Q : ℝ) * M.card) with hc
  have hdiff : ∀ u', flipOn h X u' ≠ h u' → u' ∈ M := by
    intro u' hu'
    by_contra hnot
    apply hu'
    have : u' ∉ X := fun hx => hnot (hX hx)
    simp [flipOn, this]
  have h2 := eq2_sub A (flipOn h X) h M hdiff u₀
  have hsum : ∑ u' ∈ M, totalQueryNorm A (flipOn h X) u' ≤ M.card * c := by
    calc ∑ u' ∈ M, totalQueryNorm A (flipOn h X) u' ≤ ∑ _u' ∈ M, c :=
          Finset.sum_le_sum (fun u' hu' => le_of_lt (hcon u' hu'))
      _ = M.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : 2 * (Q : ℝ) * ∑ u' ∈ M, totalQueryNorm A (flipOn h X) u' ≤
      2 * (Q : ℝ) * (M.card * c) := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hu0 := hcon u₀ hu₀
  have hb := hMβ u₀ hu₀
  have habs : totalQueryNorm A h u₀ - totalQueryNorm A (flipOn h X) u₀ ≤
      |totalQueryNorm A (flipOn h X) u₀ - totalQueryNorm A h u₀| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hc4 : c ≤ β / 4 := by
    rw [hc]
    apply div_le_div_of_nonneg_left hβ.le (by norm_num)
    nlinarith
  have hmc : 2 * (Q : ℝ) * (M.card * c) = β / 2 := by
    rw [hc]
    field_simp
    ring
  linarith

private theorem main_ind (A : QueryAlg U W O Q) (h : U → Bool) (β : ℝ) (hβ : 0 < β)
    (hQ : 1 ≤ (Q : ℝ)) : ∀ k : ℕ, ∀ M : Finset U, M.Nonempty →
    (∀ u ∈ M, β ≤ totalQueryNorm A h u) → 1 + k.choose 2 ≤ M.card →
    ∃ Ak : Finset U, Ak ⊆ M ∧ Ak.card ≤ k.choose 2 ∧ ∀ X : Finset U, X ⊆ M \ Ak →
      k ≤ (M.filter fun u => β / (8 * (Q : ℝ) * (M.card : ℝ)) ^ 2 ≤
        totalQueryNorm A (flipOn h X) u).card := by
  intro k
  induction k with
  | zero =>
    intro M _ _ _
    exact ⟨∅, Finset.empty_subset _, by simp, fun X _ => Nat.zero_le _⟩
  | succ k ih =>
    intro M hM hMβ hcard
    set τ := β / (8 * (Q : ℝ) * (M.card : ℝ)) ^ 2 with hτ
    by_cases hcase : ∀ X : Finset U, X ⊆ M →
        k + 1 ≤ (M.filter fun u => τ ≤ totalQueryNorm A (flipOn h X) u).card
    · refine ⟨∅, Finset.empty_subset _, by simp, fun X hX => hcase X ?_⟩
      intro x hx
      exact (Finset.mem_sdiff.1 (hX hx)).1
    · push Not at hcase
      obtain ⟨X', hX'M, hX'card⟩ := hcase
      set H' := flipOn h X' with hH'
      set Heavy := M.filter (fun u => τ ≤ totalQueryNorm A H' u) with hHeavy
      set Light := M.filter (fun u => ¬ τ ≤ totalQueryNorm A H' u) with hLight
      have hHeavy_card : Heavy.card ≤ k := by omega
      have hsplit : Heavy.card + Light.card = M.card :=
        Finset.card_filter_add_card_filter_not _
      have hm1 : (1 : ℝ) ≤ M.card := by exact_mod_cast Finset.card_pos.2 hM
      have hqm : (1 : ℝ) ≤ (Q : ℝ) * M.card := by nlinarith
      have hτpos : 0 < τ := by positivity
      -- the base claim at `X'`
      obtain ⟨us, husM, hus⟩ := base_claim A h β hβ M hM hMβ hQ X' hX'M
      have hτ_le : τ ≤ β / (4 * (Q : ℝ) * M.card) := by
        rw [hτ]
        apply div_le_div_of_nonneg_left hβ.le (by positivity)
        nlinarith
      have husH : us ∈ Heavy := by
        rw [hHeavy, Finset.mem_filter]
        exact ⟨husM, le_trans hτ_le hus⟩
      -- every reprogramming on a subset of `Light` has a heavily queried input in `Heavy`
      have claim : ∀ Y : Finset U, Y ⊆ Light →
          ∃ u ∈ Heavy, τ ≤ totalQueryNorm A (flipOn h Y) u := by
        intro Y hY
        by_contra hcon
        push Not at hcon
        set H1 := flipOn h Y with hH1
        set H2 : U → Bool := fun u => if u ∈ Heavy then H' u else H1 u with hH2
        have hD1 : ∀ u', H' u' ≠ H2 u' → u' ∈ Light := by
          intro u' hne
          have hnH : u' ∉ Heavy := by
            intro hin
            apply hne
            rw [hH2]
            simp [hin]
          have hM' : u' ∈ M := by
            by_contra hnM
            apply hne
            have h1 : u' ∉ X' := fun hx => hnM (hX'M hx)
            have h2 : u' ∉ Y := fun hy => hnM ((Finset.filter_subset _ _) (hY hy))
            rw [hH2]
            simp only [hnH, if_false]
            rw [hH', hH1]
            simp [flipOn, h1, h2]
          rw [hLight, Finset.mem_filter]
          refine ⟨hM', ?_⟩
          intro hτu
          exact hnH (by rw [hHeavy, Finset.mem_filter]; exact ⟨hM', hτu⟩)
        have hD2 : ∀ u', H1 u' ≠ H2 u' → u' ∈ Heavy := by
          intro u' hne
          by_contra hn
          apply hne
          rw [hH2]
          simp [hn]
        have e1 := eq2_sub A H' H2 Light hD1 us
        have e2 := eq2_sub A H1 H2 Heavy hD2 us
        have sL : ∑ u' ∈ Light, totalQueryNorm A H' u' ≤ M.card * τ := by
          calc ∑ u' ∈ Light, totalQueryNorm A H' u' ≤ ∑ _u' ∈ Light, τ := by
                apply Finset.sum_le_sum
                intro u' hu'
                rw [hLight, Finset.mem_filter] at hu'
                exact le_of_lt (not_le.1 hu'.2)
            _ = Light.card * τ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ M.card * τ := by
                gcongr
                exact Finset.filter_subset _ _
        have sH : ∑ u' ∈ Heavy, totalQueryNorm A H1 u' ≤ M.card * τ := by
          calc ∑ u' ∈ Heavy, totalQueryNorm A H1 u' ≤ ∑ _u' ∈ Heavy, τ := by
                apply Finset.sum_le_sum
                intro u' hu'
                exact le_of_lt (hcon u' hu')
            _ = Heavy.card * τ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ M.card * τ := by
                gcongr
                exact Finset.filter_subset _ _
        have hus1 := hcon us husH
        have a1 : totalQueryNorm A H' us - totalQueryNorm A H2 us ≤
            2 * (Q : ℝ) * (M.card * τ) := by
          calc _ ≤ |totalQueryNorm A H' us - totalQueryNorm A H2 us| := le_abs_self _
            _ ≤ 2 * (Q : ℝ) * ∑ u' ∈ Light, totalQueryNorm A H' u' := e1
            _ ≤ 2 * (Q : ℝ) * (M.card * τ) := by gcongr
        have a2 : totalQueryNorm A H2 us - totalQueryNorm A H1 us ≤
            2 * (Q : ℝ) * (M.card * τ) := by
          calc _ ≤ |totalQueryNorm A H1 us - totalQueryNorm A H2 us| := by
                rw [abs_sub_comm]
                exact le_abs_self _
            _ ≤ 2 * (Q : ℝ) * ∑ u' ∈ Heavy, totalQueryNorm A H1 u' := e2
            _ ≤ 2 * (Q : ℝ) * (M.card * τ) := by gcongr
        have key : β / (4 * (Q : ℝ) * M.card) ≤ τ + 4 * (Q : ℝ) * (M.card * τ) := by
          linarith
        have hlt : τ + 4 * (Q : ℝ) * (M.card * τ) < β / (4 * (Q : ℝ) * M.card) := by
          rw [hτ]
          rw [show β / (8 * (Q : ℝ) * M.card) ^ 2 +
              4 * (Q : ℝ) * (M.card * (β / (8 * (Q : ℝ) * M.card) ^ 2))
              = β * (1 + 4 * ((Q : ℝ) * M.card)) / (8 * (Q : ℝ) * M.card) ^ 2 by ring]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hx0 : (0 : ℝ) < (Q : ℝ) * M.card := by linarith
          have h12 : (0 : ℝ) < 12 * ((Q : ℝ) * M.card) - 1 := by linarith
          nlinarith [mul_pos (mul_pos hβ hx0) h12]
        linarith
      -- apply the induction hypothesis to `Light`
      have hch : (k + 1).choose 2 = k + k.choose 2 := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
      have hLcard : 1 + k.choose 2 ≤ Light.card := by omega
      have hLne : Light.Nonempty := Finset.card_pos.1 (by omega)
      have hLβ : ∀ u ∈ Light, β ≤ totalQueryNorm A h u :=
        fun u hu => hMβ u ((Finset.filter_subset _ _) hu)
      obtain ⟨A', hA'L, hA'card, hA'⟩ := ih Light hLne hLβ hLcard
      refine ⟨A' ∪ Heavy, ?_, ?_, ?_⟩
      · exact Finset.union_subset (hA'L.trans (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      · calc (A' ∪ Heavy).card ≤ A'.card + Heavy.card := Finset.card_union_le _ _
          _ ≤ (k + 1).choose 2 := by omega
      · intro X hX
        have hXL : X ⊆ Light \ A' := by
          intro x hx
          have hx' := Finset.mem_sdiff.1 (hX hx)
          have hxM := hx'.1
          have hxA : x ∉ A' := fun h' => hx'.2 (Finset.mem_union_left _ h')
          have hxH : x ∉ Heavy := fun h' => hx'.2 (Finset.mem_union_right _ h')
          refine Finset.mem_sdiff.2 ⟨?_, hxA⟩
          rw [hLight, Finset.mem_filter]
          refine ⟨hxM, fun hτx => hxH ?_⟩
          rw [hHeavy, Finset.mem_filter]
          exact ⟨hxM, hτx⟩
        have hIH := hA' X hXL
        have hLm : (1 : ℝ) ≤ Light.card := by exact_mod_cast Finset.card_pos.2 hLne
        have hLleM : (Light.card : ℝ) ≤ M.card := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have hthr : τ ≤ β / (8 * (Q : ℝ) * (Light.card : ℝ)) ^ 2 := by
          rw [hτ]
          apply div_le_div_of_nonneg_left hβ.le (by positivity)
          gcongr
        have hsub : Light.filter (fun u => β / (8 * (Q : ℝ) * (Light.card : ℝ)) ^ 2 ≤
              totalQueryNorm A (flipOn h X) u) ⊆
            Light.filter (fun u => τ ≤ totalQueryNorm A (flipOn h X) u) := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, le_trans hthr hx.2⟩
        have hk1 := le_trans hIH (Finset.card_le_card hsub)
        obtain ⟨uh, huhH, huh⟩ := claim X (hXL.trans Finset.sdiff_subset)
        have huhM : uh ∈ M := (Finset.filter_subset _ _) huhH
        have huhL : uh ∉ Light := by
          intro hl
          rw [hLight, Finset.mem_filter] at hl
          rw [hHeavy, Finset.mem_filter] at huhH
          exact hl.2 huhH.2
        have hins : insert uh (Light.filter (fun u => τ ≤ totalQueryNorm A (flipOn h X) u)) ⊆
            M.filter (fun u => τ ≤ totalQueryNorm A (flipOn h X) u) := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · rw [Finset.mem_filter]
            exact ⟨huhM, huh⟩
          · rw [Finset.mem_filter] at hx ⊢
            exact ⟨(Finset.filter_subset _ _) hx.1, hx.2⟩
        have hnotin : uh ∉ Light.filter (fun u => τ ≤ totalQueryNorm A (flipOn h X) u) := by
          intro hx
          exact huhL (Finset.mem_filter.1 hx).1
        have hcardins := Finset.card_le_card hins
        rw [Finset.card_insert_of_notMem hnotin] at hcardins
        omega

end main

theorem solution {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (M : Finset U)
    (hM : M.Nonempty) (h : U → Bool) (β : ℝ) (hβ : 0 < β)
    (hMβ : ∀ u ∈ M, β ≤ totalQueryNorm A h u) (k : ℕ) (hk : 1 + k.choose 2 ≤ M.card) :
    ∃ Ak : Finset U, Ak ⊆ M ∧ Ak.card ≤ k.choose 2 ∧
      ∀ X : Finset U, X ⊆ M \ Ak →
        k ≤ (M.filter fun u =>
          β / (8 * (Q : ℝ) * (M.card : ℝ)) ^ 2 ≤ totalQueryNorm A (flipOn h X) u).card := by
  obtain ⟨u₀, hu₀⟩ := hM
  have hQ : 1 ≤ (Q : ℝ) := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · exfalso
      have hb := hMβ u₀ hu₀
      subst h0
      simp [totalQueryNorm] at hb
      linarith
    · exact_mod_cast hpos
  exact main_ind A h β hβ hQ k M ⟨u₀, hu₀⟩ hMβ hk
