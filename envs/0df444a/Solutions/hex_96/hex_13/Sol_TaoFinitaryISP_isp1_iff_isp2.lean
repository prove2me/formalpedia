-- Prove2me | solution 1 for TaoFinitaryISP.isp1_iff_isp2
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:27:32.778136+00:00
-- url     : https://prove2.me/submissions/c9820d5f-e36a-4a27-8325-5a363d2bdbb0

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Mathlib

open TaoFinitaryISP
open scoped InnerProductSpace ENNReal NNReal

namespace TaoAux_isp1_iff_isp2

theorem sq_sum_ne_top (v : L2) : ∑' i, ((‖v i‖₊ : ℝ≥0∞) ^ 2) ≠ ∞ := by
  have h1 : Summable (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.hasSum_norm (by norm_num) v).summable
  have h2 : Summable (fun i => ((‖v i‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
    refine h1.congr fun i => ?_
    simp
  have h3 : Summable (fun i => (‖v i‖₊ ^ 2 : ℝ≥0)) := NNReal.summable_coe.mp h2
  have h4 := ENNReal.tsum_coe_ne_top_iff_summable.mpr h3
  simpa [ENNReal.coe_pow] using h4

theorem tailSq_shift (x : ℕ → ℂ) (M : ℕ) :
    tailSq x M = ∑' k, ((‖x (k + (M - 1))‖₊ : ℝ≥0∞) ^ 2) := by
  unfold tailSq
  have hinj : Function.Injective (fun k : ℕ => k + (M - 1)) := add_left_injective _
  have hsupp : Function.support (fun i => if M ≤ i + 1 then ((‖x i‖₊ : ℝ≥0∞) ^ 2) else 0) ⊆
      Set.range (fun k : ℕ => k + (M - 1)) := by
    intro i hi
    rw [Function.mem_support] at hi
    have hMi : M ≤ i + 1 := by
      by_contra h
      exact hi (if_neg h)
    exact ⟨i - (M - 1), by simp only; omega⟩
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  rw [if_pos (by omega)]

theorem tail_small (v : L2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ M ≥ M0, tailSq (fun i => v i) M ≤ ε := by
  have ht := ENNReal.tendsto_sum_nat_add (fun i => ((‖v i‖₊ : ℝ≥0∞) ^ 2)) (sq_sum_ne_top v)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨a + 1, fun M hM => ?_⟩
  have hM1 : a ≤ M - 1 := by omega
  rw [tailSq_shift]
  exact (ha (M - 1) hM1).le

theorem tail_small_fin {m : ℕ} (vs : Fin m → L2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ i : Fin m, ∀ M ≥ M0, tailSq (fun j => vs i j) M ≤ ε := by
  choose G hG using fun i : Fin m => tail_small (vs i) hε
  exact ⟨Finset.univ.sup G, fun i M hM =>
    hG i M (le_trans (Finset.le_sup (Finset.mem_univ i)) hM)⟩

theorem norm_coeff_col (T : L2 →L[ℂ] L2) (i j : ℕ) :
    ‖coeff T i j‖₊ = ‖(T (lp.single 2 j (1 : ℂ))) i‖₊ := by
  unfold coeff
  rw [lp.inner_single_left]
  simp

theorem norm_coeff_row (T : L2 →L[ℂ] L2) (i j : ℕ) :
    ‖coeff T i j‖₊ = ‖(ContinuousLinearMap.adjoint T (lp.single 2 i (1 : ℂ))) j‖₊ := by
  unfold coeff
  rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_single_right]
  simp

theorem lemma4_i' (F : ℕ → ℕ) (hF : IsGrowthFunction F) (m : ℕ) (vs : Fin m → L2)
    (hvs : ∀ i, ‖vs i‖ = 1) :
    ∃ N : ℕ → ℕ, IsIncSeq N ∧ ∀ i, IsSeqTight F N (fun j => vs i j) := by
  have hG : ∀ n : ℕ, ∃ M0 : ℕ, ∀ i : Fin m, ∀ M ≥ M0,
      tailSq (fun j => vs i j) M ≤ ((F n : ℝ≥0∞))⁻¹ :=
    fun n => tail_small_fin vs (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
  choose G hG' using hG
  let N : ℕ → ℕ := fun k => Nat.rec (max (G 0) 1) (fun _ prev => max (G prev) (prev + 1)) k
  have hN0 : N 0 = max (G 0) 1 := rfl
  have hNs : ∀ k, N (k + 1) = max (G (N k)) (N k + 1) := fun k => rfl
  refine ⟨N, ⟨strictMono_nat_of_lt_succ fun k => ?_, ?_⟩, fun i k => ?_⟩
  · rw [hNs]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  · rw [hN0]
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  · cases k with
    | zero =>
      simp only [if_true]
      exact hG' 0 i (N 0) (by rw [hN0]; exact le_max_left _ _)
    | succ j =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact hG' (N j) i (N (j + 1)) (by rw [hNs]; exact le_max_left _ _)

theorem lemma3_i' (T : L2 →L[ℂ] L2) (hT : ‖T‖ ≤ 1) :
    ∃ F : ℕ → ℕ, IsGrowthFunction F ∧ IsFTight F (coeff T) := by
  have hG : ∀ n : ℕ, ∃ M0 : ℕ,
      (∀ i : Fin n, ∀ M ≥ M0, tailSq (fun j =>
        (ContinuousLinearMap.adjoint T (lp.single 2 (i : ℕ) (1 : ℂ))) j) M ≤ ((n : ℝ≥0∞))⁻¹) ∧
      (∀ i : Fin n, ∀ M ≥ M0, tailSq (fun j =>
        (T (lp.single 2 (i : ℕ) (1 : ℂ))) j) M ≤ ((n : ℝ≥0∞))⁻¹) := by
    intro n
    obtain ⟨A, hA⟩ := tail_small_fin
      (fun i : Fin n => ContinuousLinearMap.adjoint T (lp.single 2 (i : ℕ) (1 : ℂ)))
      (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    obtain ⟨B, hB⟩ := tail_small_fin
      (fun i : Fin n => T (lp.single 2 (i : ℕ) (1 : ℂ)))
      (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    exact ⟨max A B, fun i M hM => hA i M (le_trans (le_max_left _ _) hM),
      fun i M hM => hB i M (le_trans (le_max_right _ _) hM)⟩
  choose G hG1 hG2 using hG
  let F : ℕ → ℕ := fun k => Nat.rec (G 0) (fun n prev => max (G (n + 1)) (prev + 1)) k
  have hFs : ∀ k, F (k + 1) = max (G (k + 1)) (F k + 1) := fun k => rfl
  have hFG : ∀ k, G k ≤ F k := by
    intro k
    cases k with
    | zero => exact le_refl _
    | succ n =>
      rw [hFs]
      exact le_max_left _ _
  refine ⟨F, strictMono_nat_of_lt_succ fun k => ?_, fun N hN => ⟨fun i hi => ?_, fun j hj => ?_⟩⟩
  · rw [hFs]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  · have h := hG1 N ⟨i, hi⟩ (F N) (hFG N)
    unfold tailSq at h
    simpa only [norm_coeff_row] using h
  · have h := hG2 N ⟨j, hj⟩ (F N) (hFG N)
    unfold tailSq at h
    simpa only [norm_coeff_col] using h

theorem l2_not_finiteDimensional : ¬ FiniteDimensional ℂ L2 := by
  intro h
  have hon : Orthonormal ℂ (fun i : ℕ => (lp.single 2 i (1 : ℂ) : L2)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  haveI : IsNoetherian ℂ L2 := IsNoetherian.iff_fg.mpr h
  exact absurd hon.linearIndependent.finite_of_isNoetherian
    (not_finite_iff_infinite.mpr inferInstance)

theorem isp1_imp_isp2 (h : ISP1) : ISP2 := by
  intro F hF T hT hFT
  obtain ⟨v, w, hv, hw, horth⟩ := h L2 l2_not_finiteDimensional T
  obtain ⟨N, hN, hNt⟩ := lemma4_i' F hF 2 ![v, w] (by
    intro i
    fin_cases i
    · exact hv
    · exact hw)
  exact ⟨N, hN, v, w, hv, hw, hNt 0, hNt 1, horth⟩

theorem orbit_pair_of_separable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (h : ISP2) (hH : ¬ FiniteDimensional ℂ H)
    [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] H) : HasOrthogonalOrbitPair T := by
  classical
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  -- the index set is countable
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense H
  have hd : ∀ i : w, ∃ d ∈ s, dist (b i) d < 1 / 2 := fun i => hsd.exists_dist_lt (b i) (by norm_num)
  choose d hds hdd using hd
  haveI : Countable s := hsc.to_subtype
  have hinj : Function.Injective (fun i : w => (⟨d i, hds i⟩ : s)) := by
    intro i j hij
    have hdij : d i = d j := congrArg Subtype.val hij
    by_contra hne
    have h1 : dist (b i) (b j) < 1 := by
      calc dist (b i) (b j) ≤ dist (b i) (d i) + dist (d i) (b j) := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by
          refine add_lt_add (hdd i) ?_
          rw [hdij, dist_comm]
          exact hdd j
        _ = 1 := by norm_num
    have h2 : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]
      norm_num
    rw [dist_eq_norm] at h1
    have h3 : 0 ≤ ‖b i - b j‖ := norm_nonneg _
    nlinarith
  haveI : Countable w := hinj.countable
  -- the index set is infinite
  haveI : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    apply hH
    have hfg : (Submodule.span ℂ (Set.range b)).FG := Submodule.fg_span (Set.finite_range b)
    haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      Module.Finite.iff_fg.mpr hfg
    have hcl : IsClosed ((Submodule.span ℂ (Set.range b) : Submodule ℂ H) : Set H) :=
      Submodule.closed_of_finiteDimensional _
    have htop : Submodule.span ℂ (Set.range b) = ⊤ := by
      rw [← hcl.submodule_topologicalClosure_eq]
      exact b.dense_span
    exact Module.finite_def.mpr (htop ▸ hfg)
  obtain ⟨e⟩ : Nonempty (w ≃ ℕ) := nonempty_equiv_of_countable
  have hon : Orthonormal ℂ (fun n : ℕ => b (e.symm n)) :=
    b.orthonormal.comp e.symm e.symm.injective
  have hrange : Set.range (fun n : ℕ => b (e.symm n)) = Set.range b :=
    e.symm.surjective.range_comp b
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range (fun n : ℕ => b (e.symm n)))).topologicalClosure := by
    rw [hrange]
    exact b.dense_span.ge
  obtain ⟨U⟩ : Nonempty (H ≃ₗᵢ[ℂ] L2) := ⟨(HilbertBasis.mk hon hsp).repr⟩
  -- rescale and transport the operator
  have hc : (0 : ℝ) < (‖T‖ + 1)⁻¹ := by positivity
  have hcne : (((‖T‖ + 1)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hc.ne'
  obtain ⟨T2, hT2def⟩ : ∃ T2 : L2 →L[ℂ] L2, ∀ x, T2 x =
      U ((((‖T‖ + 1)⁻¹ : ℝ) : ℂ) • T (U.symm x)) := by
    refine ⟨(U.toLinearIsometry.toContinuousLinearMap).comp
      (((((‖T‖ + 1)⁻¹ : ℝ) : ℂ) • T).comp (U.symm.toLinearIsometry.toContinuousLinearMap)),
      fun x => ?_⟩
    rfl
  have hT2 : ‖T2‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [hT2def, U.norm_map, norm_smul, one_mul]
    have h1 : ‖T (U.symm x)‖ ≤ ‖T‖ * ‖x‖ := by
      have := T.le_opNorm (U.symm x)
      rwa [U.symm.norm_map] at this
    have h2 : ‖(((‖T‖ + 1)⁻¹ : ℝ) : ℂ)‖ = (‖T‖ + 1)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [h2]
    have h3 : (‖T‖ + 1)⁻¹ * (‖T‖ * ‖x‖) ≤ ‖x‖ := by
      have hpos : 0 < ‖T‖ + 1 := by positivity
      rw [inv_mul_le_iff₀ hpos]
      nlinarith [norm_nonneg x, norm_nonneg T]
    exact le_trans (mul_le_mul_of_nonneg_left h1 hc.le) h3
  obtain ⟨F, hF, hFT⟩ := lemma3_i' T2 hT2
  obtain ⟨N, hN, v, w', hv, hw, _, _, horth⟩ := h F hF T2 hT2 hFT
  have hpow : ∀ n : ℕ, ∀ x : L2, (T2 ^ n) x =
      U (((((‖T‖ + 1)⁻¹ : ℝ) : ℂ) ^ n) • (T ^ n) (U.symm x)) := by
    intro n
    induction n with
    | zero =>
      intro x
      simp
    | succ k ih =>
      intro x
      rw [pow_succ, ContinuousLinearMap.mul_apply, ih, hT2def, U.symm_apply_apply]
      congr 1
      rw [(T ^ k).map_smul, smul_smul, pow_succ T, ContinuousLinearMap.mul_apply, pow_succ]
  refine ⟨U.symm v, U.symm w', by rw [U.symm.norm_map, hv], by rw [U.symm.norm_map, hw], ?_⟩
  intro n
  have h0 := horth n
  rw [hpow n v] at h0
  have h1 : ⟪U ((((‖T‖ + 1)⁻¹ : ℝ) : ℂ) ^ n • (T ^ n) (U.symm v)), w'⟫_ℂ =
      ⟪(((‖T‖ + 1)⁻¹ : ℝ) : ℂ) ^ n • (T ^ n) (U.symm v), U.symm w'⟫_ℂ := by
    conv_lhs => rw [← U.apply_symm_apply w']
    exact U.inner_map_map _ _
  rw [h1, inner_smul_left] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exfalso
    rw [map_eq_zero] at h
    exact pow_ne_zero n hcne h
  · exact h

theorem isp2_imp_isp1 (h : ISP2) : ISP1 := by
  intro H _ _ _ hH T
  classical
  have hex : ∃ x : H, x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hH
    exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] H) (fun x => ⟨0, by rw [hall x]; simp⟩)
  obtain ⟨x0, hx0⟩ := hex
  have hv0 : ‖((‖x0‖ : ℂ))⁻¹ • x0‖ = 1 := norm_smul_inv_norm hx0
  by_cases htop : (Submodule.span ℂ (Set.range fun n : ℕ =>
      (T ^ n) (((‖x0‖ : ℂ))⁻¹ • x0))).topologicalClosure = ⊤
  · have hsep : TopologicalSpace.IsSeparable ((Submodule.span ℂ (Set.range fun n : ℕ =>
        (T ^ n) (((‖x0‖ : ℂ))⁻¹ • x0))).topologicalClosure : Set H) := by
      rw [Submodule.topologicalClosure_coe]
      exact ((Set.countable_range _).isSeparable.span).closure
    rw [htop, Submodule.top_coe] at hsep
    haveI : TopologicalSpace.SeparableSpace H := TopologicalSpace.isSeparable_univ_iff.mp hsep
    exact orbit_pair_of_separable h hH T
  · have hperp : ((Submodule.span ℂ (Set.range fun n : ℕ =>
        (T ^ n) (((‖x0‖ : ℂ))⁻¹ • x0))).topologicalClosure)ᗮ ≠ ⊥ := by
      intro hp
      haveI : CompleteSpace ((Submodule.span ℂ (Set.range fun n : ℕ =>
          (T ^ n) (((‖x0‖ : ℂ))⁻¹ • x0))).topologicalClosure) :=
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      exact htop (Submodule.orthogonal_eq_bot_iff.mp hp)
    obtain ⟨w0, hw0V, hw0⟩ := (Submodule.ne_bot_iff _).mp hperp
    refine ⟨((‖x0‖ : ℂ))⁻¹ • x0, ((‖w0‖ : ℂ))⁻¹ • w0, hv0, norm_smul_inv_norm hw0, ?_⟩
    intro n
    refine (Submodule.mem_orthogonal _ _).mp (Submodule.smul_mem _ _ hw0V) _ ?_
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)


end TaoAux_isp1_iff_isp2

open TaoAux_isp1_iff_isp2

theorem solution : ISP1 ↔ ISP2 := ⟨isp1_imp_isp2, isp2_imp_isp1⟩
