-- Prove2me | solution 1 for FebitNonlocal.lemma_F_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:13:20.149711+00:00
-- url     : https://prove2.me/submissions/f608c682-e567-4c9c-9c2d-8f256bc47d7a

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_3c.hex_0f.Def_FebitNonlocal_SelfTest

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open FebitNonlocal
open scoped InnerProductSpace

namespace FNF2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma list_facts (L : List (E →L[ℂ] E)) (hL : L.Pairwise Commute)
    (hsa : ∀ a ∈ L, IsSelfAdjoint a) (hsq : ∀ a ∈ L, a * a = 1) :
    IsSelfAdjoint L.prod ∧ L.prod * L.prod = 1 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hL
    obtain ⟨hal, hl⟩ := hL
    obtain ⟨ih1, ih2⟩ := ih hl (fun b hb => hsa b (by simp [hb])) (fun b hb => hsq b (by simp [hb]))
    have hc : Commute a l.prod := Commute.list_prod_right _ _ hal
    have ha := hsa a (by simp)
    have ha2 := hsq a (by simp)
    rw [List.prod_cons]
    constructor
    · rw [IsSelfAdjoint, star_mul, ih1.star_eq, ha.star_eq]
      exact hc.eq.symm
    · calc a * l.prod * (a * l.prod) = a * (l.prod * a) * l.prod := by
            simp only [mul_assoc]
        _ = a * (a * l.prod) * l.prod := by rw [hc.eq]
        _ = (a * a) * (l.prod * l.prod) := by simp only [mul_assoc]
        _ = 1 := by rw [ha2, ih2, one_mul]

lemma sa_inner {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (x y : E) :
    ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ :=
  hT.isSymmetric x y

lemma norm_invol {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (hsq : T * T = 1) (x : E) :
    ‖T x‖ = ‖x‖ := by
  have h : ⟪T x, T x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [sa_inner hT, ← ContinuousLinearMap.mul_apply, hsq, ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  have h3 := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3

/-- Splitting the ordered product over all parties. -/
lemma xprod_eq {n : ℕ} (M : Fin (n + 1) → Fin 2 → E →L[ℂ] E) :
    Xprod M = Xobs true (M 0 0) (M 0 1) * ((List.finRange n).map (fun j => M j.succ 1)).prod := by
  unfold Xprod partyProd
  rw [List.finRange_succ]
  simp only [decide_true, List.filter_cons_of_pos, List.map_cons, List.prod_cons]
  congr 1
  rw [List.filter_true, List.map_map]
  congr 1

lemma xpart_eq {n : ℕ} (M : Fin (n + 1) → Fin 2 → E →L[ℂ] E) :
    partyProd (fun i : Fin (n + 1) => i.val ≠ 0) (fun i => M i 1) =
      ((List.finRange n).map (fun j => M j.succ 1)).prod := by
  unfold partyProd
  rw [List.finRange_succ]
  simp only [List.filter_cons, Fin.val_zero, ne_eq, not_true_eq_false, decide_false]
  simp only [Bool.false_eq_true, if_false]
  rw [List.filter_eq_self.mpr]
  · rw [List.map_map]; rfl
  · intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨j, _, rfl⟩ := ha
    simp [Fin.succ_ne_zero]

end FNF2

open FNF2 in
/-- **Lemma F.2** (arXiv:2606.12363v1, pp. 33-34). Let `M^{(i)}_x` (`i = 1, …, N` = indices
`0, …, N-1`, `N ≥ 2`, `x ∈ {0, 1}`) be binary observables (self-adjoint, square `1`) on the
conditional space, operators of different parties commuting, and `ψ̂` the unit conditional state.
If Bell inequality II, Eq. (F.11), is maximally violated, `⟨ψ̂, B ψ̂⟩ = β_Q = 2(N−1)√2`, then
`−𝒳₁ ⋯ 𝒳_N |ψ̂⟩ = |ψ̂⟩ (F.17)` and, for every `i`, `𝒳ᵢ²|ψ̂⟩ = 𝒵ᵢ²|ψ̂⟩ = |ψ̂⟩`,
`{𝒳ᵢ, 𝒵ᵢ}|ψ̂⟩ = 0` (F.18), with `𝒳ᵢ, 𝒵ᵢ` of (F.14). -/
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (N : ℕ) (hN : 2 ≤ N) (M : Fin N → Fin 2 → E →L[ℂ] E)
    (hsa : ∀ i x, IsSelfAdjoint (M i x)) (hsq : ∀ i x, M i x * M i x = 1)
    (hcomm : ∀ i j, i ≠ j → ∀ x y, Commute (M i x) (M j y))
    (ψ : E) (hψ : ‖ψ‖ = 1)
    (hmax : ⟪ψ, bellII M ψ⟫_ℂ = 2 * ((N - 1 : ℕ) : ℂ) * (Real.sqrt 2 : ℂ)) :
    -Xprod M ψ = ψ ∧
      ∀ i : Fin N,
        Xobs (decide (i.val = 0)) (M i 0) (M i 1) (Xobs (decide (i.val = 0)) (M i 0) (M i 1) ψ) = ψ ∧
        Zobs (decide (i.val = 0)) (M i 0) (M i 1) (Zobs (decide (i.val = 0)) (M i 0) (M i 1) ψ) = ψ ∧
        Xobs (decide (i.val = 0)) (M i 0) (M i 1) (Zobs (decide (i.val = 0)) (M i 0) (M i 1) ψ) +
          Zobs (decide (i.val = 0)) (M i 0) (M i 1) (Xobs (decide (i.val = 0)) (M i 0) (M i 1) ψ)
          = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ) with hs
  have hsr : (s : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := rfl
  have hs_star : star s = s := by rw [hsr, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqrt0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hsqrt2; norm_num at hsqrt2
  have hss : s * s = 1 / 2 := by
    rw [hsr, ← mul_inv, hsqrt2]; norm_num
  have hs_sqrt : s * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by rw [hsr, inv_mul_cancel₀ hsqrt0]
  set A0 := M 0 0 with hA0
  set A1 := M 0 1 with hA1
  set U := Xobs true A0 A1 with hUdef
  set V := Zobs true A0 A1 with hVdef
  have hU : U = s • (A0 + A1) := rfl
  have hV : V = s • (A0 - A1) := rfl
  have hssa : IsSelfAdjoint s := hs_star
  have hUsa : IsSelfAdjoint U := by rw [hU]; exact hssa.smul ((hsa 0 0).add (hsa 0 1))
  have hVsa : IsSelfAdjoint V := by rw [hV]; exact hssa.smul ((hsa 0 0).sub (hsa 0 1))
  -- the product of the other parties' observables
  set f : Fin n → E →L[ℂ] E := fun j => M j.succ 1 with hf
  set L := (List.finRange n).map f with hLdef
  set P := L.prod with hPdef
  set X := -P with hXdef
  have hidx : (List.finRange n).Pairwise (· ≠ ·) := List.nodup_finRange n
  have hLpair : L.Pairwise Commute := by
    rw [hLdef]
    refine List.Pairwise.map f ?_ hidx
    intro a b hab
    exact hcomm a.succ b.succ (fun h => hab (Fin.succ_injective _ h)) 1 1
  have hLmem : ∀ b ∈ L, ∃ j : Fin n, b = M j.succ 1 := by
    intro b hb
    rw [hLdef, List.mem_map] at hb
    obtain ⟨j, _, rfl⟩ := hb
    exact ⟨j, rfl⟩
  obtain ⟨hPsa, hPsq⟩ := list_facts L hLpair
    (fun b hb => by obtain ⟨j, rfl⟩ := hLmem b hb; exact hsa _ _)
    (fun b hb => by obtain ⟨j, rfl⟩ := hLmem b hb; exact hsq _ _)
  have hXsa : IsSelfAdjoint X := hPsa.neg
  have hXsq : X * X = 1 := by rw [hXdef, neg_mul_neg, hPsq]
  have hXc : ∀ x, Commute X (M 0 x) := by
    intro x
    apply Commute.neg_left
    apply Commute.list_prod_left
    intro b hb
    obtain ⟨j, rfl⟩ := hLmem b hb
    exact hcomm j.succ 0 (Fin.succ_ne_zero j) 1 x
  have hXU : Commute X U := by rw [hU]; exact ((hXc 0).add_right (hXc 1)).smul_right s
  have hXV : Commute X V := by rw [hV]; exact ((hXc 0).sub_right (hXc 1)).smul_right s
  have hZU : ∀ j : Fin n, Commute (M j.succ 0) U := by
    intro j; rw [hU]
    exact ((hcomm j.succ 0 (Fin.succ_ne_zero j) 0 0).add_right
      (hcomm j.succ 0 (Fin.succ_ne_zero j) 0 1)).smul_right s
  have hZV : ∀ j : Fin n, Commute (M j.succ 0) V := by
    intro j; rw [hV]
    exact ((hcomm j.succ 0 (Fin.succ_ne_zero j) 0 0).sub_right
      (hcomm j.succ 0 (Fin.succ_ne_zero j) 0 1)).smul_right s
  -- the algebra of U and V
  have hA00 : A0 * A0 = 1 := hsq 0 0
  have hA11 : A1 * A1 = 1 := hsq 0 1
  have hUU : U * U + V * V = (2 : ℂ) • (1 : E →L[ℂ] E) := by
    rw [hU, hV, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, hss]
    have e : (A0 + A1) * (A0 + A1) + (A0 - A1) * (A0 - A1) = (2 : ℂ) • (A0 * A0) + (2 : ℂ) • (A1 * A1) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul]
      abel
    rw [e, hA00, hA11, ← add_smul, smul_smul]
    norm_num
  have hUV : U * V + V * U = 0 := by
    rw [hU, hV, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add]
    have e : (A0 + A1) * (A0 - A1) + (A0 - A1) * (A0 + A1) = (2 : ℂ) • (A0 * A0) - (2 : ℂ) • (A1 * A1) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul]
      abel
    rw [e, hA00, hA11, sub_self, smul_zero]
  -- norms
  have ha1 : ‖X ψ‖ = 1 := (norm_invol hXsa hXsq ψ).trans hψ
  have hc1 : ∀ j : Fin n, ‖M j.succ 0 ψ‖ = 1 := fun j => (norm_invol (hsa _ _) (hsq _ _) ψ).trans hψ
  have hbd : ‖U ψ‖ ^ 2 + ‖V ψ‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), sa_inner hUsa,
      sa_inner hVsa, ← map_add, ← inner_add_right]
    have h2 : U (U ψ) + V (V ψ) = (2 : ℂ) • ψ := by
      rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply,
        ← ContinuousLinearMap.add_apply, hUU]
      simp
    rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  -- the Bell value
  have hbell : bellII M = ((n : ℕ) : ℂ) • ((A0 + A1) * X) +
      ∑ j : Fin n, (A0 - A1) * M j.succ 0 := by
    unfold bellII
    rw [dif_pos (Nat.succ_pos n)]
    have e0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
    rw [e0, xpart_eq]
    simp only [Nat.add_sub_cancel]
    rw [hXdef, mul_neg, smul_neg]
    congr 1
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
    rfl
  have hA01sa : IsSelfAdjoint (A0 + A1) := (hsa 0 0).add (hsa 0 1)
  have hA01sa' : IsSelfAdjoint (A0 - A1) := (hsa 0 0).sub (hsa 0 1)
  have hconj : (starRingEnd ℂ) s = s := hs_star
  have hUin : ∀ w, ⟪U ψ, w⟫_ℂ = s * ⟪ψ, (A0 + A1) w⟫_ℂ := by
    intro w; rw [hU, ContinuousLinearMap.smul_apply, inner_smul_left, hconj, sa_inner hA01sa]
  have hVin : ∀ w, ⟪V ψ, w⟫_ℂ = s * ⟪ψ, (A0 - A1) w⟫_ℂ := by
    intro w; rw [hV, ContinuousLinearMap.smul_apply, inner_smul_left, hconj, sa_inner hA01sa']
  have hval : (n : ℂ) * ⟪U ψ, X ψ⟫_ℂ + ∑ j : Fin n, ⟪V ψ, M j.succ 0 ψ⟫_ℂ = 2 * n := by
    have h1 : s * ⟪ψ, bellII M ψ⟫_ℂ =
        (n : ℂ) * ⟪U ψ, X ψ⟫_ℂ + ∑ j : Fin n, ⟪V ψ, M j.succ 0 ψ⟫_ℂ := by
      rw [hbell, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, inner_add_right, inner_smul_right, inner_sum, mul_add,
        Finset.mul_sum, hUin]
      simp only [hVin, ContinuousLinearMap.mul_apply]
      ring
    rw [← h1, hmax]
    simp only [Nat.add_sub_cancel]
    calc s * (2 * (n : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) = 2 * n * (s * ((Real.sqrt 2 : ℝ) : ℂ)) := by
          ring
      _ = 2 * n := by rw [hs_sqrt, mul_one]
  have hre : (n : ℝ) * (⟪U ψ, X ψ⟫_ℂ).re + ∑ j : Fin n, (⟪V ψ, M j.succ 0 ψ⟫_ℂ).re = 2 * n := by
    have h2 := congrArg Complex.re hval
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.re_sum] at h2
    norm_num at h2 ⊢
    linarith
  have hterm : ∀ j : Fin n, ‖X ψ - U ψ‖ ^ 2 + ‖M j.succ 0 ψ - V ψ‖ ^ 2 =
      4 - 2 * (⟪U ψ, X ψ⟫_ℂ).re - 2 * (⟪V ψ, M j.succ 0 ψ⟫_ℂ).re := by
    intro j
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), ha1, hc1 j, inner_re_symm (𝕜 := ℂ) (X ψ),
      inner_re_symm (𝕜 := ℂ) (M j.succ 0 ψ)]
    simp only [RCLike.re_to_complex]
    linarith [hbd]
  have hsum : ∑ j : Fin n, (‖X ψ - U ψ‖ ^ 2 + ‖M j.succ 0 ψ - V ψ‖ ^ 2) = 0 := by
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    simp only [nsmul_eq_mul]
    linarith [hre]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hsum
  have hXU_eq : X ψ = U ψ := by
    have h3 := hzero ⟨0, hn⟩ (Finset.mem_univ _)
    have h4 : ‖X ψ - U ψ‖ ^ 2 = 0 := by
      have := sq_nonneg ‖X ψ - U ψ‖
      have := sq_nonneg ‖M (⟨0, hn⟩ : Fin n).succ 0 ψ - V ψ‖
      linarith
    rw [pow_eq_zero_iff (by norm_num), norm_eq_zero, sub_eq_zero] at h4
    exact h4
  have hZV_eq : ∀ j : Fin n, M j.succ 0 ψ = V ψ := by
    intro j
    have h3 := hzero j (Finset.mem_univ _)
    have h4 : ‖M j.succ 0 ψ - V ψ‖ ^ 2 = 0 := by
      have := sq_nonneg ‖X ψ - U ψ‖
      have := sq_nonneg ‖M j.succ 0 ψ - V ψ‖
      linarith
    rw [pow_eq_zero_iff (by norm_num), norm_eq_zero, sub_eq_zero] at h4
    exact h4
  -- splitting off one factor of `X`
  have hsplit : ∀ j : Fin n, ∃ Y : E →L[ℂ] E, X = M j.succ 1 * Y ∧ Commute Y (M j.succ 0) ∧
      Commute Y (M j.succ 1) ∧ Y * Y = 1 := by
    intro j
    have hj : j ∈ List.finRange n := List.mem_finRange j
    have hperm : List.Perm (List.finRange n) (j :: (List.finRange n).erase j) :=
      List.perm_cons_erase hj
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    have hmemE : ∀ b ∈ ((List.finRange n).erase j).map f, ∃ k : Fin n, k ≠ j ∧ b = M k.succ 1 := by
      intro b hb
      rw [List.mem_map] at hb
      obtain ⟨k, hk, rfl⟩ := hb
      exact ⟨k, ((hnd.mem_erase_iff).mp hk).1, rfl⟩
    refine ⟨-(((List.finRange n).erase j).map f).prod, ?_, ?_, ?_, ?_⟩
    · rw [hXdef, hPdef, hLdef, (hperm.map f).prod_eq' (by rw [← hLdef]; exact hLpair), List.map_cons,
        List.prod_cons, mul_neg]
    · apply Commute.neg_left
      apply Commute.list_prod_left
      intro b hb
      obtain ⟨k, hk, rfl⟩ := hmemE b hb
      exact hcomm k.succ j.succ (fun h => hk (Fin.succ_injective _ h)) 1 0
    · apply Commute.neg_left
      apply Commute.list_prod_left
      intro b hb
      obtain ⟨k, hk, rfl⟩ := hmemE b hb
      exact hcomm k.succ j.succ (fun h => hk (Fin.succ_injective _ h)) 1 1
    · have hpE : (((List.finRange n).erase j).map f).Pairwise Commute := by
        refine List.Pairwise.map f ?_ (hidx.sublist (List.erase_sublist))
        intro a b hab
        exact hcomm a.succ b.succ (fun h => hab (Fin.succ_injective _ h)) 1 1
      rw [neg_mul_neg]
      exact (list_facts _ hpE
        (fun b hb => by obtain ⟨k, _, rfl⟩ := hmemE b hb; exact hsa _ _)
        (fun b hb => by obtain ⟨k, _, rfl⟩ := hmemE b hb; exact hsq _ _)).2
  have hVU : V * U = -(U * V) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hUV
  refine ⟨?_, ?_⟩
  · rw [xprod_eq]
    show -((U * P) ψ) = ψ
    rw [← ContinuousLinearMap.neg_apply, ← mul_neg]
    show (U * X) ψ = ψ
    rw [← hXU.eq, ContinuousLinearMap.mul_apply, ← hXU_eq, ← ContinuousLinearMap.mul_apply, hXsq,
      ContinuousLinearMap.one_apply]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hd0 : decide ((0 : Fin (n + 1)).val = 0) = true := by simp
      rw [hd0]
      show U (U ψ) = ψ ∧ V (V ψ) = ψ ∧ U (V ψ) + V (U ψ) = 0
      refine ⟨?_, ?_, ?_⟩
      · calc U (U ψ) = U (X ψ) := by rw [hXU_eq]
          _ = X (U ψ) := by
              rw [← ContinuousLinearMap.mul_apply, ← hXU.eq, ContinuousLinearMap.mul_apply]
          _ = X (X ψ) := by rw [hXU_eq]
          _ = ψ := by rw [← ContinuousLinearMap.mul_apply, hXsq, ContinuousLinearMap.one_apply]
      · have j0 : Fin n := ⟨0, hn⟩
        rw [← hZV_eq j0, ← ContinuousLinearMap.mul_apply, ← (hZV j0).eq,
          ContinuousLinearMap.mul_apply, ← hZV_eq j0, ← ContinuousLinearMap.mul_apply, hsq,
          ContinuousLinearMap.one_apply]
      · rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply,
          ← ContinuousLinearMap.add_apply, hUV, ContinuousLinearMap.zero_apply]
    · have hd : decide ((j.succ : Fin (n + 1)).val = 0) = false := by simp [Fin.succ_ne_zero]
      rw [hd]
      show M j.succ 1 (M j.succ 1 ψ) = ψ ∧ M j.succ 0 (M j.succ 0 ψ) = ψ ∧
        M j.succ 1 (M j.succ 0 ψ) + M j.succ 0 (M j.succ 1 ψ) = 0
      refine ⟨?_, ?_, ?_⟩
      · rw [← ContinuousLinearMap.mul_apply, hsq, ContinuousLinearMap.one_apply]
      · rw [← ContinuousLinearMap.mul_apply, hsq, ContinuousLinearMap.one_apply]
      · obtain ⟨Y, hXY, hYZ, hYX, hYY⟩ := hsplit j
        have key : X (M j.succ 0 ψ) + M j.succ 0 (X ψ) = 0 := by
          have e1 : X (M j.succ 0 ψ) = - M j.succ 0 (X ψ) := by
            calc X (M j.succ 0 ψ) = X (V ψ) := by rw [hZV_eq j]
              _ = V (X ψ) := by
                  rw [← ContinuousLinearMap.mul_apply, hXV.eq, ContinuousLinearMap.mul_apply]
              _ = V (U ψ) := by rw [hXU_eq]
              _ = - U (V ψ) := by
                  rw [← ContinuousLinearMap.mul_apply, hVU, ContinuousLinearMap.neg_apply,
                    ContinuousLinearMap.mul_apply]
              _ = - U (M j.succ 0 ψ) := by rw [hZV_eq j]
              _ = - M j.succ 0 (U ψ) := by
                  rw [← ContinuousLinearMap.mul_apply, ← (hZU j).eq, ContinuousLinearMap.mul_apply]
              _ = - M j.succ 0 (X ψ) := by rw [hXU_eq]
          rw [e1, neg_add_cancel]
        have hop : X * M j.succ 0 + M j.succ 0 * X =
            Y * (M j.succ 1 * M j.succ 0 + M j.succ 0 * M j.succ 1) := by
          rw [hXY, ← hYX.eq, mul_add, mul_assoc Y (M j.succ 1) (M j.succ 0),
            ← mul_assoc (M j.succ 0) Y (M j.succ 1), ← hYZ.eq, mul_assoc Y (M j.succ 0) (M j.succ 1)]
        have h5 : Y ((M j.succ 1 * M j.succ 0 + M j.succ 0 * M j.succ 1) ψ) = 0 := by
          rw [← ContinuousLinearMap.mul_apply, ← hop, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
          exact key
        have h6 : (M j.succ 1 * M j.succ 0 + M j.succ 0 * M j.succ 1) ψ = 0 := by
          have h7 : (M j.succ 1 * M j.succ 0 + M j.succ 0 * M j.succ 1) ψ =
              Y (Y ((M j.succ 1 * M j.succ 0 + M j.succ 0 * M j.succ 1) ψ)) := by
            rw [← ContinuousLinearMap.mul_apply Y Y, hYY, ContinuousLinearMap.one_apply]
          rw [h7, h5, map_zero]
        simpa [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply] using h6
