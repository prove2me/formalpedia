-- Prove2me | solution 1 for DetConnSketch.Main.claim_4_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:37:39.654276+00:00
-- url     : https://prove2.me/submissions/d356775b-d2ac-426c-a24d-7b230cbc8fdf

import Mathlib
import Definitions.hex_0a.hex_13.Def_DetConnSketch_Main_SketchMatrices

open DetConnSketch.Main

namespace P2M_48bf4133

open Module
open scoped Matrix

section LinAlg

variable {F : Type} [Field F] [Fintype F]

lemma finrank_comap_of_le {s : ℕ} (T : (Fin s → F) →ₗ[F] (Fin s → F))
    (U : Submodule F (Fin s → F)) (hU : U ≤ LinearMap.range T) :
    finrank F (U.comap T) = finrank F (LinearMap.ker T) + finrank F U := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (T.domRestrict (U.comap T))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_le hU,
    LinearMap.ker_domRestrict] at h1
  have hle : LinearMap.ker T ≤ U.comap T := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]
    exact U.zero_mem
  have h2 : finrank F ((LinearMap.ker T).comap (U.comap T).subtype) =
      finrank F (LinearMap.ker T) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  omega

lemma natCard_comap {s : ℕ} (T : (Fin s → F) →ₗ[F] (Fin s → F))
    (U : Submodule F (Fin s → F)) (hU : U ≤ LinearMap.range T) :
    Nat.card {b : Fin s → F // T b ∈ U} =
      Fintype.card F ^ (finrank F (LinearMap.ker T) + finrank F U) := by
  rw [← finrank_comap_of_le T U hU, ← Nat.card_eq_fintype_card,
    ← Module.natCard_eq_pow_finrank]
  rfl

lemma finrank_sup_singleton {s : ℕ} (U : Submodule F (Fin s → F)) (v : Fin s → F)
    (hv : v ∉ U) : finrank F ↥(U ⊔ F ∙ v) = finrank F U + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
  have hdisj : U ⊓ F ∙ v = ⊥ := disjoint_iff.1 ((Submodule.disjoint_span_singleton' hv0).2 hv)
  have := Submodule.finrank_sup_add_finrank_inf_eq U (F ∙ v)
  rw [hdisj, finrank_bot, finrank_span_singleton hv0] at this
  omega

lemma card_left_ker {s ℓ : ℕ} (M : Matrix (Fin s) (Fin ℓ) F) :
    Nat.card {A : Matrix (Fin s) (Fin ℓ) F // Aᵀ * M = 0} =
      Fintype.card F ^ (ℓ * (s - M.rank)) := by
  classical
  set K := LinearMap.ker (Mᵀ.mulVecLin) with hK
  have key : ∀ (A : Matrix (Fin s) (Fin ℓ) F) j k, (Aᵀ * M) j k = (Mᵀ *ᵥ Aᵀ j) k := by
    intro A j k
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hmem : ∀ (A : Matrix (Fin s) (Fin ℓ) F), Aᵀ * M = 0 ↔ ∀ j, Aᵀ j ∈ K := by
    intro A
    constructor
    · intro h j
      rw [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext k
      rw [← key, h]; rfl
    · intro h
      ext j k
      rw [key]
      have := congrFun (LinearMap.mem_ker.1 (h j)) k
      rw [Matrix.mulVecLin_apply, Pi.zero_apply] at this
      exact this
  let e : {A : Matrix (Fin s) (Fin ℓ) F // Aᵀ * M = 0} ≃ (Fin ℓ → K) :=
    { toFun := fun A j => ⟨A.1ᵀ j, (hmem A.1).1 A.2 j⟩
      invFun := fun f => ⟨(Matrix.of fun j i => (f j : Fin s → F) i)ᵀ,
        (hmem _).2 (fun j => (f j).2)⟩
      left_inv := fun A => by ext i j; rfl
      right_inv := fun f => by funext j; ext i; rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin ℓ), Fintype.card_fin,
    Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Mᵀ.mulVecLin)
  have h2 : finrank F (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
    rw [← Matrix.rank_transpose M]; rfl
  rw [Module.finrank_fin_fun] at h1
  have h3 : finrank F K = s - M.rank := by
    rw [hK]; omega
  rw [h3, ← pow_mul, mul_comm]

lemma card_pairs {s ℓ : ℕ} (N' : Matrix (Fin s) (Fin s) F) :
    (Nat.card {AB : Matrix (Fin s) (Fin ℓ) F × Matrix (Fin s) (Fin ℓ) F //
        AB.1.transpose * N' * AB.2 = 0} : ℝ) =
      ∑ B : Matrix (Fin s) (Fin ℓ) F, (Fintype.card F : ℝ) ^ (ℓ * (s - (N' * B).rank)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  have := card_left_ker (N' * B)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter] at this
  have h' : ((∑ A : Matrix (Fin s) (Fin ℓ) F, if Aᵀ * (N' * B) = 0 then 1 else 0 : ℕ) : ℝ) =
      ((Fintype.card F ^ (ℓ * (s - (N' * B).rank)) : ℕ) : ℝ) := by rw [this]
  push_cast at h'
  rw [← h']
  refine Finset.sum_congr rfl (fun A _ => ?_)
  simp only [Matrix.mul_assoc]

end LinAlg


section Peel

variable {F : Type} [Field F] [Fintype F]
variable {s : ℕ} (T : (Fin s → F) →ₗ[F] (Fin s → F)) (a : ℕ) (x : ℝ)

noncomputable def G (k : ℕ) (U : Submodule F (Fin s → F)) : ℝ :=
  ∑ b : Fin k → (Fin s → F),
    x ^ (a * finrank F ↥(U ⊔ Submodule.span F (Set.range (fun j => T (b j)))))

lemma G_succ (k : ℕ) (U : Submodule F (Fin s → F)) :
    G T a x (k + 1) U = ∑ b0 : Fin s → F, G T a x k (U ⊔ F ∙ T b0) := by
  unfold G
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin s → F)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b0 _ => Finset.sum_congr rfl (fun b _ => ?_))
  have hfun : (fun j => T ((Fin.consEquiv (fun _ : Fin (k + 1) => Fin s → F)) (b0, b) j)) =
      (Fin.cons (T b0) (fun j => T (b j)) : Fin (k + 1) → Fin s → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [Fin.consEquiv]
    | succ j => simp [Fin.consEquiv]
  rw [hfun, Fin.range_cons, Submodule.span_insert, sup_assoc]

noncomputable def H (R k d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * x ^ ((k - j) * (R - d - j) + a * (d + j))

lemma H_nonneg (R k d : ℕ) (hx0 : 0 ≤ x) : 0 ≤ H a x R k d :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))

lemma H_pascal (R k d : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ (R - d) * H a x R k d + H a x R k (d + 1) ≤ H a x R (k + 1) d := by
  set f : ℕ → ℝ := fun j => x ^ ((k + 1 - j) * (R - d - j) + a * (d + j)) with hf
  have hH1 : H a x R (k + 1) d =
      ∑ j ∈ Finset.range (k + 1 + 1), ((k + 1).choose j : ℝ) * f j := rfl
  have e1 : ∑ j ∈ Finset.range (k + 1 + 1), ((k + 1).choose j : ℝ) * f j =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * f (i + 1) +
        (∑ i ∈ Finset.range (k + 1), (k.choose (i + 1) : ℝ) * f (i + 1) +
          (k.choose 0 : ℝ) * f 0) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
      Nat.choose_zero_right]
    ring
  have e2 : ∑ i ∈ Finset.range (k + 1), (k.choose (i + 1) : ℝ) * f (i + 1) +
      (k.choose 0 : ℝ) * f 0 = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * f j := by
    have := Finset.sum_range_succ' (fun j => (k.choose j : ℝ) * f j) (k + 1)
    rw [← this, Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  have e3 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * f (i + 1) = H a x R k (d + 1) := by
    unfold H
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hf]
    rw [show k + 1 - (i + 1) = k - i by omega, show R - d - (i + 1) = R - (d + 1) - i by omega,
      show d + (i + 1) = d + 1 + i by omega]
  have e4 : x ^ (R - d) * H a x R k d ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * f j := by
    unfold H
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [hf]
    rw [mul_left_comm, ← pow_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_of_le_one hx0 hx1
    rw [show k + 1 - j = (k - j) + 1 by omega, add_mul, one_mul]
    have := Nat.sub_le (R - d) j
    linarith
  calc x ^ (R - d) * H a x R k d + H a x R k (d + 1)
      ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * f j +
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * f (i + 1) := by
        rw [e3]; linarith [e4]
    _ = H a x R (k + 1) d := by rw [hH1, e1, e2]; ring

lemma G_le (R : ℕ) (hR : finrank F (LinearMap.range T) = R) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxq : x * (Fintype.card F : ℝ) = 1) (k : ℕ) :
    ∀ (U : Submodule F (Fin s → F)), U ≤ LinearMap.range T →
      G T a x k U ≤ (Fintype.card F : ℝ) ^ (s * k) * H a x R k (finrank F U) := by
  classical
  induction k with
  | zero =>
    intro U hU
    simp only [G, H]
    simp
    rw [Set.range_eq_empty, Submodule.span_empty, sup_bot_eq]
  | succ k ih =>
    intro U hU
    rw [G_succ]
    set q : ℝ := (Fintype.card F : ℝ) with hq
    set d := finrank F U with hd
    have hdR : d ≤ R := hR ▸ Submodule.finrank_mono hU
    have hRs : R ≤ s := by
      rw [← hR]
      exact (LinearMap.finrank_range_le T).trans (by simp)
    have hstep : ∀ b0 : Fin s → F, G T a x k (U ⊔ F ∙ T b0) ≤
        q ^ (s * k) * (if T b0 ∈ U then H a x R k d else H a x R k (d + 1)) := by
      intro b0
      have hle : U ⊔ F ∙ T b0 ≤ LinearMap.range T :=
        sup_le hU ((Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_range_self T b0))
      by_cases hb : T b0 ∈ U
      · rw [if_pos hb]
        have : U ⊔ F ∙ T b0 = U := sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hb)
        rw [this]; exact ih U hU
      · rw [if_neg hb]
        have h1 := ih _ hle
        rwa [finrank_sup_singleton U (T b0) hb] at h1
    have hcard : (Nat.card {b : Fin s → F // T b ∈ U} : ℝ) = q ^ s * x ^ (R - d) := by
      rw [natCard_comap T U hU]
      have hker : finrank F (LinearMap.ker T) = s - R := by
        have := LinearMap.finrank_range_add_finrank_ker T
        rw [hR, Module.finrank_fin_fun] at this
        omega
      rw [hker]
      push_cast
      have hqx : x ^ (R - d) * q ^ (R - d) = 1 := by rw [← mul_pow, hxq, one_pow]
      have : q ^ s = q ^ (s - R + d) * q ^ (R - d) := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc, mul_comm (q ^ (R - d)), hqx, mul_one]
    have hsum : ∑ b0 : Fin s → F, (if T b0 ∈ U then H a x R k d else 0) =
        (Nat.card {b : Fin s → F // T b ∈ U} : ℝ) * H a x R k d := by
      classical
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    have hcardU : (Finset.univ : Finset (Fin s → F)).card = (Fintype.card F) ^ s := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    calc ∑ b0, G T a x k (U ⊔ F ∙ T b0)
        ≤ ∑ b0 : Fin s → F,
            q ^ (s * k) * (if T b0 ∈ U then H a x R k d else H a x R k (d + 1)) :=
          Finset.sum_le_sum (fun b0 _ => hstep b0)
      _ ≤ ∑ b0 : Fin s → F,
            q ^ (s * k) * ((if T b0 ∈ U then H a x R k d else 0) + H a x R k (d + 1)) := by
          refine Finset.sum_le_sum (fun b0 _ => ?_)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          split_ifs
          · linarith [H_nonneg a x R k (d + 1) hx0]
          · linarith
      _ = q ^ (s * k) * ((Nat.card {b : Fin s → F // T b ∈ U} : ℝ) * H a x R k d +
            q ^ s * H a x R k (d + 1)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum, Finset.sum_const, hcardU,
            nsmul_eq_mul]
          push_cast
          ring
      _ = q ^ (s * (k + 1)) * (x ^ (R - d) * H a x R k d + H a x R k (d + 1)) := by
          rw [hcard]; ring
      _ ≤ q ^ (s * (k + 1)) * H a x R (k + 1) d :=
          mul_le_mul_of_nonneg_left (H_pascal a x R k d hx0 hx1) (by positivity)

end Peel


section Numeric

lemma int_ineq (ℓ R j : ℕ) (hR : 1 ≤ R) (hj : j ≤ ℓ) :
    ℓ + 2 * (ℓ * min ℓ R) ≤ 4 * ((ℓ - j) * (R - 0 - j) + ℓ * (0 + j)) := by
  simp only [Nat.sub_zero, zero_add]
  rcases le_or_gt j R with hjR | hjR
  · obtain ⟨p, rfl⟩ : ∃ p, ℓ = j + p := ⟨ℓ - j, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, R = j + t := ⟨R - j, by omega⟩
    simp only [Nat.add_sub_cancel_left]
    rcases le_total p t with hpt | hpt
    · obtain ⟨w, rfl⟩ : ∃ w, t = p + w := ⟨t - p, by omega⟩
      rw [min_eq_left (by omega)]
      nlinarith [Nat.le_mul_self p, Nat.le_mul_self j]
    · obtain ⟨w, rfl⟩ : ∃ w, p = t + w := ⟨p - t, by omega⟩
      rw [min_eq_right (by omega)]
      have h1 : 1 ≤ j + t := hR
      nlinarith [Nat.le_mul_self t, Nat.le_mul_self j, Nat.mul_le_mul_left w h1]
  · have h0 : R - j = 0 := by omega
    rw [h0, mul_zero, zero_add, min_eq_right (by omega)]
    have h1 : R + 1 ≤ j := hjR
    nlinarith [Nat.mul_le_mul_left ℓ h1]

lemma H_final (q : ℝ) (hq : 16 ≤ q) (ℓ R : ℕ) (hR : 1 ≤ R) :
    H ℓ q⁻¹ R ℓ 0 ≤ q ^ (-((ℓ * min ℓ R : ℕ) : ℝ) / 2) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have h2 : (2:ℝ) ^ ℓ ≤ q ^ ((ℓ : ℝ) / 4) := by
    have h16 : (16:ℝ) ^ ((ℓ : ℝ) / 4) = (2:ℝ) ^ ℓ := by
      rw [show (16:ℝ) = (2:ℝ) ^ ((4:ℕ):ℝ) by rw [Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      rw [show ((4:ℕ):ℝ) * ((ℓ:ℝ) / 4) = (ℓ:ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [← h16]
    exact Real.rpow_le_rpow (by norm_num) hq (by positivity)
  have hterm : ∀ j ∈ Finset.range (ℓ + 1),
      (ℓ.choose j : ℝ) * q⁻¹ ^ ((ℓ - j) * (R - 0 - j) + ℓ * (0 + j)) ≤
        (ℓ.choose j : ℝ) * (((2:ℝ) ^ ℓ)⁻¹ * q ^ (-((ℓ * min ℓ R : ℕ) : ℝ) / 2)) := by
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hjl : j ≤ ℓ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    set e := (ℓ - j) * (R - 0 - j) + ℓ * (0 + j) with he
    have hint : (ℓ : ℝ) + 2 * ((ℓ * min ℓ R : ℕ) : ℝ) ≤ 4 * (e : ℝ) := by
      exact_mod_cast int_ineq ℓ R j hR hjl
    have h3 : q⁻¹ ^ e = q ^ (-(e : ℝ)) := by
      rw [Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]
    rw [h3, le_inv_mul_iff₀ (by positivity)]
    calc (2:ℝ) ^ ℓ * q ^ (-(e : ℝ)) ≤ q ^ ((ℓ : ℝ) / 4) * q ^ (-(e : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = q ^ ((ℓ : ℝ) / 4 + -(e : ℝ)) := (Real.rpow_add hq0 _ _).symm
      _ ≤ q ^ (-((ℓ * min ℓ R : ℕ) : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  unfold H
  calc ∑ j ∈ Finset.range (ℓ + 1), (ℓ.choose j : ℝ) * q⁻¹ ^ ((ℓ - j) * (R - 0 - j) + ℓ * (0 + j))
      ≤ ∑ j ∈ Finset.range (ℓ + 1),
          (ℓ.choose j : ℝ) * (((2:ℝ) ^ ℓ)⁻¹ * q ^ (-((ℓ * min ℓ R : ℕ) : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (ℓ + 1), (ℓ.choose j : ℝ)) *
          (((2:ℝ) ^ ℓ)⁻¹ * q ^ (-((ℓ * min ℓ R : ℕ) : ℝ) / 2)) := by
        rw [Finset.sum_mul]
    _ = q ^ (-((ℓ * min ℓ R : ℕ) : ℝ) / 2) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end Numeric

section Connect

variable {F : Type} [Field F] [Fintype F]

lemma rank_mul_eq {s ℓ : ℕ} (N' : Matrix (Fin s) (Fin s) F) (B : Matrix (Fin s) (Fin ℓ) F) :
    (N' * B).rank =
      finrank F ↥(Submodule.span F (Set.range (fun j => N'.mulVecLin (Bᵀ j)))) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  congr 3

lemma count_le {s ℓ : ℕ} (N' : Matrix (Fin s) (Fin s) F) (R : ℕ) (hR : N'.rank = R) :
    (Nat.card {AB : Matrix (Fin s) (Fin ℓ) F × Matrix (Fin s) (Fin ℓ) F //
        AB.1.transpose * N' * AB.2 = 0} : ℝ) ≤
      (Fintype.card F : ℝ) ^ (2 * s * ℓ) * H ℓ (Fintype.card F : ℝ)⁻¹ R ℓ 0 := by
  rw [card_pairs]
  set q : ℝ := (Fintype.card F : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set x := q⁻¹ with hx
  have hxq : x * q = 1 := inv_mul_cancel₀ hq0.ne'
  have hx0 : 0 ≤ x := inv_nonneg.2 hq0.le
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
  set T := N'.mulVecLin with hT
  have hTR : finrank F (LinearMap.range T) = R := hR
  have hterm : ∀ B : Matrix (Fin s) (Fin ℓ) F,
      q ^ (ℓ * (s - (N' * B).rank)) = q ^ (ℓ * s) * x ^ (ℓ * (N' * B).rank) := by
    intro B
    have hr : (N' * B).rank ≤ s := by simpa using Matrix.rank_le_card_height (N' * B)
    have : q ^ (ℓ * s) = q ^ (ℓ * (s - (N' * B).rank)) * q ^ (ℓ * (N' * B).rank) := by
      rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hr]
    rw [this, mul_assoc, ← mul_pow, mul_comm q x, hxq, one_pow, mul_one]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hG : ∑ B : Matrix (Fin s) (Fin ℓ) F, x ^ (ℓ * (N' * B).rank) = G T ℓ x ℓ ⊥ := by
    unfold G
    let e : Matrix (Fin s) (Fin ℓ) F ≃ (Fin ℓ → Fin s → F) :=
      { toFun := fun B => Bᵀ
        invFun := fun b => (Matrix.of b)ᵀ
        left_inv := fun B => by ext; rfl
        right_inv := fun b => by ext; rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [rank_mul_eq, bot_sup_eq]
    rfl
  rw [hG]
  have hGle := G_le T ℓ x R hTR hx0 hx1 hxq ℓ ⊥ bot_le
  rw [finrank_bot] at hGle
  calc q ^ (ℓ * s) * G T ℓ x ℓ ⊥ ≤ q ^ (ℓ * s) * (q ^ (s * ℓ) * H ℓ x R ℓ 0) :=
        mul_le_mul_of_nonneg_left hGle (by positivity)
    _ = q ^ (2 * s * ℓ) * H ℓ x R ℓ 0 := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        ring

end Connect

end P2M_48bf4133

theorem solution (F : Type) [Field F] [Fintype F] (hq : 16 ≤ Fintype.card F)
    (s ℓ k R : ℕ) (N : Matrix (Fin s) (Fin s) ℤ)
    (hN : ∀ i j, N i j = -1 ∨ N i j = 0 ∨ N i j = 1)
    (habove : nnzAboveDiag N ≤ k)
    (hrow : ∀ i, (rowNnz N i : ℝ) ≤ 10 * Real.sqrt k)
    (hcol : ∀ j, (colNnz N j : ℝ) ≤ 10 * Real.sqrt k)
    (hrank : (N.map (Int.cast : ℤ → F)).rank = R) (hR : 1 ≤ R) :
    (Nat.card {AB : Matrix (Fin s) (Fin ℓ) F × Matrix (Fin s) (Fin ℓ) F //
        AB.1.transpose * N.map (Int.cast : ℤ → F) * AB.2 = 0} : ℝ) /
        (Fintype.card F : ℝ) ^ (2 * s * ℓ) ≤
      (Fintype.card F : ℝ) ^ (-((ℓ * min ℓ R : ℕ) : ℝ) / 2) := by
  have hq0 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hq16 : (16 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  rw [div_le_iff₀ (by positivity)]
  calc (Nat.card {AB : Matrix (Fin s) (Fin ℓ) F × Matrix (Fin s) (Fin ℓ) F //
        AB.1.transpose * N.map (Int.cast : ℤ → F) * AB.2 = 0} : ℝ)
      ≤ (Fintype.card F : ℝ) ^ (2 * s * ℓ) * P2M_48bf4133.H ℓ (Fintype.card F : ℝ)⁻¹ R ℓ 0 :=
        P2M_48bf4133.count_le _ R hrank
    _ ≤ (Fintype.card F : ℝ) ^ (2 * s * ℓ) *
          (Fintype.card F : ℝ) ^ (-((ℓ * min ℓ R : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (P2M_48bf4133.H_final _ hq16 ℓ R hR) (by positivity)
    _ = (Fintype.card F : ℝ) ^ (-((ℓ * min ℓ R : ℕ) : ℝ) / 2) *
          (Fintype.card F : ℝ) ^ (2 * s * ℓ) := mul_comm _ _
