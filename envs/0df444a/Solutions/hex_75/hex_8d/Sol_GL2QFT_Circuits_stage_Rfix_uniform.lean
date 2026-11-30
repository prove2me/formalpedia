-- Prove2me | solution 1 for GL2QFT.Circuits.stage_Rfix_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T01:58:44.78202+00:00
-- url     : https://prove2.me/submissions/c605e5ba-9b09-475e-af19-5762b36a5603
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_91.hex_79.Thm_GL2QFT_Circuits_rfixSort_uniform
import Theorems.hex_85.hex_ed.Thm_GL2QFT_Circuits_rfixRead_uniform
import Theorems.hex_d1.hex_12.Thm_GL2QFT_Circuits_rfixLocalGate_uniform
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
-- The orbit tag and its column identities adapt the verified canonMbr_Rfix_valid proof.
-- The code-injectivity lemmas adapt the verified totalA_hard_out_uniform proof.
-- The isometry estimates adapt dmitry's earlier Mackey encoder submission (Apache-2.0).
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.FieldData GL2QFT.Circuits.LabelFixing
  GL2QFT.Supplement GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity
open scoped Matrix ComplexConjugate
namespace LabelFixingVerification

private lemma q_pos (D : FieldData) : 0 < D.q := by
  have := D.one_lt_q
  omega

private lemma q_sq_sub_one_eq_mul (D : FieldData) :
    D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
  have hq := D.one_lt_q
  zify [hq.le, show 1 ≤ D.q ^ 2 by nlinarith]
  ring

private lemma isqrt_conj (x : ℝ) : star (isqrt x) = isqrt x := by simp [isqrt]

private lemma isqrt_mul_self {x : ℝ} (hx : 0 ≤ x) : isqrt x * isqrt x = (x : ℂ)⁻¹ := by
  simp only [isqrt]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hx, Complex.ofReal_inv]

private lemma lab2_mul_q_sq (D : FieldData) (k : D.Lab2) :
    (D.q : D.Lab2) * ((D.q : D.Lab2) * k) = k := by
  have hq2 : (D.q : D.Lab2) * (D.q : D.Lab2) = 1 := by
    have hmod : D.q * D.q ≡ 1 [MOD (D.q ^ 2 - 1)] := by
      rw [Nat.modEq_iff_dvd]; refine ⟨-1, ?_⟩
      have hq : 1 < D.q := D.one_lt_q; have hq2' : 1 ≤ D.q ^ 2 := by nlinarith
      zify [hq2']; ring
    rw [← Nat.cast_mul, ← Nat.cast_one (R := D.Lab2)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [← mul_assoc, hq2, one_mul]

private lemma lab2_fixed_iff_dvd (D : FieldData) (hq : 2 < D.q) (k : D.Lab2) :
    (D.q : D.Lab2) * k = k ↔ D.q + 1 ∣ k.val := by
  have hq1 : 1 ≤ D.q := by omega
  have hsub : ((D.q - 1 : ℕ) : D.Lab2) * k = (D.q : D.Lab2) * k - k := by
    rw [Nat.cast_sub hq1, Nat.cast_one, sub_mul, one_mul]
  constructor
  · intro heq
    have h0 : ((D.q - 1 : ℕ) : D.Lab2) * k = 0 := by rw [hsub, heq, sub_self]
    rw [← ZMod.natCast_zmod_val k, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    conv_lhs at h0 => rw [q_sq_sub_one_eq_mul, mul_comm]
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < D.q - 1)).mp h0
  · rintro ⟨m, hm⟩
    rw [← sub_eq_zero, ← hsub, ← ZMod.natCast_zmod_val k, hm, ← Nat.cast_mul,
      show (D.q - 1) * ((D.q + 1) * m) = (D.q ^ 2 - 1) * m by rw [q_sq_sub_one_eq_mul]; ring,
      ZMod.natCast_eq_zero_iff]
    exact ⟨m, rfl⟩

private def pairVec {T : Type} (x y : T) (vx vy : ℂ) (o : T) : ℂ :=
  (if o = x then vx else 0) + (if o = y then vy else 0)

private def coeffL (D : FieldData) : RFixBlock D → Bool → ℂ
  | .inl _, false => (Real.sqrt (((D.q : ℝ) + 1) / (2 * D.q)) : ℂ)
  | .inl _, true => (Real.sqrt (((D.q : ℝ) - 1) / (2 * D.q)) : ℂ)
  | .inr _, _ => FieldData.isqrt 2

private def coeffR (D : FieldData) : RFixBlock D → Bool → ℂ
  | .inl _, false => (Real.sqrt (((D.q : ℝ) - 1) / (2 * D.q)) : ℂ)
  | .inl _, true => -(Real.sqrt (((D.q : ℝ) + 1) / (2 * D.q)) : ℂ)
  | .inr _, false => FieldData.isqrt 2
  | .inr _, true => -FieldData.isqrt 2

private lemma coeff_orth (D : FieldData) (hq : 2 < D.q) (b : RFixBlock D) (p₁ p₂ : Bool) :
    star (coeffL D b p₁) * coeffL D b p₂ + star (coeffR D b p₁) * coeffR D b p₂ =
      if p₁ = p₂ then 1 else 0 := by
  have hq0 : (0 : ℝ) < D.q := by exact_mod_cast q_pos D
  have hqc : (D.q : ℂ) ≠ 0 := by exact_mod_cast (q_pos D).ne'
  have hq1 : (0 : ℝ) ≤ (D.q : ℝ) - 1 := by
    have : (2 : ℝ) < D.q := by exact_mod_cast hq
    linarith
  have hq2 : (0 : ℝ) ≤ (D.q : ℝ) + 1 := by linarith
  have hsq_plus : (Real.sqrt (((D.q : ℝ) + 1) / (2 * D.q)) : ℂ) *
      (Real.sqrt (((D.q : ℝ) + 1) / (2 * D.q)) : ℂ) =
      ((((D.q : ℝ) + 1) / (2 * D.q) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hq2 (by linarith))]
  have hsq_minus : (Real.sqrt (((D.q : ℝ) - 1) / (2 * D.q)) : ℂ) *
      (Real.sqrt (((D.q : ℝ) - 1) / (2 * D.q)) : ℂ) =
      ((((D.q : ℝ) - 1) / (2 * D.q) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hq1 (by linarith))]
  have hisq2 : star (FieldData.isqrt 2) * FieldData.isqrt 2 = (2 : ℂ)⁻¹ := by
    rw [isqrt_conj, isqrt_mul_self (by norm_num)]; norm_num
  rcases b with δ | ab | k
  · cases p₁ <;> cases p₂ <;> simp only [coeffL, coeffR]
    · rw [if_true]; simp only [Complex.star_def, Complex.conj_ofReal, hsq_plus, hsq_minus]
      push_cast; field_simp [hqc]; ring
    · rw [if_neg (by decide)]; simp only [Complex.star_def, Complex.conj_ofReal]; ring
    · rw [if_neg (by decide)]; simp only [Complex.star_def, map_neg, Complex.conj_ofReal]; ring
    · rw [if_true]; simp only [star_neg, Complex.star_def, Complex.conj_ofReal, mul_neg, neg_mul,
        neg_neg, hsq_minus, hsq_plus]
      push_cast; field_simp [hqc]; ring
  · cases p₁ <;> cases p₂ <;> simp only [coeffL, coeffR, star_neg]
    · rw [if_true]; rw [hisq2]; norm_num
    · rw [if_neg (by decide)]; ring
    · rw [if_neg (by decide)]; ring
    · rw [if_true]; rw [mul_neg, neg_mul, neg_neg, hisq2]; norm_num
  · cases p₁ <;> cases p₂ <;> simp only [coeffL, coeffR, star_neg]
    · rw [if_true]; rw [hisq2]; norm_num
    · rw [if_neg (by decide)]; ring
    · rw [if_neg (by decide)]; ring
    · rw [if_true]; rw [mul_neg, neg_mul, neg_neg, hisq2]; norm_num

private lemma rfix_inl_spec (D : FieldData) (γ : D.Lab) (δ : D.Lab) (o : D.Irr ⊕ D.Irr) :
    canonRfix D γ o (.inl δ) =
      let bp := rfixTag D γ (.inl δ)
      pairVec (blockLeft bp.1) (blockRight bp.1) (coeffL D bp.1 bp.2) (coeffR D bp.1 bp.2) o := by
  by_cases heq : δ = γ - δ
  · simp only [canonRfix, Matrix.of_apply, rfixTag, if_pos heq, blockLeft, blockRight, coeffL, coeffR]
    rfl
  · by_cases hlt : δ.val < (γ - δ).val
    · simp only [canonRfix, Matrix.of_apply, rfixTag, if_neg heq, dif_pos hlt,
        blockLeft, blockRight, coeffL, coeffR]
      rfl
    · have hgt : (γ - δ).val < δ.val := by
        have hne : δ.val ≠ (γ - δ).val := fun h => heq (ZMod.val_injective _ h)
        omega
      simp only [canonRfix, Matrix.of_apply, rfixTag, if_neg heq, dif_neg hlt, dif_pos hgt,
        blockLeft, blockRight, coeffL, coeffR]
      rfl

private lemma rfix_inr_spec (D : FieldData) (hq : 2 < D.q) (γ : D.Lab)
    (θ : {θ : D.Lab2 // D.restrLab θ = γ}) (o : D.Irr ⊕ D.Irr) :
    canonRfix D γ o (.inr θ) =
      let bp := rfixTag D γ (.inr θ)
      pairVec (blockLeft bp.1) (blockRight bp.1) (coeffL D bp.1 bp.2) (coeffR D bp.1 bp.2) o := by
  by_cases hdvd : D.q + 1 ∣ θ.1.val
  · simp only [canonRfix, Matrix.of_apply, rfixTag, if_pos hdvd, blockLeft, blockRight, coeffL, coeffR]
    rfl
  · by_cases hcusp1 : D.IsCuspLabel θ.1
    · simp only [canonRfix, Matrix.of_apply, rfixTag, if_neg hdvd, dif_pos hcusp1,
        blockLeft, blockRight, coeffL, coeffR]
      rfl
    · have hle : ((D.q : D.Lab2) * θ.1).val ≤ θ.1.val := by
        by_contra hgt
        push Not at hgt
        exact hcusp1 ⟨hdvd, hgt.le⟩
      have hndvd2 : ¬ (D.q + 1 ∣ ((D.q : D.Lab2) * θ.1).val) := by
        intro h2
        have hfix := (lab2_fixed_iff_dvd D hq _).mpr h2
        rw [lab2_mul_q_sq] at hfix
        exact hdvd ((lab2_fixed_iff_dvd D hq θ.1).mp hfix.symm)
      have hle2 : ((D.q : D.Lab2) * θ.1).val ≤ ((D.q : D.Lab2) * ((D.q : D.Lab2) * θ.1)).val := by
        rw [lab2_mul_q_sq]; exact hle
      have hcusp2 : D.IsCuspLabel ((D.q : D.Lab2) * θ.1) := ⟨hndvd2, hle2⟩
      simp only [canonRfix, Matrix.of_apply, rfixTag, if_neg hdvd, dif_neg hcusp1, dif_pos hcusp2,
        blockLeft, blockRight, coeffL, coeffR]
      rfl

private lemma rfixTag_inr_dvd_eq (D : FieldData) (γ : D.Lab)
    {θ : {θ : D.Lab2 // D.restrLab θ = γ}} (hd : D.q + 1 ∣ θ.1.val) :
    (((D.q + 1) * (((θ.1.val / (D.q + 1) : ℕ) : D.Lab)).val : ℕ) : D.Lab2) = θ.1 := by
  have hlt : θ.1.val / (D.q + 1) < D.q - 1 := by
    have hθlt : θ.1.val < (D.q + 1) * (D.q - 1) := by rw [← q_sq_sub_one_eq_mul]; exact ZMod.val_lt θ.1
    exact Nat.div_lt_of_lt_mul hθlt
  have hval : (((θ.1.val / (D.q + 1) : ℕ) : D.Lab)).val = θ.1.val / (D.q + 1) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hval, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]

private lemma rfixTag_inr_cusp (D : FieldData) (hq : 2 < D.q) (γ : D.Lab)
    (θ : {θ : D.Lab2 // D.restrLab θ = γ}) (hd : ¬ D.q + 1 ∣ θ.1.val) :
    (∃ hc1 : D.IsCuspLabel θ.1, rfixTag D γ (.inr θ) = (.inr (.inr ⟨θ.1, hc1⟩), false)) ∨
    (∃ hc2 : D.IsCuspLabel ((D.q : D.Lab2) * θ.1),
      rfixTag D γ (.inr θ) = (.inr (.inr ⟨(D.q : D.Lab2) * θ.1, hc2⟩), true)) := by
  by_cases hc1 : D.IsCuspLabel θ.1
  · left; exact ⟨hc1, by simp [rfixTag, hd, hc1]⟩
  · right
    have hle : ((D.q : D.Lab2) * θ.1).val ≤ θ.1.val := by
      by_contra hgt; push Not at hgt; exact hc1 ⟨hd, hgt.le⟩
    have hndvd2 : ¬ (D.q + 1 ∣ ((D.q : D.Lab2) * θ.1).val) := by
      intro h2; have hfix := (lab2_fixed_iff_dvd D hq _).mpr h2
      rw [lab2_mul_q_sq] at hfix; exact hd ((lab2_fixed_iff_dvd D hq θ.1).mp hfix.symm)
    have hc2 : D.IsCuspLabel ((D.q : D.Lab2) * θ.1) := ⟨hndvd2, by rw [lab2_mul_q_sq]; exact hle⟩
    exact ⟨hc2, by simp [rfixTag, hd, hc1, hc2]⟩

private lemma rfixTag_injective (D : FieldData) (hq : 2 < D.q) (γ : D.Lab) :
    Function.Injective (rfixTag D γ) := by
  intro i₁ i₂ h
  rcases i₁ with δ₁ | θ₁ <;> rcases i₂ with δ₂ | θ₂
  · by_cases heq1 : δ₁ = γ - δ₁ <;> by_cases heq2 : δ₂ = γ - δ₂
    · simp only [rfixTag, if_pos heq1, if_pos heq2, Prod.mk.injEq, Sum.inl.injEq, and_true] at h
      rw [h]
    · exfalso
      simp only [rfixTag, if_pos heq1, if_neg heq2] at h
      split_ifs at h with hlt2 hgt2
      · simp at h
      · simp at h
      · have hne : δ₂.val ≠ (γ - δ₂).val := fun hv => heq2 (ZMod.val_injective _ hv)
        omega
    · exfalso
      simp only [rfixTag, if_neg heq1, if_pos heq2] at h
      split_ifs at h with hlt1 hgt1
      · simp at h
      · simp at h
      · have hne : δ₁.val ≠ (γ - δ₁).val := fun hv => heq1 (ZMod.val_injective _ hv)
        omega
    · simp only [rfixTag, if_neg heq1, if_neg heq2] at h
      by_cases hlt1 : δ₁.val < (γ - δ₁).val <;> by_cases hlt2 : δ₂.val < (γ - δ₂).val
      · simp only [dif_pos hlt1, dif_pos hlt2, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq,
          Subtype.mk.injEq, Prod.mk.injEq, and_true] at h
        rw [h.1]
      · have hgt2 : (γ - δ₂).val < δ₂.val := by
          have hne : δ₂.val ≠ (γ - δ₂).val := fun hv => heq2 (ZMod.val_injective _ hv)
          omega
        simp [dif_pos hlt1, dif_neg hlt2, dif_pos hgt2] at h
      · have hgt1 : (γ - δ₁).val < δ₁.val := by
          have hne : δ₁.val ≠ (γ - δ₁).val := fun hv => heq1 (ZMod.val_injective _ hv)
          omega
        simp [dif_neg hlt1, dif_pos hgt1, dif_pos hlt2] at h
      · have hgt1 : (γ - δ₁).val < δ₁.val := by
          have hne : δ₁.val ≠ (γ - δ₁).val := fun hv => heq1 (ZMod.val_injective _ hv)
          omega
        have hgt2 : (γ - δ₂).val < δ₂.val := by
          have hne : δ₂.val ≠ (γ - δ₂).val := fun hv => heq2 (ZMod.val_injective _ hv)
          omega
        simp only [dif_neg hlt1, dif_pos hgt1, dif_neg hlt2, dif_pos hgt2, Prod.mk.injEq,
          Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq, and_true] at h
        rw [h.2]
  · exfalso
    have hsnd : (rfixTag D γ (.inl δ₁)).2 = (rfixTag D γ (.inr θ₂)).2 := congrArg Prod.snd h
    have hfst : (rfixTag D γ (.inl δ₁)).1 = (rfixTag D γ (.inr θ₂)).1 := congrArg Prod.fst h
    by_cases hd2 : D.q + 1 ∣ θ₂.1.val
    · have h2 : (rfixTag D γ (.inr θ₂)).2 = true := by simp [rfixTag, hd2]
      rw [h2] at hsnd
      simp only [rfixTag] at hsnd hfst
      split_ifs at hsnd hfst <;> simp at hsnd hfst
    · rcases rfixTag_inr_cusp D hq γ θ₂ hd2 with ⟨hc2, ht2⟩ | ⟨hc2, ht2⟩ <;>
        rw [ht2] at hfst hsnd <;> simp only [rfixTag] at hfst hsnd <;>
        split_ifs at hfst hsnd <;> simp at hfst hsnd
  · exfalso
    have hsnd : (rfixTag D γ (.inr θ₁)).2 = (rfixTag D γ (.inl δ₂)).2 := congrArg Prod.snd h
    have hfst : (rfixTag D γ (.inr θ₁)).1 = (rfixTag D γ (.inl δ₂)).1 := congrArg Prod.fst h
    by_cases hd1 : D.q + 1 ∣ θ₁.1.val
    · have h1 : (rfixTag D γ (.inr θ₁)).2 = true := by simp [rfixTag, hd1]
      rw [h1] at hsnd
      simp only [rfixTag] at hsnd hfst
      split_ifs at hsnd hfst <;> simp at hsnd hfst
    · rcases rfixTag_inr_cusp D hq γ θ₁ hd1 with ⟨hc1, ht1⟩ | ⟨hc1, ht1⟩ <;>
        rw [ht1] at hfst hsnd <;> simp only [rfixTag] at hfst hsnd <;>
        split_ifs at hfst hsnd <;> simp at hfst hsnd
  · by_cases hd1 : D.q + 1 ∣ θ₁.1.val <;> by_cases hd2 : D.q + 1 ∣ θ₂.1.val
    · have hp1 := rfixTag_inr_dvd_eq D γ hd1
      have hp2 := rfixTag_inr_dvd_eq D γ hd2
      simp only [rfixTag, if_pos hd1, if_pos hd2, Prod.mk.injEq, Sum.inl.injEq, and_true] at h
      congr 1; apply Subtype.ext
      rw [← hp1, ← hp2, h]
    · exfalso
      have h1 : rfixTag D γ (.inr θ₁) = (.inl ((θ₁.1.val / (D.q + 1) : ℕ) : D.Lab), true) := by
        simp [rfixTag, hd1]
      rw [h1] at h
      rcases rfixTag_inr_cusp D hq γ θ₂ hd2 with ⟨hc2, ht2⟩ | ⟨hc2, ht2⟩ <;>
        rw [ht2] at h <;> simp at h
    · exfalso
      have h2 : rfixTag D γ (.inr θ₂) = (.inl ((θ₂.1.val / (D.q + 1) : ℕ) : D.Lab), true) := by
        simp [rfixTag, hd2]
      rw [h2] at h
      rcases rfixTag_inr_cusp D hq γ θ₁ hd1 with ⟨hc1, ht1⟩ | ⟨hc1, ht1⟩ <;>
        rw [ht1] at h <;> simp at h
    · rcases rfixTag_inr_cusp D hq γ θ₁ hd1 with ⟨hc1, ht1⟩ | ⟨hc1, ht1⟩ <;>
        rcases rfixTag_inr_cusp D hq γ θ₂ hd2 with ⟨hc2, ht2⟩ | ⟨hc2, ht2⟩
      · rw [ht1, ht2] at h
        simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq, and_true] at h
        exact congrArg Sum.inr (Subtype.ext h)
      · rw [ht1, ht2] at h; simp at h
      · rw [ht1, ht2] at h; simp at h
      · rw [ht1, ht2] at h
        simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq, and_true] at h
        have hqmul := congrArg (fun x : D.Lab2 => (D.q : D.Lab2) * x) h
        rw [lab2_mul_q_sq, lab2_mul_q_sq] at hqmul
        exact congrArg Sum.inr (Subtype.ext hqmul)

lemma four_le_labW (D : FieldData) (hq : 2 < D.q) : 4 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 3 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 3 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  nlinarith

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW :=
  (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl

lemma packNat_inj {m W : ℕ} {v₁ v₂ : Fin m → ℕ}
    (h₁ : ∀ j, v₁ j < 2 ^ W) (h₂ : ∀ j, v₂ j < 2 ^ W)
    (heq : packNat m W v₁ = packNat m W v₂) : v₁ = v₂ := by
  funext j
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < W
  · have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    have hidx : j.val * W + k < m * W := by
      have hj : j.val + 1 ≤ m := j.isLt
      calc j.val * W + k < j.val * W + W := Nat.add_lt_add_left hk _
        _ = (j.val + 1) * W := by ring
        _ ≤ m * W := Nat.mul_le_mul_right W hj
    have hbit := congrFun heq ⟨j.val * W + k, hidx⟩
    simp only [packNat] at hbit
    have hdiv : (j.val * W + k) / W = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hk, zero_add]
    have hmod : (j.val * W + k) % W = k := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
    simpa [hdiv, hmod] using hbit
  · have hk1 : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1' : v₁ j < 2 ^ k := lt_of_lt_of_le (h₁ j) hk1
    have h2' : v₂ j < 2 ^ k := lt_of_lt_of_le (h₂ j) hk1
    rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2']

lemma irrFields_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.irrFields := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  intro μ₁ μ₂ heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  cases μ₁ with
  | inl α₁ =>
    cases μ₂ with
    | inl α₂ => exact congrArg Sum.inl (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
    | inr μ₂' =>
      cases μ₂' with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
  | inr μ₁' =>
    cases μ₁' with
    | inl α₁ =>
      cases μ₂ with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂' =>
        cases μ₂' with
        | inl α₂ => exact congrArg (fun a => Sum.inr (Sum.inl a)) (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
        | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
    | inr μ₁'' =>
      cases μ₁'' with
      | inl ab₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl ab₂ =>
              have ha := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              have hb := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h2)
              have hp : ab₁.1 = ab₂.1 := Prod.ext ha hb
              exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inl p))) (Subtype.ext hp)
            | inr _ => simp [FieldData.irrFields] at h0
      | inr k₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl _ => simp [FieldData.irrFields] at h0
            | inr k₂ =>
              have hk := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (Subtype.ext hk)

lemma irrFields_lt (D : FieldData) (hq : 2 < D.q) (μ : D.Irr) (i : Fin 3) :
    D.irrFields μ i < 2 ^ D.labW := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hq2_lt : D.q ^ 2 - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  have hlab2_lt : ∀ k : D.Lab2, k.val < 2 ^ D.labW := fun k =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt k) hq2_lt) hpow
  have h4 : 4 ≤ D.labW := four_le_labW D hq
  have h3_lt : 3 < 2 ^ D.labW := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)
  cases μ with
  | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
  | inr μ' =>
    cases μ' with
    | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
    | inr μ'' =>
      cases μ'' with
      | inl ab => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
      | inr k => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab2_lt _

lemma gammaIrrCode_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.gammaIrrCode := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  intro ⟨γ₁, μ₁⟩ ⟨γ₂, μ₂⟩ heq
  have hv := packNat_inj (m := 4) (W := D.labW)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₁ | exact irrFields_lt D hq μ₁ 0 | exact irrFields_lt D hq μ₁ 1 | exact irrFields_lt D hq μ₁ 2)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₂ | exact irrFields_lt D hq μ₂ 0 | exact irrFields_lt D hq μ₂ 1 | exact irrFields_lt D hq μ₂ 2)
    heq
  have hγ : γ₁ = γ₂ := ZMod.val_injective _ (congrFun hv 0)
  have hμ : μ₁ = μ₂ := irrFields_inj D hq (funext fun i => by fin_cases i <;> first | exact congrFun hv 1 | exact congrFun hv 2 | exact congrFun hv 3)
  exact Prod.ext hγ hμ

lemma padTo_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padTo n (m := m)) := by
  intro a b hab
  funext i
  have hi := congrFun hab ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  simpa [padTo, i.isLt] using hi

lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hiso : Φ.conjTranspose * Φ = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
      intro z
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      norm_cast
      exact (Complex.normSq_eq_norm_sq z).symm
    have h_lhs : (∑ i : Y, ‖(WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) i‖ ^ 2) =
        ∑ i : Y, (star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i).re :=
      Finset.sum_congr rfl fun i _ => hnorm _
    have h_rhs : (∑ j : X, ‖ψ j‖ ^ 2) = ∑ j : X, (star (ψ j) * ψ j).re :=
      Finset.sum_congr rfl fun j _ => hnorm _
    rw [h_lhs, h_rhs]
    have hsum : (∑ i : Y, star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i) =
        ∑ j : X, star (ψ j) * ψ j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ x : X, ∑ y : Y, ∑ z : X, star (ψ z) * star (Φ y z) * (Φ y x * ψ x)
          = ∑ x : X, ∑ z : X, (∑ y : Y, star (Φ y z) * Φ y x) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            ring
        _ = ∑ x : X, ∑ z : X, (if z = x then (1 : ℂ) else 0) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro z _
            have hm : (∑ y : Y, star (Φ y z) * Φ y x) = if z = x then 1 else 0 := by
              have h := congrFun (congrFun hiso z) x
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
            rw [hm]
        _ = ∑ x : X, star (ψ x) * ψ x := by
            apply Finset.sum_congr rfl; intro x _
            simp
    have hre := congrArg Complex.re hsum
    simpa [Complex.re_sum] using hre
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq.le

lemma permMat_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) :
    (permMat f).conjTranspose * permMat f = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (f x₁)]
  · by_cases h : x₁ = x₂
    · subst h; simp
    · simp [h]; exact hf.ne h
  · intro y _ hy
    simp [hy]
  · intro hmem; exact absurd (Finset.mem_univ (f x₁)) hmem

private theorem sort_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective (sortInput D) := by
  rintro ⟨γ, x⟩ ⟨δ, y⟩ h
  have hg : γ = δ := congrArg (fun m : Mid D => m.1.1) h
  subst δ
  have hb := congrArg (fun m : Mid D => (m.1.2, m.2)) h
  exact congrArg (Sigma.mk γ) (rfixTag_injective D hq γ hb)

private theorem spec_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective (spectator D) := by
  rintro ⟨γ, b⟩ ⟨δ, c⟩ h
  have hpad : 4 * D.labW ≤ 5 * D.labW := by omega
  have hi := gammaIrrCode_inj D hq (padTo_injective hpad h)
  simpa using hi

private theorem record_inj (D : FieldData) : Function.Injective (record D) := by
  intro a b h
  refine Prod.ext (show a.1 = b.1 from congrArg (fun u : Label D × (Bool × Qubits 1) => u.1) h) ?_
  exact congrArg (fun x : Label D × (Bool × Qubits 1) => x.2.2 0) h

private theorem frame_support (D : FieldData) (x : Mid D) (y : Label D × (Bool × Qubits 1))
    (h : ∀ y' : Mid D, record D y' ≠ y) :
    frameMat (A := Label D) (localGate D) y (record D x) = 0 := by
  rcases x with ⟨k,b⟩
  rcases y with ⟨l,c,u⟩
  by_cases hk : l = k
  · subst l
    have hc : c ≠ isFixed k.2 := by
      rintro rfl
      apply h (k, u 0)
      exact Prod.ext rfl (Prod.ext rfl (funext fun i => congrArg u (Subsingleton.elim 0 i)))
    simp [frameMat, record, localGate, ctrlMat, hc]
  · simp [frameMat, record, hk]

private theorem mix_uniform (h : UniformlyImplementsOn (fun D => 2 < D.q)
    (fun _ => boolAppCode (fun z : Qubits 1 => z)) (fun _ => boolAppCode (fun z : Qubits 1 => z))
    localGate) : UniformlyImplementsOn (fun D => 2 < D.q) midCode midCode mix := by
  obtain ⟨fw, hp, hw⟩ := fieldWidths_poly.2.2.2.2.2
  have framed := uniformlyImplementsOn_frame spectator h spec_inj ⟨fw, hp, fun D _ => hw D⟩
  exact uniformlyImplementsOn_restrict record record framed (fun D _ => record_inj D)
    (fun D _ => record_inj D) (fun D _ => frame_support D)

private lemma mix_apply (D : FieldData) (k l : Label D) (a b : Bool) :
    mix D (k,a) (l,b) = if k = l then (if a then coeffR D l.2 b else coeffL D l.2 b) else 0 := by
  by_cases hk : k = l
  · subst k
    rcases l with ⟨γ, δ | p⟩ <;> cases a <;> cases b <;> rfl
  · simp [mix, frameMat, record, hk]

private lemma mix_iso (D : FieldData) (hq : 2 < D.q) : (mix D).conjTranspose * mix D = 1 := by
  ext ⟨k,a⟩ ⟨l,b⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.conjTranspose_apply, mix_apply]
  by_cases hk : k = l
  · subst l
    simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
    rw [Finset.sum_eq_single k]
    · simpa [add_comm] using coeff_orth D hq k.2 a b
    · intro j _ hj
      simp [hj]
    · simp
  · rw [if_neg (by simpa [hk])]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = k
    · subst j
      simp [hk]
    · simp [hj]

private lemma read_mix_apply (D : FieldData) (g : D.Lab) (o : D.Irr ⊕ D.Irr) (k : Label D) (b : Bool) :
    (permMat (readOutput D) * mix D) (g,o) (k,b) =
      if g = k.1 then
        pairVec (blockLeft k.2) (blockRight k.2) (coeffL D k.2 b) (coeffR D k.2 b) o
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Fintype.sum_bool]
    by_cases hg : g = k.1
    · simp [mix_apply, readOutput, permMat, pairVec, hg, add_comm]
    · simp [mix_apply, readOutput, permMat, hg]
  · intro j _ hj
    simp [Fintype.sum_bool, mix_apply, hj]
  · simp

private lemma mul_sort (D : FieldData) {Y : Type} [Fintype Y] (A : Matrix Y (Mid D) ℂ)
    (y : Y) (x : BranchPair D) :
    (A * permMat (sortInput D)) y x = A y (sortInput D x) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (sortInput D x)]
  · simp [permMat]
  · intro j _ hj; simp [permMat, hj]
  · simp

private lemma factor (D : FieldData) (hq : 2 < D.q) :
    (permMat (readOutput D) * mix D) * permMat (sortInput D) =
      Matrix.of fun (out : D.Lab × (D.Irr ⊕ D.Irr)) (inp : BranchPair D) =>
        if h : out.1 = inp.1 then canonRfix D out.1 out.2
          (cast (congrArg (BranchOut D) h.symm) inp.2) else 0 := by
  ext ⟨γ,o⟩ ⟨δ,x⟩
  rw [mul_sort, read_mix_apply]
  by_cases hg : γ = δ
  · subst δ
    simp only [sortInput, Matrix.of_apply, dif_pos rfl, cast_eq, if_pos rfl]
    cases x with
    | inl a => exact (rfix_inl_spec D γ a o).symm
    | inr a => exact (rfix_inr_spec D hq γ a o).symm
  · simp [sortInput, hg]

theorem main : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => branchPairCode D)
    (fun D => gammaExtCode D) (fun D => Matrix.of fun (out : D.Lab × (D.Irr ⊕ D.Irr))
      (inp : BranchPair D) => if h : out.1 = inp.1 then canonRfix D out.1 out.2
      (cast (congrArg (BranchOut D) h.symm) inp.2) else 0) := by
  have post := uniformlyImplementsOn_seq (mix_uniform rfixLocalGate_uniform) rfixRead_uniform
    (fun D hq => norm_mulVec_le_of_iso (mix D) (mix_iso D hq))
  have allStages := uniformlyImplementsOn_seq rfixSort_uniform post
    (fun D hq => norm_mulVec_le_of_iso _ (permMat_iso _ (sort_inj D hq)))
  exact uniformlyImplementsOn_eq allStages factor

end LabelFixingVerification

theorem solution : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => branchPairCode D) (fun D => gammaExtCode D) (fun D => Matrix.of fun (out : D.Lab × (D.Irr ⊕ D.Irr)) (inp : BranchPair D) => if h : out.1 = inp.1 then canonRfix D out.1 out.2 (cast (congrArg (BranchOut D) h.symm) inp.2) else 0) := LabelFixingVerification.main
