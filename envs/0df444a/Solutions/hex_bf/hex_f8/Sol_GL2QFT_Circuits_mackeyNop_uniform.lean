-- Prove2me | solution 1 for GL2QFT.Circuits.mackeyNop_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T17:34:54.895576+00:00
-- url     : https://prove2.me/submissions/30ec52f6-85a8-475c-909e-d47fdce19af3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_6e.Thm_GL2QFT_Circuits_lemma_6_8_Fplus
import Theorems.hex_e1.hex_25.Thm_GL2QFT_Circuits_lemma_6_8_log_g
import Theorems.hex_ac.hex_4a.Thm_GL2QFT_Circuits_lemma_6_8_Fmult
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint
import Theorems.hex_4a.hex_58.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame_right
import Theorems.hex_bb.hex_31.Thm_GL2QFT_Circuits_uniformlyImplementsOn_sum
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly

set_option autoImplicit false

noncomputable section

open Classical
open scoped ComplexConjugate

namespace GL2QFT_MackeyNop_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

/-! ### Section 1: Field, character, and phi-isometry helpers -/

lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  have hc := Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq)
  rw [hdim, ZMod.card] at hc
  exact hc

lemma card_Fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  have hdim : Module.finrank D.Fq D.Fq2 = 2 := by
    rw [(AdjoinRoot.powerBasis' D.F_monic).finrank, AdjoinRoot.powerBasis'_dim, D.F_deg]
  have hc := Module.card_eq_pow_finrank (K := D.Fq) (V := D.Fq2)
  rw [hdim, card_Fq] at hc
  exact hc

lemma card_Fq_units (D : FieldData) : Fintype.card D.Fqˣ = D.q - 1 := by
  rw [Fintype.card_units, card_Fq]

lemma algebraMap_gen (D : FieldData) : algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  unfold FieldData.gen
  have hnorm := @FiniteField.algebraMap_norm_eq_pow D.Fq D.Fq2 _ _ _ _ D.h
  rw [hnorm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_Fq2, card_Fq]
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
    have hq2 : 1 ≤ D.q ^ 2 := Nat.one_le_pow 2 D.q (by omega)
    zify [Nat.le_of_lt hq, hq2]
    ring
  rw [hsq, Nat.mul_div_cancel _ (by omega)]

lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  let f : D.Fq →* D.Fq2 := (algebraMap D.Fq D.Fq2).toMonoidHom
  have hf : Function.Injective f := (algebraMap D.Fq D.Fq2).injective
  rw [← orderOf_injective f hf D.gen]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / ((D.q ^ 2 - 1).gcd (D.q + 1)) = D.q - 1
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q - 1) * (D.q + 1) := by
    have hq2 : 1 ≤ D.q ^ 2 := Nat.one_le_pow 2 D.q (by omega)
    zify [Nat.le_of_lt hq, hq2]
    ring
  rw [hsq, Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega)]

lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro h
  have ho := orderOf_gen D
  rw [h, orderOf_zero] at ho
  have := D.one_lt_q
  omega

def uGen (D : FieldData) : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)

lemma orderOf_uGen (D : FieldData) : orderOf (uGen D) = D.q - 1 := by
  rw [← orderOf_injective (Units.coeHom D.Fq) Units.val_injective (uGen D)]
  exact orderOf_gen D

lemma exists_pow_gen (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : ∃ n : ℕ, D.gen ^ n = x := by
  let u := uGen D
  let φ : Fin (D.q - 1) → D.Fqˣ := fun k => u ^ k.val
  have hinj : Function.Injective φ := by
    intro i j hij
    have heq : u ^ i.val = u ^ j.val := hij
    rw [pow_eq_pow_iff_modEq, orderOf_uGen] at heq
    change i.val % (D.q - 1) = j.val % (D.q - 1) at heq
    ext
    rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at heq
  have hcard : Fintype.card (Fin (D.q - 1)) = Fintype.card D.Fqˣ := by
    rw [Fintype.card_fin, card_Fq_units]
  have hbij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  obtain ⟨k, hk⟩ := hbij.2 (Units.mk0 x hx)
  exact ⟨k.val, by simpa [φ, u, uGen] using congrArg Units.val hk⟩

lemma gen_pow_dlog (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.gen ^ D.dlog x = x := by
  unfold FieldData.dlog
  rw [dif_pos (exists_pow_gen D hx)]
  exact Nat.find_spec (exists_pow_gen D hx)

def labEquivUnits (D : FieldData) : D.Lab ≃ D.Fqˣ := by
  let φ : D.Lab → D.Fqˣ := fun k => (uGen D) ^ k.val
  have hinj : Function.Injective φ := by
    intro i j hij
    have hmod : i.val ≡ j.val [MOD orderOf (uGen D)] := pow_eq_pow_iff_modEq.mp hij
    rw [orderOf_uGen D] at hmod
    exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt hmod (ZMod.val_lt i) (ZMod.val_lt j))
  have hcard : Fintype.card D.Lab = Fintype.card D.Fqˣ := by
    rw [ZMod.card, card_Fq_units]
  exact Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)

lemma labEquivUnits_val (D : FieldData) (d : D.Lab) :
    ((labEquivUnits D d : D.Fqˣ) : D.Fq) = D.gen ^ d.val := by
  change (((uGen D) ^ d.val : D.Fqˣ) : D.Fq) = D.gen ^ d.val
  rw [Units.val_pow_eq_pow_val]
  rfl

lemma existsUnique_pow_gen (D : FieldData) {t : D.Fq} (ht : t ≠ 0) :
    ∃! d : D.Lab, D.gen ^ d.val = t := by
  let e := labEquivUnits D
  let tu : D.Fqˣ := Units.mk0 t ht
  refine ⟨e.symm tu, ?_, ?_⟩
  · have h : ((e (e.symm tu) : D.Fqˣ) : D.Fq) = t := by
      rw [e.apply_symm_apply tu]
      rfl
    dsimp only
    rw [← labEquivUnits_val D (e.symm tu)]
    exact h
  · intro d hd
    apply e.injective
    rw [e.apply_symm_apply]
    apply Units.ext
    change ((labEquivUnits D d : D.Fqˣ) : D.Fq) = t
    rw [labEquivUnits_val]
    exact hd

lemma dlog_one (D : FieldData) : D.dlog 1 = 0 := by
  unfold FieldData.dlog
  have h : ∃ n : ℕ, D.gen ^ n = 1 := ⟨0, pow_zero _⟩
  rw [dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (pow_zero _))

lemma dlog_gen (D : FieldData) (hq : 2 < D.q) : D.dlog D.gen = 1 := by
  unfold FieldData.dlog
  have h : ∃ n : ℕ, D.gen ^ n = D.gen := ⟨1, pow_one _⟩
  rw [dif_pos h]
  apply le_antisymm
  · exact Nat.find_min' h (pow_one _)
  · by_contra! hlt
    have h0 : Nat.find h = 0 := by omega
    have hs := Nat.find_spec h
    rw [h0, pow_zero] at hs
    have ho := orderOf_gen D
    rw [← hs, orderOf_one] at ho
    omega

lemma dlog_mul (D : FieldData) {x y : D.Fq} (hx : x ≠ 0) (hy : y ≠ 0) :
    D.dlog (x * y) ≡ D.dlog x + D.dlog y [MOD (D.q - 1)] := by
  have h1 : (uGen D) ^ D.dlog (x * y) = (uGen D) ^ (D.dlog x + D.dlog y) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_add]
    dsimp [uGen]
    rw [gen_pow_dlog D (mul_ne_zero hx hy), gen_pow_dlog D hx, gen_pow_dlog D hy]
  rw [pow_eq_pow_iff_modEq, orderOf_uGen] at h1
  exact h1

lemma dlog_gen_pow (D : FieldData) (k : ℕ) : D.dlog (D.gen ^ k) ≡ k [MOD (D.q - 1)] := by
  have hne : D.gen ^ k ≠ 0 := pow_ne_zero k (gen_ne_zero D)
  have h1 : (uGen D) ^ D.dlog (D.gen ^ k) = (uGen D) ^ k := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    dsimp [uGen]
    exact gen_pow_dlog D hne
  rw [pow_eq_pow_iff_modEq, orderOf_uGen] at h1
  exact h1

lemma exp_mod (m : ℕ) (hm : 0 < m) (a b : ℕ) (h : a ≡ b [MOD m]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (m : ℂ)) := by
  have hm_ne : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have aux : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((n % m : ℕ) : ℂ) / (m : ℂ)) := by
    intro n
    have hdiv : (n : ℂ) / (m : ℂ) = (((n / m : ℕ) : ℤ) : ℂ) + ((n % m : ℕ) : ℂ) / (m : ℂ) := by
      have hnat : (n : ℂ) = ((n / m : ℕ) : ℂ) * (m : ℂ) + ((n % m : ℕ) : ℂ) := by
        exact_mod_cast (Nat.div_add_mod' n m).symm
      rw [hnat, Int.cast_natCast]
      field_simp [hm_ne]
    have harg : 2 * ↑Real.pi * Complex.I * (n : ℂ) / (m : ℂ) =
        (((n / m : ℕ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) +
        2 * ↑Real.pi * Complex.I * ((n % m : ℕ) : ℂ) / (m : ℂ) := by
      calc 2 * ↑Real.pi * Complex.I * (n : ℂ) / (m : ℂ)
          = 2 * ↑Real.pi * Complex.I * ((n : ℂ) / (m : ℂ)) := by ring
        _ = 2 * ↑Real.pi * Complex.I *
              ((((n / m : ℕ) : ℤ) : ℂ) + ((n % m : ℕ) : ℂ) / (m : ℂ)) := by rw [hdiv]
        _ = _ := by ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [aux a, aux b, show a % m = b % m from h]

@[simp] lemma chi_zero (D : FieldData) (α : D.Lab) : D.chi α 0 = 0 := by simp [FieldData.chi]
@[simp] lemma chi_one (D : FieldData) (α : D.Lab) : D.chi α 1 = 1 := by simp [FieldData.chi, dlog_one]

lemma chi_mul (D : FieldData) (α : D.Lab) {x y : D.Fq} (hx : x ≠ 0) (hy : y ≠ 0) :
    D.chi α (x * y) = D.chi α x * D.chi α y := by
  unfold FieldData.chi
  rw [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, ← Complex.exp_add]
  have hm : 0 < D.q - 1 := by have := D.one_lt_q; omega
  have hmod : α.val * D.dlog (x * y) ≡ α.val * D.dlog x + α.val * D.dlog y [MOD (D.q - 1)] := by
    simpa [Nat.mul_add] using Nat.ModEq.mul_left α.val (dlog_mul D hx hy)
  rw [exp_mod (D.q - 1) hm _ _ hmod]
  congr 1; push_cast; ring

lemma chi_add_label (D : FieldData) (α β : D.Lab) {x : D.Fq} (hx : x ≠ 0) :
    D.chi (α + β) x = D.chi α x * D.chi β x := by
  unfold FieldData.chi
  simp only [hx, ↓reduceIte, ← Complex.exp_add]
  have hm : 0 < D.q - 1 := by have := D.one_lt_q; omega
  have hmod : (α + β).val * D.dlog x ≡ α.val * D.dlog x + β.val * D.dlog x [MOD (D.q - 1)] := by
    have hval : (α + β).val ≡ α.val + β.val [MOD (D.q - 1)] := by
      rw [ZMod.val_add]; exact Nat.mod_modEq _ _
    simpa [Nat.add_mul] using Nat.ModEq.mul_right (D.dlog x) hval
  rw [exp_mod (D.q - 1) hm _ _ hmod]
  congr 1; push_cast; ring

@[simp] lemma chi_zero_label (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.chi 0 x = 1 := by
  simp [FieldData.chi, hx, ZMod.val_zero]

lemma chi_neg_label (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) :
    D.chi (-α) x = (D.chi α x)⁻¹ := by
  have h : D.chi α x * D.chi (-α) x = 1 := by
    rw [← chi_add_label D α (-α) hx, add_neg_cancel, chi_zero_label D hx]
  exact eq_inv_of_mul_eq_one_right h

lemma star_chi (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) :
    star (D.chi α x) = D.chi (-α) x := by
  rw [chi_neg_label D α hx]
  unfold FieldData.chi
  rw [if_neg hx]
  change (starRingEnd ℂ) (Complex.exp _) = (Complex.exp _)⁻¹
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

lemma chi_gen_pow_symm (D : FieldData) (α d : D.Lab) :
    D.chi α (D.gen ^ d.val) = D.chi d (D.gen ^ α.val) := by
  have hm : 0 < D.q - 1 := by have := D.one_lt_q; omega
  have aux : ∀ a b : D.Lab,
      D.chi a (D.gen ^ b.val) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)) := by
    intro a b
    unfold FieldData.chi
    rw [if_neg (pow_ne_zero b.val (gen_ne_zero D))]
    have hmod : a.val * D.dlog (D.gen ^ b.val) ≡ a.val * b.val [MOD (D.q - 1)] :=
      Nat.ModEq.mul_left a.val (dlog_gen_pow D b.val)
    exact exp_mod (D.q - 1) hm _ _ hmod
  rw [aux α d, aux d α, mul_comm α.val d.val]

lemma chi_gen_ne_one (D : FieldData) {α : D.Lab} (hα : α ≠ 0) : D.chi α D.gen ≠ 1 := by
  have hq : 2 < D.q := by
    by_contra! hle
    have hq1 : D.q - 1 = 1 := by have := D.one_lt_q; omega
    have hsub : Subsingleton D.Lab := by
      change Subsingleton (ZMod (D.q - 1))
      rw [hq1]; infer_instance
    exact hα (@Subsingleton.elim _ hsub α 0)
  unfold FieldData.chi
  rw [if_neg (gen_ne_zero D), dlog_gen D hq, mul_one]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm_ne : ((D.q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : ((α.val : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc 2 * Real.pi * Complex.I * (((α.val : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ))
        = 2 * Real.pi * Complex.I * (α.val : ℂ) / ((D.q - 1 : ℕ) : ℂ) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
  have hmul : ((α.val : ℕ) : ℂ) = (n : ℂ) * ((D.q - 1 : ℕ) : ℂ) := by
    rw [← hdiv]; field_simp [hm_ne]
  have hre := congrArg Complex.re hmul
  simp only [Complex.mul_re, Complex.natCast_re, Complex.intCast_re,
    Complex.natCast_im, Complex.intCast_im, mul_zero, sub_zero] at hre
  have hint : (α.val : ℤ) = n * ((D.q - 1 : ℕ) : ℤ) := by exact_mod_cast hre
  have hpos : 0 < α.val := Nat.pos_of_ne_zero (fun hz => hα (by
    rw [← ZMod.natCast_zmod_val α, hz]; simp))
  have hlt : α.val < D.q - 1 := ZMod.val_lt α
  have hn_pos : 0 < n := by
    by_contra hn
    have hle : n * ((D.q - 1 : ℕ) : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) (by positivity)
    omega
  have h1 : 1 ≤ n := Int.add_one_le_iff.mpr hn_pos
  have hmul_le : ((D.q - 1 : ℕ) : ℤ) ≤ n * ((D.q - 1 : ℕ) : ℤ) :=
    le_mul_of_one_le_left (by positivity) h1
  omega

lemma sum_chi_units_eq_zero (D : FieldData) {α : D.Lab} (hα : α ≠ 0) :
    ∑ x : D.Fqˣ, D.chi α (x : D.Fq) = 0 := by
  let u := uGen D
  have hmul : D.chi α (u : D.Fq) * ∑ x : D.Fqˣ, D.chi α (x : D.Fq) =
      ∑ x : D.Fqˣ, D.chi α (x : D.Fq) := by
    rw [Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft u)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change D.chi α (u : D.Fq) * D.chi α (x : D.Fq) = D.chi α ((u * x : D.Fqˣ) : D.Fq)
    rw [Units.val_mul, chi_mul D α u.ne_zero x.ne_zero]
  have hne : D.chi α (u : D.Fq) - 1 ≠ 0 := sub_ne_zero.mpr (chi_gen_ne_one D hα)
  have h0 : (D.chi α (u : D.Fq) - 1) * ∑ x : D.Fqˣ, D.chi α (x : D.Fq) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp h0).resolve_left hne

lemma sum_chi_units_orthog (D : FieldData) (α β : D.Lab) :
    ∑ x : D.Fqˣ, star (D.chi α (x : D.Fq)) * D.chi β (x : D.Fq) =
      if α = β then ((D.q - 1 : ℕ) : ℂ) else 0 := by
  have hrew : ∀ x : D.Fqˣ, star (D.chi α (x : D.Fq)) * D.chi β (x : D.Fq) =
      D.chi (β - α) (x : D.Fq) := fun x => by
    rw [star_chi D α x.ne_zero, ← chi_add_label D (-α) β x.ne_zero, neg_add_eq_sub]
  simp_rw [hrew]
  by_cases h : α = β
  · subst h
    simp only [sub_self, ↓reduceIte]
    have h1 : ∀ x : D.Fqˣ, D.chi 0 (x : D.Fq) = 1 := fun x => chi_zero_label D x.ne_zero
    simp_rw [h1, Finset.sum_const, Finset.card_univ, card_Fq_units, nsmul_eq_mul, mul_one]
  · rw [if_neg h]
    exact sum_chi_units_eq_zero D (sub_ne_zero.mpr (Ne.symm h))

@[simp] lemma psi_zero (D : FieldData) : D.psi 0 = 1 := by simp [FieldData.psi]

lemma psi_add (D : FieldData) (x y : D.Fq) : D.psi (x + y) = D.psi x * D.psi y := by
  unfold FieldData.psi
  rw [map_add, ← Complex.exp_add]
  have : NeZero D.p := ⟨D.hp.ne_zero⟩
  have hmod : (Algebra.trace (ZMod D.p) D.Fq x + Algebra.trace (ZMod D.p) D.Fq y).val ≡
      (Algebra.trace (ZMod D.p) D.Fq x).val + (Algebra.trace (ZMod D.p) D.Fq y).val [MOD D.p] := by
    rw [ZMod.val_add]; exact Nat.mod_modEq _ _
  rw [exp_mod D.p D.hp.pos _ _ hmod]
  congr 1; push_cast; ring

lemma psi_neg (D : FieldData) (x : D.Fq) : D.psi (-x) = (D.psi x)⁻¹ := by
  have h : D.psi x * D.psi (-x) = 1 := by rw [← psi_add, add_neg_cancel, psi_zero]
  exact eq_inv_of_mul_eq_one_right h

lemma star_psi (D : FieldData) (x : D.Fq) : star (D.psi x) = D.psi (-x) := by
  rw [psi_neg]
  unfold FieldData.psi
  change (starRingEnd ℂ) (Complex.exp _) = (Complex.exp _)⁻¹
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

lemma psi_ne_one_exists (D : FieldData) : ∃ y : D.Fq, D.psi y ≠ 1 := by
  have hsurj : Function.Surjective (Algebra.trace (ZMod D.p) D.Fq) :=
    Algebra.trace_surjective (ZMod D.p) D.Fq
  obtain ⟨y, hy⟩ := hsurj 1
  refine ⟨y, ?_⟩
  unfold FieldData.psi
  rw [hy]
  have h : NeZero D.p := ⟨D.hp.ne_zero⟩
  have h1val : (1 : ZMod D.p).val = 1 := ZMod.val_one D.p
  rw [h1val, Nat.cast_one, mul_one]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hp_ne : (D.p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.hp.ne_zero
  have hdiv : (1 : ℂ) / (D.p : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc 2 * Real.pi * Complex.I * ((1 : ℂ) / (D.p : ℂ))
        = 2 * Real.pi * Complex.I / (D.p : ℂ) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
  have hmul : (1 : ℂ) = (n : ℂ) * (D.p : ℂ) := by rw [← hdiv]; field_simp [hp_ne]
  have hre := congrArg Complex.re hmul
  simp only [Complex.one_re, Complex.mul_re, Complex.intCast_re, Complex.natCast_re,
    Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
  have hint : (1 : ℤ) = n * (D.p : ℤ) := by exact_mod_cast hre
  have hp2 : (2 : ℤ) ≤ D.p := by exact_mod_cast D.hp.two_le
  have h1 : n ≤ 0 ∨ 1 ≤ n := by omega
  rcases h1 with hle | hge
  · have : n * (D.p : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega
  · have : (D.p : ℤ) ≤ n * (D.p : ℤ) := le_mul_of_one_le_left (by omega) hge
    omega

lemma sum_psi_mul_orthog (D : FieldData) (a b : D.Fq) :
    ∑ y : D.Fq, star (D.psi (a * y)) * D.psi (b * y) = if a = b then (D.q : ℂ) else 0 := by
  have hrew : ∀ y : D.Fq, star (D.psi (a * y)) * D.psi (b * y) = D.psi ((b - a) * y) := fun y => by
    rw [star_psi, ← psi_add, ← neg_mul, ← add_mul, neg_add_eq_sub]
  simp_rw [hrew]
  by_cases h : a = b
  · subst h
    simp only [sub_self, zero_mul, psi_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      card_Fq, nsmul_eq_mul, mul_one]
  · rw [if_neg h]
    obtain ⟨w, hw⟩ := psi_ne_one_exists D
    let z := w / (b - a)
    have hz : D.psi ((b - a) * z) = D.psi w := by
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]
    have hmul : D.psi ((b - a) * z) * ∑ y : D.Fq, D.psi ((b - a) * y) =
        ∑ y : D.Fq, D.psi ((b - a) * y) := by
      rw [Finset.mul_sum]
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft z)]
      refine Finset.sum_congr rfl fun y _ => ?_
      change D.psi ((b - a) * z) * D.psi ((b - a) * y) = D.psi ((b - a) * (z + y))
      rw [mul_add, psi_add]
    have hne : D.psi ((b - a) * z) - 1 ≠ 0 := by rw [hz]; exact sub_ne_zero.mpr hw
    have h0 : (D.psi ((b - a) * z) - 1) * ∑ y : D.Fq, D.psi ((b - a) * y) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left hne

lemma isqrt_star (x : ℝ) : star (FieldData.isqrt x) = FieldData.isqrt x := by
  simp [FieldData.isqrt]

lemma isqrt_sq_eq (x : ℝ) (hx : 0 < x) : FieldData.isqrt x * FieldData.isqrt x = (x : ℂ)⁻¹ := by
  unfold FieldData.isqrt
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hx.le, Complex.ofReal_inv]

lemma phiFplus_iso (D : FieldData) : (phiFplus D).conjTranspose * phiFplus D = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phiFplus, Matrix.of_apply, Matrix.one_apply]
  have hrew : ∀ y : D.Fq,
      star (FieldData.isqrt D.q * D.psi (a * y)) * (FieldData.isqrt D.q * D.psi (b * y)) =
      (D.q : ℂ)⁻¹ * (star (D.psi (a * y)) * D.psi (b * y)) := fun y => by
    rw [star_mul, isqrt_star]
    have hq : (0 : ℝ) < D.q := by exact_mod_cast (by have := D.one_lt_q; omega : 0 < D.q)
    calc (star (D.psi (a * y)) * FieldData.isqrt D.q) * (FieldData.isqrt D.q * D.psi (b * y))
        = (FieldData.isqrt D.q * FieldData.isqrt D.q) * (star (D.psi (a * y)) * D.psi (b * y)) := by ring
      _ = ((D.q : ℝ) : ℂ)⁻¹ * (star (D.psi (a * y)) * D.psi (b * y)) := by
          rw [isqrt_sq_eq _ hq]
  simp_rw [hrew, ← Finset.mul_sum, sum_psi_mul_orthog]
  have hq0 : (D.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.one_lt_q; omega)
  split_ifs <;> simp [hq0]

lemma phiLog_iso (D : FieldData) : (phiLog D).conjTranspose * phiLog D = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, phiLog, Matrix.of_apply,
    Matrix.one_apply]
  by_cases ha : a = 0
  · subst ha
    have hs : ∀ d : D.Lab,
        star (if (0 : D.Fq) ≠ 0 ∧ D.gen ^ d.val = 0 then (1 : ℂ) else 0) *
          (if b ≠ 0 ∧ D.gen ^ d.val = b then (1 : ℂ) else 0) = 0 := fun d => by simp
    rw [Finset.sum_eq_zero (fun d _ => hs d), add_zero]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  · simp only [ha, ↓reduceIte, star_zero, zero_mul, zero_add]
    obtain ⟨d₀, hd₀, hd₀_uniq⟩ := existsUnique_pow_gen D ha
    rw [Finset.sum_eq_single d₀]
    · by_cases hb : b = 0
      · subst hb; simp [ha]
      · by_cases hab : a = b
        · subst hab; simp [ha, hd₀]
        · have hne : D.gen ^ d₀.val ≠ b := by rw [hd₀]; exact hab
          simp [hne, hab]
    · intro d _ hd
      have hne : D.gen ^ d.val ≠ a := fun h => hd (hd₀_uniq d h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

lemma phiFmult_unitary (D : FieldData) :
    (phiFmult D).conjTranspose * phiFmult D = 1 ∧ phiFmult D * (phiFmult D).conjTranspose = 1 := by
  have hL : (phiFmult D).conjTranspose * phiFmult D = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, Matrix.one_apply]
    cases a with
    | none =>
      cases b with
      | none =>
        have hs : ∀ α : D.Lab,
            star (phiFmult D (some α) none) * phiFmult D (some α) none = 0 := fun _ => by simp [phiFmult]
        rw [Finset.sum_eq_zero (fun α _ => hs α), add_zero]
        simp [phiFmult]
      | some d =>
        have hs : ∀ α : D.Lab,
            star (phiFmult D (some α) none) * phiFmult D (some α) (some d) = 0 := fun _ => by simp [phiFmult]
        rw [Finset.sum_eq_zero (fun α _ => hs α), add_zero]
        simp [phiFmult]
    | some d₁ =>
      cases b with
      | none =>
        have h0 : star (phiFmult D none (some d₁)) * phiFmult D none none = 0 := by simp [phiFmult]
        have hs : ∀ α : D.Lab,
            star (phiFmult D (some α) (some d₁)) * phiFmult D (some α) none = 0 := fun _ => by simp [phiFmult]
        rw [h0, Finset.sum_eq_zero (fun α _ => hs α), add_zero]; simp
      | some d₂ =>
        have h0 : star (phiFmult D none (some d₁)) * phiFmult D none (some d₂) = 0 := by simp [phiFmult]
        rw [h0, zero_add]
        have hq1 : (0 : ℝ) < (D.q : ℝ) - 1 := by
          have := D.one_lt_q
          have : (2 : ℝ) ≤ D.q := by exact_mod_cast this
          linarith
        have hrew : ∀ α : D.Lab,
            star (phiFmult D (some α) (some d₁)) * phiFmult D (some α) (some d₂) =
            ((D.q : ℝ) - 1 : ℂ)⁻¹ * (star (D.chi d₁ (D.gen ^ α.val)) * D.chi d₂ (D.gen ^ α.val)) := by
          intro α
          simp only [phiFmult, Matrix.of_apply, star_mul, isqrt_star, chi_gen_pow_symm]
          calc (star (D.chi d₁ (D.gen ^ α.val)) * FieldData.isqrt ((D.q : ℝ) - 1)) *
                (FieldData.isqrt ((D.q : ℝ) - 1) * D.chi d₂ (D.gen ^ α.val))
              = (FieldData.isqrt ((D.q : ℝ) - 1) * FieldData.isqrt ((D.q : ℝ) - 1)) *
                  (star (D.chi d₁ (D.gen ^ α.val)) * D.chi d₂ (D.gen ^ α.val)) := by ring
            _ = ((D.q : ℝ) - 1 : ℂ)⁻¹ * (star (D.chi d₁ (D.gen ^ α.val)) * D.chi d₂ (D.gen ^ α.val)) := by
                rw [isqrt_sq_eq _ hq1]; simp
        simp_rw [hrew, ← Finset.mul_sum]
        have hsum : (∑ α : D.Lab, star (D.chi d₁ (D.gen ^ α.val)) * D.chi d₂ (D.gen ^ α.val)) =
            ∑ u : D.Fqˣ, star (D.chi d₁ (u : D.Fq)) * D.chi d₂ (u : D.Fq) := by
          rw [← Equiv.sum_comp (labEquivUnits D).symm]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hval : D.gen ^ ((labEquivUnits D).symm u).val = (u : D.Fq) := by
            rw [← labEquivUnits_val D, (labEquivUnits D).apply_symm_apply u]
          rw [hval]
        rw [hsum, sum_chi_units_orthog]
        have hqm1 : ((D.q - 1 : ℕ) : ℂ) = (D.q : ℂ) - 1 := by
          have := D.one_lt_q
          push_cast [Nat.cast_sub (by omega : 1 ≤ D.q)]
          rfl
        have hne0 : (D.q : ℂ) - 1 ≠ 0 := by
          have hne' : ((D.q : ℝ) - 1 : ℂ) ≠ 0 := by exact_mod_cast hq1.ne'
          simpa using hne'
        by_cases hd : d₁ = d₂
        · subst hd
          simp only [↓reduceIte, hqm1, Complex.ofReal_natCast]
          exact inv_mul_cancel₀ hne0
        · simp [hd]
  exact ⟨hL, mul_eq_one_comm.mpr hL⟩

lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (M : Matrix Y X ℂ) (hM : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hnorm_sq : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ),
      ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) = ∑ i : ι, star (v i) * v i := by
    intro ι _ v
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      RCLike.star_def, mul_comm]
  have hlhs_c : ((‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ ^ 2 : ℝ) : ℂ) =
      ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, hnorm_sq, hnorm_sq]
    simp_rw [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    have hx : ∀ x₂ : X, (∑ y : Y, star (ψ x₁) * star (M y x₁) * (M y x₂ * ψ x₂)) =
        star (ψ x₁) * ((∑ y : Y, star (M y x₁) * M y x₂) * ψ x₂) := by
      intro x₂
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hx]
    have hinner : ∀ x₂ : X, (∑ y : Y, star (M y x₁) * M y x₂) = (1 : Matrix X X ℂ) x₁ x₂ := by
      intro x₂
      have := congrFun (congrFun hM x₁) x₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    simp_rw [hinner, Matrix.one_apply]
    simp
  have hsq : ‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 :=
    Complex.ofReal_injective hlhs_c
  have hsub : (‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ - ‖ψ‖) *
      (‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ + ‖ψ‖) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h | h
  · exact le_of_eq (sub_eq_zero.mp h)
  · linarith [norm_nonneg (WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))), norm_nonneg ψ]

lemma isometry_mul {X M Y : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M] [Fintype Y]
    {A : Matrix M X ℂ} {B : Matrix Y M ℂ}
    (hA : A.conjTranspose * A = 1) (hB : B.conjTranspose * B = 1) :
    (B * A).conjTranspose * (B * A) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.conjTranspose B A, hB,
    Matrix.one_mul, hA]

/-! ### Section 2: Algebraic factorization of `mackeyNopMat` -/

def ab0 (D : FieldData) : ∀ l : D.BIrr, D.BBas l → D.Lab × D.Lab
  | .inl αβ, _ => (αβ.2, αβ.1)
  | .inr γ, P => (γ - (show D.Lab from P), (show D.Lab from P))

def preEquiv (D : FieldData) : CosetT D × D.BOutLabel ≃ D.BOutLabel ⊕ (D.Fq × D.BOutLabel) where
  toFun
    | (.inl (), b) => .inl b
    | (.inr x, b) => .inr (x, b)
  invFun
    | .inl b => (.inl (), b)
    | .inr (x, b) => (.inr x, b)
  left_inv tb := by rcases tb with ⟨_ | x, b⟩ <;> rfl
  right_inv s := by rcases s with b | ⟨x, b⟩ <;> rfl

def postPerm (D : FieldData) : D.BOutLabel ⊕ (Option D.Lab × D.BOutLabel) → MackeyMid D
  | .inl ⟨l_v, P, R⟩ =>
      ⟨⟨(l_v, l_v, false, l_v), by simp [ValidIn]⟩, (P, R)⟩
  | .inr (none, ⟨l_v, P, R⟩) =>
      let ab := ab0 D l_v P
      have hv : ValidIn D l_v (.inl ab) true (.inl ab) := by
        refine ⟨ab, rfl, ?_, rfl⟩
        cases l_v with
        | inl αβ => rfl
        | inr γ => exact sub_add_cancel γ (show D.Lab from P)
      ⟨⟨(l_v, .inl ab, true, .inl ab), hv⟩, ((show D.BBas (.inl ab) from ()), R)⟩
  | .inr (some η, ⟨l_v, P, R⟩) =>
      let ab := ab0 D l_v P
      have hv : ValidIn D l_v (.inl ab) true (.inr (ab.1 + ab.2)) := by
        refine ⟨ab, rfl, ?_, rfl⟩
        cases l_v with
        | inl αβ => rfl
        | inr γ => exact sub_add_cancel γ (show D.Lab from P)
      ⟨⟨(l_v, .inl ab, true, .inr (ab.1 + ab.2)), hv⟩, ((show D.BBas (.inr (ab.1 + ab.2)) from ab.1 + η), R)⟩

lemma ab0_inj (D : FieldData) (l : D.BIrr) {P₁ P₂ : D.BBas l}
    (h : ab0 D l P₁ = ab0 D l P₂) : P₁ = P₂ := by
  cases l with
  | inl αβ => cases P₁; cases P₂; rfl
  | inr γ => exact congrArg Prod.snd h

lemma postPerm_injective (D : FieldData) : Function.Injective (postPerm D) := by
  intro s₁ s₂ h
  rcases s₁ with ⟨l₁, P₁, R₁⟩ | ⟨c₁, ⟨l₁, P₁, R₁⟩⟩ <;>
    rcases s₂ with ⟨l₂, P₂, R₂⟩ | ⟨c₂, ⟨l₂, P₂, R₂⟩⟩
  · have hl : l₁ = l₂ := congrArg (fun m : MackeyMid D => m.1.1.1) h
    subst hl
    rcases Sigma.ext_iff.mp h with ⟨_, h2⟩
    have h2' : (P₁, R₁) = (P₂, R₂) := eq_of_heq h2
    cases h2'
    rfl
  · cases c₂ <;> exact Bool.noConfusion (congrArg (fun m : MackeyMid D => m.1.1.2.2.1) h)
  · cases c₁ <;> exact Bool.noConfusion (congrArg (fun m : MackeyMid D => m.1.1.2.2.1) h)
  · cases c₁ <;> cases c₂
    · have hl : l₁ = l₂ := congrArg (fun m : MackeyMid D => m.1.1.1) h
      subst hl
      have hab : ab0 D l₁ P₁ = ab0 D l₁ P₂ :=
        Sum.inl.inj (congrArg (fun m : MackeyMid D => m.1.1.2.1) h)
      have hP : P₁ = P₂ := ab0_inj D l₁ hab
      subst hP
      rcases Sigma.ext_iff.mp h with ⟨_, h2⟩
      have h2' : ((show D.BBas (.inl (ab0 D l₁ P₁)) from ()), R₁) =
          ((show D.BBas (.inl (ab0 D l₁ P₁)) from ()), R₂) := eq_of_heq h2
      have hR : R₁ = R₂ := congrArg Prod.snd h2'
      subst hR; rfl
    · have hlu := congrArg (fun m : MackeyMid D => m.1.1.2.2.2) h
      dsimp [postPerm] at hlu
      exact absurd hlu (by simp)
    · have hlu := congrArg (fun m : MackeyMid D => m.1.1.2.2.2) h
      dsimp [postPerm] at hlu
      exact absurd hlu (by simp)
    · have hl : l₁ = l₂ := congrArg (fun m : MackeyMid D => m.1.1.1) h
      subst hl
      have hab : ab0 D l₁ P₁ = ab0 D l₁ P₂ :=
        Sum.inl.inj (congrArg (fun m : MackeyMid D => m.1.1.2.1) h)
      have hP : P₁ = P₂ := ab0_inj D l₁ hab
      subst hP
      rcases Sigma.ext_iff.mp h with ⟨_, h2⟩
      have h2' : ((ab0 D l₁ P₁).1 + _, R₁) = ((ab0 D l₁ P₁).1 + _, R₂) := eq_of_heq h2
      have hη' : _ = _ := add_left_cancel (congrArg Prod.fst h2')
      have hR : R₁ = R₂ := congrArg Prod.snd h2'
      subst hη'; subst hR; rfl

def coreU (D : FieldData) : Matrix (Option D.Lab) D.Fq ℂ :=
  (phiFmult D).conjTranspose * (phiLog D * phiFplus D)

lemma phiLog_mul_phiFplus_none (D : FieldData) (x : D.Fq) :
    (phiLog D * phiFplus D) none x = FieldData.isqrt D.q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : D.Fq)]
  · simp [phiLog, phiFplus]
  · intro a _ ha; simp [phiLog, ha]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma phiLog_mul_phiFplus_some (D : FieldData) (d : D.Lab) (x : D.Fq) :
    (phiLog D * phiFplus D) (some d) x = FieldData.isqrt D.q * D.psi (x * D.gen ^ d.val) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (D.gen ^ d.val)]
  · simp [phiLog, phiFplus, pow_ne_zero d.val (gen_ne_zero D)]
  · intro a _ ha; simp [phiLog, Ne.symm ha]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma coreU_none (D : FieldData) (x : D.Fq) :
    coreU D none x = FieldData.isqrt D.q := by
  rw [coreU, Matrix.mul_apply, Fintype.sum_option]
  have hs : ∀ d : D.Lab,
      (phiFmult D).conjTranspose none (some d) * (phiLog D * phiFplus D) (some d) x = 0 := fun d => by
    simp [Matrix.conjTranspose_apply, phiFmult]
  rw [Finset.sum_eq_zero (fun d _ => hs d), add_zero]
  simp [Matrix.conjTranspose_apply, phiFmult, phiLog_mul_phiFplus_none]

lemma coreU_some (D : FieldData) (η : D.Lab) (x : D.Fq) :
    coreU D (some η) x =
      FieldData.isqrt D.q * FieldData.isqrt (D.q - 1) *
        ∑ u : D.Fqˣ, star (D.chi η (u : D.Fq)) * D.psi (x * (u : D.Fq)) := by
  rw [coreU, Matrix.mul_apply, Fintype.sum_option]
  have h0 : (phiFmult D).conjTranspose (some η) none * (phiLog D * phiFplus D) none x = 0 := by
    simp [Matrix.conjTranspose_apply, phiFmult]
  rw [h0, zero_add]
  have hrew : ∀ d : D.Lab,
      (phiFmult D).conjTranspose (some η) (some d) * (phiLog D * phiFplus D) (some d) x =
        FieldData.isqrt D.q * FieldData.isqrt (D.q - 1) *
          (star (D.chi η (D.gen ^ d.val)) * D.psi (x * D.gen ^ d.val)) := by
    intro d
    rw [phiLog_mul_phiFplus_some]
    simp only [Matrix.conjTranspose_apply, phiFmult, Matrix.of_apply, star_mul, isqrt_star,
      chi_gen_pow_symm]
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (labEquivUnits D).symm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hval : D.gen ^ ((labEquivUnits D).symm u).val = (u : D.Fq) := by
    rw [← labEquivUnits_val D, (labEquivUnits D).apply_symm_apply u]
  rw [hval]

lemma RB_borel_shear (D : FieldData) (γ δ Pt : D.Lab) (x : D.Fq) :
    D.RB (.inr γ) !![1, x; 0, 1] δ Pt =
      (((D.q : ℝ) - 1 : ℝ) : ℂ)⁻¹ *
        ∑ u : D.Fqˣ, star (D.chi (δ - Pt) (u : D.Fq)) * D.psi (x * (u : D.Fq)) := by
  dsimp [FieldData.RB, matEntry]
  have hq1 : (0 : ℝ) < (D.q : ℝ) - 1 := by
    have := D.one_lt_q
    have : (2 : ℝ) ≤ D.q := by exact_mod_cast this
    linarith
  have hrow : ∀ u : D.Fqˣ,
      (∑ z : D.Fqˣ, conj (D.multVec δ u) * D.borelModel γ 1 x 1 u z * D.multVec Pt z) =
        (((D.q : ℝ) - 1 : ℝ) : ℂ)⁻¹ * (star (D.chi (δ - Pt) (u : D.Fq)) * D.psi (x * (u : D.Fq))) := by
    intro u
    rw [Finset.sum_eq_single u]
    · simp only [FieldData.borelModel, one_mul, div_one, ↓reduceIte, chi_one,
        FieldData.multVec, map_mul, RCLike.star_def]
      have hisq_conj : (starRingEnd ℂ) (FieldData.isqrt ((D.q : ℝ) - 1)) =
          FieldData.isqrt ((D.q : ℝ) - 1) := by
        simpa [RCLike.star_def] using isqrt_star ((D.q : ℝ) - 1)
      have hchi : (starRingEnd ℂ) (D.chi δ (u : D.Fq)) * D.chi Pt (u : D.Fq) =
          star (D.chi (δ - Pt) (u : D.Fq)) := by
        change star (D.chi δ (u : D.Fq)) * D.chi Pt (u : D.Fq) = _
        rw [star_chi D δ u.ne_zero, star_chi D (δ - Pt) u.ne_zero,
          ← chi_add_label D (-δ) Pt u.ne_zero]
        congr 1; ring
      have hsq : FieldData.isqrt ((D.q : ℝ) - 1) * FieldData.isqrt ((D.q : ℝ) - 1) =
          (((D.q : ℝ) - 1 : ℝ) : ℂ)⁻¹ :=
        isqrt_sq_eq _ hq1
      rw [hisq_conj]
      calc (FieldData.isqrt ((D.q : ℝ) - 1) * (starRingEnd ℂ) (D.chi δ (u : D.Fq))) *
            D.psi (x * (u : D.Fq)) * (FieldData.isqrt ((D.q : ℝ) - 1) * D.chi Pt (u : D.Fq))
          = (FieldData.isqrt ((D.q : ℝ) - 1) * FieldData.isqrt ((D.q : ℝ) - 1)) *
              (((starRingEnd ℂ) (D.chi δ (u : D.Fq)) * D.chi Pt (u : D.Fq)) * D.psi (x * (u : D.Fq))) := by ring
        _ = (((D.q : ℝ) - 1 : ℝ) : ℂ)⁻¹ * (star (D.chi (δ - Pt) (u : D.Fq)) * D.psi (x * (u : D.Fq))) := by
            rw [hsq, hchi]
    · intro z _ hz
      have hne : (u : D.Fq) ≠ (z : D.Fq) := fun heq => hz (Units.ext heq.symm)
      simp [FieldData.borelModel, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hrow, ← Finset.mul_sum]
  rfl

lemma utwW_eq_ite (D : FieldData) (l : D.BIrr) (ab : D.Lab × D.Lab) (P : D.BBas l) :
    utwW D l ab P = if ab = ab0 D l P then 1 else 0 := by
  cases l <;> rfl

lemma mackeyNopMat_eq_zero_of_not_mem_range (D : FieldData) (m : MackeyMid D)
    (tb : CosetT D × D.BOutLabel) (hnot : ¬ ∃ s, postPerm D s = m) :
    mackeyNopMat D m tb = 0 := by
  rcases tb with ⟨t, ⟨l_v, P, R⟩⟩
  rcases m with ⟨⟨⟨l_v', κ, ω', l_u⟩, hv⟩, ⟨P_u, R'⟩⟩
  dsimp [mackeyNopMat]
  by_cases hl : l_v = l_v'
  · subst hl
    rw [dif_pos rfl]
    simp only [cast_eq]
    by_cases hR : R' = R
    · subst hR
      rw [if_pos rfl]
      cases t with
      | inl u =>
        cases u
        dsimp only
        by_cases hω : ω' = false
        · subst hω
          rw [if_pos rfl]
          have hv' : κ = l_v ∧ l_u = l_v := by simpa [ValidIn] using hv
          rcases hv' with ⟨hκ, hlu⟩
          subst hκ hlu
          rw [dif_pos rfl]
          simp only [cast_eq]
          by_cases hP : P_u = P
          · subst hP
            exfalso; apply hnot
            exact ⟨.inl ⟨_, _, _⟩, rfl⟩
          · rw [if_neg hP]
        · rw [if_neg hω]
      | inr x =>
        dsimp only
        by_cases hω : ω' = true
        · subst hω
          rw [if_pos rfl]
          cases κ with
          | inr _ => rfl
          | inl ab =>
            by_cases hab : ab = ab0 D l_v P
            · subst hab
              have hvin : ValidIn D l_v (.inl (ab0 D l_v P)) true l_u := hv
              simp only [ValidIn, ↓reduceIte] at hvin
              rcases hvin with ⟨ab', h1, _, h3⟩
              have h1' : ab' = ab0 D l_v P := (Sum.inl.inj h1).symm
              subst h1'
              cases l_u with
              | inl αβ' =>
                simp only at h3
                subst h3
                cases P_u
                exfalso; apply hnot
                exact ⟨.inr (none, ⟨_, P, _⟩), rfl⟩
              | inr γ' =>
                simp only at h3
                subst h3
                let PuLab : D.Lab := P_u
                let η : D.Lab := PuLab - (ab0 D l_v P).1
                have hPu : (ab0 D l_v P).1 + η = PuLab := by
                  dsimp [η]; ring
                exfalso; apply hnot
                refine ⟨.inr (some η, ⟨_, P, R'⟩), ?_⟩
                exact Sigma.ext rfl (heq_of_eq (Prod.ext hPu rfl))
            · cases htl : tLab D l_u ab <;> simp [htl, utwW_eq_ite, hab]
        · rw [if_neg hω]
    · rw [if_neg hR]
  · rw [dif_neg hl]

lemma mackeyNopMat_postPerm (D : FieldData) (s : D.BOutLabel ⊕ (Option D.Lab × D.BOutLabel))
    (tb : CosetT D × D.BOutLabel) :
    mackeyNopMat D (postPerm D s) tb =
      sumMat (1 : Matrix D.BOutLabel D.BOutLabel ℂ) (frameMatRight (coreU D)) s (preEquiv D tb) := by
  rcases tb with ⟨t, ⟨l_v, P, R⟩⟩
  cases s with
  | inl b₀ =>
    rcases b₀ with ⟨l₀, P₀, R₀⟩
    cases t with
    | inl u =>
      cases u
      dsimp [postPerm, mackeyNopMat, preEquiv, sumMat]
      by_cases hl : l_v = l₀
      · subst hl
        rw [dif_pos rfl]
        simp only [cast_eq]
        by_cases hR : R₀ = R
        · subst hR
          rw [if_pos rfl]
          simp only [↓reduceDIte]
          by_cases hP : P₀ = P
          · subst hP
            rw [if_pos rfl, Matrix.one_apply, if_pos rfl]
          · rw [if_neg hP]
            have hne : (⟨l_v, P₀, R₀⟩ : D.BOutLabel) ≠ ⟨l_v, P, R₀⟩ := by
              intro heq; cases heq; exact hP rfl
            rw [Matrix.one_apply, if_neg hne]
        · rw [if_neg hR]
          have hne : (⟨l_v, P₀, R₀⟩ : D.BOutLabel) ≠ ⟨l_v, P, R⟩ := by
            intro heq; cases heq; exact hR rfl
          rw [Matrix.one_apply, if_neg hne]
      · rw [dif_neg hl]
        have hne : (⟨l₀, P₀, R₀⟩ : D.BOutLabel) ≠ ⟨l_v, P, R⟩ := by
          intro heq; cases heq; exact hl rfl
        rw [Matrix.one_apply, if_neg hne]
    | inr x =>
      simp [postPerm, mackeyNopMat, preEquiv, sumMat]
  | inr p =>
    rcases p with ⟨c, ⟨l₀, P₀, R₀⟩⟩
    cases t with
    | inl u =>
      cases u
      cases c <;> simp [postPerm, mackeyNopMat, preEquiv, sumMat]
    | inr x =>
      dsimp [postPerm, preEquiv, sumMat, frameMatRight]
      by_cases hb : (⟨l₀, P₀, R₀⟩ : D.BOutLabel) = ⟨l_v, P, R⟩
      · cases hb
        cases c with
        | none =>
          dsimp only [mackeyNopMat, Matrix.of_apply, postPerm]
          simp only [↓reduceDIte, ↓reduceIte, cast_eq, tLab, utwW_eq_ite, coreU_none]
          have hcard : Fintype.card (D.BBas (Sum.inl (ab0 D l_v P))) = 1 :=
            Fintype.card_unit
          have hrb : D.RB (Sum.inl (ab0 D l_v P)) !![1, x; 0, 1] () () = 1 := by
            change D.chi _ (!![(1 : D.Fq), x; 0, 1] 0 0) * D.chi _ (!![(1 : D.Fq), x; 0, 1] 1 1) = 1
            have h00 : !![(1 : D.Fq), x; 0, 1] 0 0 = 1 := rfl
            have h11 : !![(1 : D.Fq), x; 0, 1] 1 1 = 1 := rfl
            rw [h00, h11, chi_one, chi_one, mul_one]
          rw [hcard, hrb]
          simp
        | some η =>
          dsimp only [mackeyNopMat, Matrix.of_apply, postPerm]
          simp only [↓reduceDIte, ↓reduceIte, cast_eq, tLab, utwW_eq_ite, coreU_some]
          have hcard : Fintype.card (D.BBas (Sum.inr ((ab0 D l_v P).1 + (ab0 D l_v P).2))) = D.q - 1 := by
            change Fintype.card (ZMod (D.q - 1)) = D.q - 1
            exact ZMod.card (D.q - 1)
          have hq1 : (0 : ℝ) < (D.q : ℝ) - 1 := by
            have := D.one_lt_q
            have : (2 : ℝ) ≤ D.q := by exact_mod_cast this
            linarith
          have hqm1_cast : ((D.q - 1 : ℕ) : ℝ) = (D.q : ℝ) - 1 := by
            have hle : 1 ≤ D.q := by have := D.one_lt_q; omega
            simpa using Nat.cast_sub hle
          rw [hcard, hqm1_cast, RB_borel_shear]
          have hdiff : (ab0 D l_v P).1 + η - (ab0 D l_v P).1 = η := by ring
          rw [hdiff]
          have hrt : (Real.sqrt ((D.q : ℝ) - 1) : ℂ) * (((D.q : ℝ) - 1 : ℝ) : ℂ)⁻¹ =
              FieldData.isqrt ((D.q : ℝ) - 1) := by
            unfold FieldData.isqrt
            have hpos : (0 : ℝ) < Real.sqrt ((D.q : ℝ) - 1) := Real.sqrt_pos.mpr hq1
            have hsq : Real.sqrt ((D.q : ℝ) - 1) * Real.sqrt ((D.q : ℝ) - 1) = (D.q : ℝ) - 1 :=
              Real.mul_self_sqrt hq1.le
            have hreal : Real.sqrt ((D.q : ℝ) - 1) * ((D.q : ℝ) - 1)⁻¹ =
                (Real.sqrt ((D.q : ℝ) - 1))⁻¹ := by
              calc Real.sqrt ((D.q : ℝ) - 1) * ((D.q : ℝ) - 1)⁻¹
                  = Real.sqrt ((D.q : ℝ) - 1) *
                      (Real.sqrt ((D.q : ℝ) - 1) * Real.sqrt ((D.q : ℝ) - 1))⁻¹ := by rw [hsq]
                _ = Real.sqrt ((D.q : ℝ) - 1) * (Real.sqrt ((D.q : ℝ) - 1))⁻¹ *
                      (Real.sqrt ((D.q : ℝ) - 1))⁻¹ := by rw [mul_inv, mul_assoc]
                _ = (Real.sqrt ((D.q : ℝ) - 1))⁻¹ := by
                      rw [mul_inv_cancel₀ hpos.ne', one_mul]
            exact_mod_cast hreal
          calc FieldData.isqrt D.q * (Real.sqrt ((D.q : ℝ) - 1) : ℂ) *
                ((((D.q : ℝ) - 1 : ℝ) : ℂ)⁻¹ *
                  ∑ u : D.Fqˣ, star (D.chi η (u : D.Fq)) * D.psi (x * (u : D.Fq))) * 1
              = FieldData.isqrt D.q * ((Real.sqrt ((D.q : ℝ) - 1) : ℂ) * (((D.q : ℝ) - 1 : ℝ) : ℂ)⁻¹) *
                  ∑ u : D.Fqˣ, star (D.chi η (u : D.Fq)) * D.psi (x * (u : D.Fq)) := by ring
            _ = FieldData.isqrt D.q * FieldData.isqrt ((D.q : ℝ) - 1) *
                  ∑ u : D.Fqˣ, star (D.chi η (u : D.Fq)) * D.psi (x * (u : D.Fq)) := by rw [hrt]
      · rw [if_neg hb]
        cases c with
        | none =>
          dsimp only [mackeyNopMat, Matrix.of_apply, postPerm]
          split_ifs with hl hR
          · subst hl
            simp only [cast_eq] at hR ⊢
            change R₀ = R at hR
            subst hR
            have hPne : P₀ ≠ P := fun hP => hb (by subst hP; rfl)
            have hab_ne : ab0 D l_v P₀ ≠ ab0 D l_v P := fun h => hPne (ab0_inj D l_v h)
            simp [tLab, utwW_eq_ite, hab_ne]
          all_goals rfl
        | some η =>
          dsimp only [mackeyNopMat, Matrix.of_apply, postPerm]
          split_ifs with hl hR
          · subst hl
            simp only [cast_eq] at hR ⊢
            change R₀ = R at hR
            subst hR
            have hPne : P₀ ≠ P := fun hP => hb (by subst hP; rfl)
            have hab_ne : ab0 D l_v P₀ ≠ ab0 D l_v P := fun h => hPne (ab0_inj D l_v h)
            simp [tLab, utwW_eq_ite, hab_ne]
          all_goals rfl

lemma mackeyNopMat_factorization (D : FieldData) :
    permMat (postPerm D) *
      ((sumMat (1 : Matrix D.BOutLabel D.BOutLabel ℂ) (frameMatRight (coreU D)) :
          Matrix (D.BOutLabel ⊕ (Option D.Lab × D.BOutLabel)) (D.BOutLabel ⊕ (D.Fq × D.BOutLabel)) ℂ) *
        (permMat (fun tb => preEquiv D tb) :
          Matrix (D.BOutLabel ⊕ (D.Fq × D.BOutLabel)) (CosetT D × D.BOutLabel) ℂ)) =
      mackeyNopMat D := by
  ext m tb
  have hright : ∀ s : D.BOutLabel ⊕ (Option D.Lab × D.BOutLabel),
      ((sumMat (1 : Matrix D.BOutLabel D.BOutLabel ℂ) (frameMatRight (coreU D)) :
          Matrix (D.BOutLabel ⊕ (Option D.Lab × D.BOutLabel)) (D.BOutLabel ⊕ (D.Fq × D.BOutLabel)) ℂ) *
        (permMat (fun tb => preEquiv D tb) :
          Matrix (D.BOutLabel ⊕ (D.Fq × D.BOutLabel)) (CosetT D × D.BOutLabel) ℂ)) s tb =
      sumMat (1 : Matrix D.BOutLabel D.BOutLabel ℂ) (frameMatRight (coreU D)) s (preEquiv D tb) := by
    intro s
    simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (preEquiv D tb)]
    · simp
    · intro u _ hu; simp [hu]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Matrix.mul_apply]
  by_cases hex : ∃ s, postPerm D s = m
  · obtain ⟨s₀, rfl⟩ := hex
    rw [Finset.sum_eq_single s₀]
    · rw [hright s₀, permMat, Matrix.of_apply, if_pos rfl, one_mul]
      exact (mackeyNopMat_postPerm D s₀ tb).symm
    · intro s _ hs
      have hne : postPerm D s₀ ≠ postPerm D s := fun h => hs ((postPerm_injective D h).symm)
      simp [permMat, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [mackeyNopMat_eq_zero_of_not_mem_range D m tb hex]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : m ≠ postPerm D s := fun h => hex ⟨s, h.symm⟩
    simp [permMat, hne]

lemma bOutCode_injective (D : FieldData) : Function.Injective D.bOutCode := by
  have hq : 2 ≤ D.q := D.one_lt_q
  have hq2 : 4 ≤ D.q ^ 2 := by
    have : 2 * 2 ≤ D.q * D.q := Nat.mul_le_mul hq hq
    simpa [sq] using this
  have hlt2pow : D.q - 1 < 2 ^ D.labW := by
    have hpow : D.q ^ 2 ≤ 2 ^ D.labW := Nat.le_pow_clog (by norm_num) _
    have hq_sq : D.q < D.q ^ 2 := by
      have h2q : 2 * D.q ≤ D.q * D.q := Nat.mul_le_mul_right D.q hq
      rw [sq]; omega
    omega
  have h1lt : 1 < 2 ^ D.labW := by omega
  have hL : 0 < D.labW := by
    unfold FieldData.labW
    exact Nat.clog_pos (by norm_num) (by omega)
  have hpack : ∀ (u v : Fin 5 → ℕ), (∀ j, u j < 2 ^ D.labW) → (∀ j, v j < 2 ^ D.labW) →
      packNat 5 D.labW u = packNat 5 D.labW v → u = v := by
    intro u v hu hv h
    funext j
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < D.labW
    · have hidx : j.val * D.labW + b < 5 * D.labW := by
        calc j.val * D.labW + b < j.val * D.labW + D.labW := Nat.add_lt_add_left hb _
          _ = (j.val + 1) * D.labW := by ring
          _ ≤ 5 * D.labW := Nat.mul_le_mul_right _ j.isLt
      have hbit := congrFun h ⟨j.val * D.labW + b, hidx⟩
      have hdiv : (j.val * D.labW + b) / D.labW = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hb, zero_add]
      have hmod : (j.val * D.labW + b) % D.labW = b := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
      simpa [packNat, hdiv, hmod] using hbit
    · have hb1 : u j < 2 ^ b := lt_of_lt_of_le (hu j) (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hb))
      have hb2 : v j < 2 ^ b := lt_of_lt_of_le (hv j) (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hb))
      rw [Nat.testBit_lt_two_pow hb1, Nat.testBit_lt_two_pow hb2]
  intro ⟨l₁, P₁, R₁⟩ ⟨l₂, P₂, R₂⟩ h
  rcases l₁ with ⟨a₁, b₁⟩ | γ₁ <;> rcases l₂ with ⟨a₂, b₂⟩ | γ₂
  · have hvec : ![0, a₁.val, b₁.val, 0, 0] = ![0, a₂.val, b₂.val, 0, 0] := by
      refine hpack _ _ (fun j => ?_) (fun j => ?_) h
      · fin_cases j <;> simp
        all_goals exact lt_trans (ZMod.val_lt _) hlt2pow
      · fin_cases j <;> simp
        all_goals exact lt_trans (ZMod.val_lt _) hlt2pow
    have ha : a₁ = a₂ := ZMod.val_injective _ (congrFun hvec 1)
    have hb : b₁ = b₂ := ZMod.val_injective _ (congrFun hvec 2)
    subst ha hb
    cases P₁; cases P₂; cases R₁; cases R₂; rfl
  · have hvec : ![0, a₁.val, b₁.val, 0, 0] = ![1, γ₂.val, 0, (show D.Lab from P₂).val, (show D.Lab from R₂).val] := by
      refine hpack _ _ (fun j => ?_) (fun j => ?_) h
      · fin_cases j <;> simp
        all_goals exact lt_trans (ZMod.val_lt _) hlt2pow
      · fin_cases j <;> simp [h1lt]
        all_goals exact lt_trans (ZMod.val_lt _) hlt2pow
    have h0 : (0 : ℕ) = 1 := congrFun hvec 0
    exact absurd h0 (by decide)
  · have hvec : ![1, γ₁.val, 0, (show D.Lab from P₁).val, (show D.Lab from R₁).val] = ![0, a₂.val, b₂.val, 0, 0] := by
      refine hpack _ _ (fun j => ?_) (fun j => ?_) h
      · fin_cases j <;> simp [h1lt]
        all_goals exact lt_trans (ZMod.val_lt _) hlt2pow
      · fin_cases j <;> simp
        all_goals exact lt_trans (ZMod.val_lt _) hlt2pow
    have h0 : (1 : ℕ) = 0 := congrFun hvec 0
    exact absurd h0 (by decide)
  · have hvec : ![1, γ₁.val, 0, (show D.Lab from P₁).val, (show D.Lab from R₁).val] =
        ![1, γ₂.val, 0, (show D.Lab from P₂).val, (show D.Lab from R₂).val] := by
      refine hpack _ _ (fun j => ?_) (fun j => ?_) h
      · fin_cases j <;> simp [h1lt]
        all_goals exact lt_trans (ZMod.val_lt _) hlt2pow
      · fin_cases j <;> simp [h1lt]
        all_goals exact lt_trans (ZMod.val_lt _) hlt2pow
    have hγ : γ₁ = γ₂ := ZMod.val_injective _ (congrFun hvec 1)
    have hP : (show D.Lab from P₁) = (show D.Lab from P₂) := ZMod.val_injective _ (congrFun hvec 3)
    have hR : (show D.Lab from R₁) = (show D.Lab from R₂) := ZMod.val_injective _ (congrFun hvec 4)
    subst hγ
    change P₁ = P₂ at hP
    change R₁ = R₂ at hR
    subst hP hR; rfl

/-! ### Section 3: Reversible `Op` circuit engine and `postPerm` circuit -/

section CircuitEngine

open OAI.MetricKMedian.Binary QAlgorithms.LocalHamiltonian

lemma circUnitary_nil (n : ℕ) : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary]

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective
  simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective
  simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective
  simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty =>
      apply WithLp.ofLp_injective
      simp [act]
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i : ι) :
    (act A (ket i) : EuclideanSpace ℂ ι) = WithLp.toLp 2 (fun j => A j i) := by
  apply WithLp.ofLp_injective
  funext j
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ i : ι, act A (ket i) = act B (ket i)) : A = B := by
  ext j i
  have hj := congrFun (congrArg WithLp.ofLp (h i)) j
  simpa [act_ket] using hj

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (i : ι) :
    act (permMat f) (ket i) = ket (f i) := by
  apply WithLp.ofLp_injective
  funext j
  simp [act_ket, permMat, ket_apply, eq_comm]

lemma permMat_mul {ι : Type} [Fintype ι] [DecidableEq ι] (g f : ι → ι) :
    permMat g * permMat f = permMat (g ∘ f) := by
  apply matrix_eq_of_act_ket
  intro i
  rw [act_mul, act_permMat, act_permMat, act_permMat]
  rfl

lemma embedOp_one {k n : ℕ} (e : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) e = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · rw [if_pos h1]
    by_cases hcomp : y ∘ e = z ∘ e
    · have hyz : y = z := by
        funext a
        by_cases ha : a ∈ Set.range e
        · rcases ha with ⟨i, rfl⟩; exact congrFun hcomp i
        · exact h1 a ha
      subst hyz
      simp
    · have hyz : y ≠ z := fun h => hcomp (by subst h; rfl)
      simp [hcomp, hyz]
  · have hyz : y ≠ z := fun h => h1 fun a _ => by subst h; rfl
    rw [if_neg h1, if_neg hyz]

lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl
lemma wire2_0 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl
lemma wire2_1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire1 i) ↔ a ≠ i := by
    intro a
    constructor
    · intro h heq; apply h; exact ⟨0, by rw [wire1_apply, heq]⟩
    · intro h ⟨b, hb⟩; rw [wire1_apply] at hb; exact h hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire1_apply]
  change (if ∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a then M (y i) (z i) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (fun a ha => h1 a ((hrange a).mp ha)), if_pos h1]
  · rw [if_neg (fun h => h1 fun a ha => h a ((hrange a).mpr ha)), if_neg h1]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Fin n) (hij : i ≠ j) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
        (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) ↔ (a ≠ i ∧ a ≠ j) := by
    intro a
    constructor
    · intro h
      exact ⟨fun heq => h ⟨0, by rw [wire2_0, heq]⟩, fun heq => h ⟨1, by rw [wire2_1, heq]⟩⟩
    · rintro ⟨hi, hj⟩ ⟨b, hb⟩
      fin_cases b
      · change wire2 i j hij 0 = a at hb; rw [wire2_0] at hb; exact hi hb.symm
      · change wire2 i j hij 1 = a at hb; rw [wire2_1] at hb; exact hj hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire2_0, wire2_1]
  change (if ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a then
      M (y i, y j) (z i, z j) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (fun a ha => let h := (hrange a).mp ha; h1 a h.1 h.2), if_pos h1]
  · rw [if_neg (fun h => h1 fun a hi hj => h a ((hrange a).mpr ⟨hi, hj⟩)), if_neg h1]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (pauliX.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z = _
  rw [embedOp_wire1]
  simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z i (!z i)
    · subst hy; simp
    · rw [if_neg hy]
      have hne : y i = z i := by
        by_contra h
        apply hy
        funext a
        by_cases ha : a = i
        · subst ha; cases hyi : y a <;> cases hzi : z a <;> simp_all
        · simp [ha, hother a ha]
      simp [hne]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z i (!z i) := by
      intro h; apply hother; intro a ha; simp [h, ha]
    rw [if_neg hy]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
    (wire2 i j hij) y z = _
  rw [embedOp_wire2]
  simp only [cnot, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z j (xor (z j) (z i))
    · subst hy
      rw [if_pos rfl, if_pos ⟨by simp [hij], by simp⟩]
    · rw [if_neg hy]
      have hnot : ¬ (y i = z i ∧ y j = xor (z j) (z i)) := by
        rintro ⟨hi, hj⟩
        apply hy
        funext a
        by_cases haj : a = j
        · subst haj; simp [hj]
        · by_cases hai : a = i
          · subst hai; simp [hi, haj]
          · simp [haj, hother a hai haj]
      rw [if_neg hnot]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z j (xor (z j) (z i)) := by
      intro h; apply hother; intro a _ haj; simp [h, haj]
    rw [if_neg hy]

lemma act_x_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.x i]) (ket q) = ket (Function.update q i (!q i)) := by
  rw [instr_x_unitary, act_permMat]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  apply WithLp.ofLp_injective
  funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (phaseS.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [phaseS]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by
        funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [phaseS, Matrix.diagonal, hne]
    · rfl

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  apply WithLp.ofLp_injective
  funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [gateT]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by
        funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [gateT, Matrix.diagonal, hne]
    · rfl

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective
  funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  change embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_f : Function.update q i false = y ↔ y i = false := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i
        · subst ha; simp [h]
        · simp [ha, (hother a ha).symm]
    have hy_t : Function.update q i true = y ↔ y i = true := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i
        · subst ha; simp [h]
        · simp [ha, (hother a ha).symm]
    cases hyi : y i
    · have hf : Function.update q i false = y := hy_f.mpr hyi
      have ht : Function.update q i true ≠ y := fun h => by have := hy_t.mp h; simp_all
      rw [if_pos hf, if_neg ht]
      cases hqi : q i <;> simp
    · have hf : Function.update q i false ≠ y := fun h => by have := hy_f.mp h; simp_all
      have ht : Function.update q i true = y := hy_t.mpr hyi
      rw [if_neg hf, if_pos ht]
      cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hf : Function.update q i false ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    have ht : Function.update q i true ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    rw [if_neg hf, if_neg ht]
    simp

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  have h : tdg i = [.s i] ++ [.s i] ++ [.s i] ++ [.t i] := rfl
  rw [h]
  simp only [circUnitary_append, act_mul, act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]
    congr 1
    calc Complex.I * Complex.I * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4)
        = (Complex.I * Complex.I) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring
      _ = (-1) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by rw [Complex.I_mul_I]
      _ = -Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using (congrArg (fun r : ℝ => (r : ℂ)) hr)

def q3 (a b c : Bool) : Qubits 3
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl
@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl
@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by
  ext i; fin_cases i <;> rfl

lemma update_q3_2 (a b c x : Bool) : Function.update (q3 a b c) 2 x = q3 a b x := by
  ext i; fin_cases i <;> rfl

lemma update_q3_1 (a b c x : Bool) : Function.update (q3 a b c) 1 x = q3 a x c := by
  ext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, smul_add, smul_smul]
  rw [add_add_add_comm]
  congr 1
  · rw [← add_smul]; congr 1; ring
  · rw [← add_smul]; congr 1; ring

lemma ket3_cnot12 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 1 2 (by decide)]) (ket3 a b α β) =
      if b then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_1, q3_2, update_q3_2]
  cases b <;> simp [add_comm]

lemma ket3_cnot02 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 0 2 (by decide)]) (ket3 a b α β) =
      if a then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_0, q3_2, update_q3_2]
  cases a <;> simp [add_comm]

lemma ket3_t2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.t 2]) (ket3 a b α β) =
      ket3 a b α (Complex.exp (Complex.I * Real.pi / 4) * β) := by
  simp only [ket3, act_add, act_smul, act_t_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma ket3_tdg2 (a b : Bool) (α β : ℂ) :
    act (circUnitary (tdg 2)) (ket3 a b α β) =
      ket3 a b α ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * β) := by
  simp only [ket3, act_add, act_smul, act_tdg_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

def ccx3Mid : List (Instr 3) :=
  [.h 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .h 2]

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ [.t 1, .cnot 0 1 (by decide), .t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)]

lemma ccx3_length_eq : ccx3.length = 24 := rfl

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := by
    intro z; rw [← mul_assoc, omega_sq]
  have hωω' : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'ω : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z) = z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  have hsplit : ccx3Mid =
      [.h 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.h 2] := by
    simp [ccx3Mid, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by
    cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]
  simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02,
        if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl,
        ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 true false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_pos rfl, ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true,
        ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false true (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl,
        ket3_t2, hω2, ket3_h2]
      have h1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * β₀) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have h2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * α₀) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true (s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))))
        (s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))) = _
      rw [h1, h2]
      cases c <;> simp [ket3, α₀, β₀]

lemma act_ccx3_ket (q : Qubits 3) :
    act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  rw [q3_eq_iff q]
  change act (circUnitary ccx3) (ket (q3 (q 0) (q 1) (q 2))) =
      ket (Function.update (q3 (q 0) (q 1) (q 2)) 2 (xor (q 2) (q 0 && q 1)))
  rw [update_q3_2]
  have hsplit : ccx3 =
      ccx3Mid ++ [.t 1] ++ [.cnot 0 1 (by decide)] ++ [.t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)] := by
    simp [ccx3, List.append_assoc]
  rw [hsplit]
  simp only [circUnitary_append, act_mul, act_ccx3Mid_ket]
  change act (circUnitary [.cnot 0 1 (by decide)]) (act (circUnitary (tdg 1))
    (act (circUnitary [.t 0]) (act (circUnitary [.cnot 0 1 (by decide)])
      (act (circUnitary [.t 1]) ((if q 0 && q 1 then -Complex.I else 1) •
        ket (q3 (q 0) (q 1) (xor (q 2) (q 0 && q 1)))))))) = _
  have hω1 : Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) = 1 := by
    calc Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4))
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  have hω2 : (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4)
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  cases h0 : q 0 <;> cases h1 : q 1
  · simp only [act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, ↓reduceIte, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, smul_smul, hω2, one_smul]

lemma circUnitary_ccx3 :
    circUnitary ccx3 =
      permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  apply matrix_eq_of_act_ket
  intro q
  rw [act_ccx3_ket, act_permMat]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i
      have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]
      congr 1
      exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha
      have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu
      funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩; exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]; exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    refine Finset.sum_nbij' mkU (fun (u : Qubits n) (i : Fin k) => u (w i)) ?_ ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u _; exact Finset.mem_univ _
    · intro v _; funext i; exact hmkU_w v i
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _
      have hcomp : mkU v ∘ w = v := by funext i; exact hmkU_w v i
      rw [hcomp]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hiff : ((∀ a : Fin n, a ∉ Set.range e → y a = z a) ∧
      (∀ b : Fin m, b ∉ Set.range w → y (e b) = z (e b))) ↔
      (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) := by
    constructor
    · rintro ⟨h1, h2⟩ a ha
      by_cases hae : a ∈ Set.range e
      · rcases hae with ⟨b, rfl⟩; exact h2 b fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
      · exact h1 a hae
    · intro h
      refine ⟨fun a ha => h a fun ⟨i, hi⟩ => ha ⟨w i, by simpa using hi⟩, ?_⟩
      intro b hb; apply h (e b); rintro ⟨i, hi⟩; exact hb ⟨i, e.injective hi⟩
  have hc1 : (y ∘ e) ∘ w = y ∘ ⇑(w.trans e) := rfl
  have hc2 : (z ∘ e) ∘ w = z ∘ ⇑(w.trans e) := rfl
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · by_cases h2 : ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b
    · have h3 : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, hc1, hc2]
    · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3]
  · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3]

lemma instrApp_mapInstr {m n : ℕ} (e : Fin m ↪ Fin n) (ins : Instr m) :
    embedOp (instrApp (mapInstr e ins)).gate.mat (instrApp (mapInstr e ins)).wires =
      embedOp (instrApp ins).gate.mat ((instrApp ins).wires.trans e) := by
  cases ins with
  | h i | s i | t i | x i =>
    simp only [mapInstr, instrApp]; congr 1
  | cnot i j hij =>
    simp only [mapInstr, instrApp]; congr 1; ext a; fin_cases a <;> rfl

lemma circUnitary_mapCirc {m n : ℕ} (e : Fin m ↪ Fin n) (c : List (Instr m)) :
    circUnitary (mapCirc e c) = embedOp (circUnitary c) e := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g c ih =>
    have hc1 : mapCirc e (g :: c) = [mapInstr e g] ++ mapCirc e c := rfl
    have hc2 : g :: c = [g] ++ c := rfl
    rw [hc1, hc2, circUnitary_append, circUnitary_append, ih, embedOp_mul]
    congr 1
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    rw [instrApp_mapInstr, ← embedOp_trans]

def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

@[simp] lemma wire3_0 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 0 = i := rfl
@[simp] lemma wire3_1 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 1 = j := rfl
@[simp] lemma wire3_2 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 2 = k := rfl

lemma embedOp_wire3_ccx {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    embedOp (permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))))
        (wire3 i j k hij hik hjk) =
      permMat (fun q : Qubits n => Function.update q k (xor (q k) (q i && q j))) := by
  let e := wire3 i j k hij hik hjk
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z k (xor (z k) (z i && z j))
  · subst hy
    rw [if_pos rfl, if_pos]
    · rw [if_pos]
      funext a
      match a with
      | ⟨0, _⟩ => change Function.update z k (xor (z k) (z i && z j)) i = z i; exact Function.update_of_ne hik _ _
      | ⟨1, _⟩ => change Function.update z k (xor (z k) (z i && z j)) j = z j; exact Function.update_of_ne hjk _ _
      | ⟨2, _⟩ =>
        change Function.update z k (xor (z k) (z i && z j)) k = xor (z k) (z i && z j)
        exact Function.update_self _ _ _
    · intro a ha
      have hak : a ≠ k := fun heq => ha ⟨2, by rw [wire3_2, heq]⟩
      simp [hak]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ e = Function.update (z ∘ e) 2 (xor ((z ∘ e) 2) ((z ∘ e) 0 && (z ∘ e) 1))
      · exfalso
        apply hy
        funext a
        by_cases hak : a = k
        · rw [hak]; simpa [e] using congrFun h2 2
        · by_cases hai : a = i
          · rw [hai, Function.update_of_ne hik]; simpa [e] using congrFun h2 0
          · by_cases haj : a = j
            · rw [haj, Function.update_of_ne hjk]; simpa [e] using congrFun h2 1
            · have ha_range : a ∉ Set.range e := by
                rintro ⟨⟨b, hb_lt⟩, hb⟩
                rcases b with _ | _ | _ | _
                · change wire3 i j k hij hik hjk 0 = a at hb; rw [wire3_0] at hb; exact hai hb.symm
                · change wire3 i j k hij hik hjk 1 = a at hb; rw [wire3_1] at hb; exact haj hb.symm
                · change wire3 i j k hij hik hjk 2 = a at hb; rw [wire3_2] at hb; exact hak hb.symm
                · omega
              simpa [hak] using h1 a ha_range
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective
    funext q
    rw [ofLp_sum, Finset.sum_apply]
    simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective
    funext q
    rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]
  exact mul_nonneg hε (norm_nonneg ψ)

/-! ### Reversible `Op` engine on `ℕ → Bool` -/

abbrev Op := ℕ × ℕ × ℕ × ℕ
@[reducible] def opX (i : ℕ) : Op := (0, i, 0, 0)
@[reducible] def opCnot (c t : ℕ) : Op := (1, c, t, 0)
@[reducible] def opCcx (a b c : ℕ) : Op := (2, a, b, c)

def evalOp (op : Op) (s : ℕ → Bool) : ℕ → Bool :=
  if op.1 = 0 then Function.update s op.2.1 (!s op.2.1)
  else if op.1 = 1 then Function.update s op.2.2.1 (xor (s op.2.2.1) (s op.2.1))
  else if op.1 = 2 then Function.update s op.2.2.2 (xor (s op.2.2.2) (s op.2.1 && s op.2.2.1))
  else s

def evalOps (ops : List Op) (s : ℕ → Bool) : ℕ → Bool :=
  ops.foldl (fun st op => evalOp op st) s

def ValidOp (W : ℕ) (op : Op) : Prop :=
  (op.1 = 0 ∧ op.2.1 < W) ∨
  (op.1 = 1 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1) ∨
  (op.1 = 2 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
    op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2)

def opTarget (op : Op) : ℕ :=
  if op.1 = 0 then op.2.1 else if op.1 = 1 then op.2.2.1 else op.2.2.2

def opAllWires (P : ℕ → Prop) (op : Op) : Prop :=
  (op.1 = 0 ∧ P op.2.1) ∨
  (op.1 = 1 ∧ P op.2.1 ∧ P op.2.2.1) ∨
  (op.1 = 2 ∧ P op.2.1 ∧ P op.2.2.1 ∧ P op.2.2.2)

lemma ValidOp_mono {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) {op : Op} (hv : ValidOp W₁ op) : ValidOp W₂ op := by
  rcases hv with ⟨h0, h1⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨h0, lt_of_lt_of_le h1 h⟩
  · exact Or.inr (Or.inl ⟨h0, lt_of_lt_of_le h1 h, lt_of_lt_of_le h2 h, h3⟩)
  · exact Or.inr (Or.inr ⟨h0, lt_of_lt_of_le h1 h, lt_of_lt_of_le h2 h, lt_of_lt_of_le h3 h, h4, h5, h6⟩)

@[simp] lemma evalOps_nil (s : ℕ → Bool) : evalOps [] s = s := rfl
@[simp] lemma evalOps_cons (op : Op) (ops : List Op) (s : ℕ → Bool) :
    evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl
@[simp] lemma evalOps_append (l₁ l₂ : List Op) (s : ℕ → Bool) :
    evalOps (l₁ ++ l₂) s = evalOps l₂ (evalOps l₁ s) := List.foldl_append

lemma evalOp_involutive {W : ℕ} {op : Op} (hv : ValidOp W op) (s : ℕ → Bool) :
    evalOp op (evalOp op s) = s := by
  funext k
  rcases hv with ⟨h0, _⟩ | ⟨h1, _, _, hne⟩ | ⟨h2, _, _, _, _, h13, h23⟩
  · simp only [evalOp, h0, ↓reduceIte]
    by_cases hk : k = op.2.1 <;> simp [hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases hk : k = op.2.2.1
    · subst hk
      simp only [Function.update_self, Function.update_of_ne hne]
      cases s op.2.1 <;> cases s op.2.2.1 <;> rfl
    · simp [hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases hk : k = op.2.2.2
    · subst hk
      simp only [Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23]
      cases s op.2.1 <;> cases s op.2.2.1 <;> cases s op.2.2.2 <;> rfl
    · simp [hk]

lemma evalOps_reverse {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) (s : ℕ → Bool) :
    evalOps ops.reverse (evalOps ops s) = s := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih =>
    rw [List.reverse_cons, evalOps_append]
    have hs1 : evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl
    rw [hs1, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)) (evalOp op s),
      evalOps_cons, evalOps_nil]
    exact evalOp_involutive (hv op List.mem_cons_self) s

lemma evalOp_outside (op : Op) (s : ℕ → Bool) {k : ℕ} (hk : opTarget op ≠ k) :
    evalOp op s k = s k := by
  unfold evalOp
  split_ifs with h0 h1 h2
  · have hne : k ≠ op.2.1 := fun h => hk (by simp [opTarget, h0, h])
    simp [hne]
  · have hne : k ≠ op.2.2.1 := fun h => hk (by simp [opTarget, h1, h])
    simp [hne]
  · have hne : k ≠ op.2.2.2 := fun h => hk (by simp [opTarget, h2, h])
    simp [hne]
  · rfl

lemma evalOps_unchanged (ops : List Op) (s : ℕ → Bool) {k : ℕ} (hk : ∀ op ∈ ops, opTarget op ≠ k) :
    evalOps ops s k = s k := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [evalOps_cons, ih (evalOp op s) (fun g hg => hk g (List.mem_cons_of_mem op hg))]
    exact evalOp_outside op s (hk op List.mem_cons_self)

lemma opAllWires_target {P : ℕ → Prop} {op : Op} (h : opAllWires P op) : P (opTarget op) := by
  rcases h with ⟨h0, h1⟩ | ⟨h1, _, h2⟩ | ⟨h2, _, _, h3⟩
  · simpa [opTarget, h0] using h1
  · simpa [opTarget, h1] using h2
  · simpa [opTarget, h2] using h3

lemma opAllWires_mono {P Q : ℕ → Prop} (h : ∀ k, P k → Q k) {op : Op} (hp : opAllWires P op) :
    opAllWires Q op := by
  rcases hp with ⟨h0, h1⟩ | ⟨h1, ha, hb⟩ | ⟨h2, ha, hb, hc⟩
  · exact Or.inl ⟨h0, h _ h1⟩
  · exact Or.inr (Or.inl ⟨h1, h _ ha, h _ hb⟩)
  · exact Or.inr (Or.inr ⟨h2, h _ ha, h _ hb, h _ hc⟩)

lemma evalOp_congr_on (P : ℕ → Prop) {op : Op} (hp : opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOp op s₁ k = evalOp op s₂ k := by
  intro k hk
  rcases hp with ⟨h0, h1⟩ | ⟨h1, ha, hb⟩ | ⟨h2, ha, hb, hc⟩
  · simp only [evalOp, h0, ↓reduceIte]
    by_cases heq : k = op.2.1
    · subst heq; simp [hs _ hk]
    · simp [heq, hs k hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases heq : k = op.2.2.1
    · subst heq; simp [hs _ ha, hs _ hb]
    · simp [heq, hs k hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases heq : k = op.2.2.2
    · subst heq; simp [hs _ ha, hs _ hb, hs _ hc]
    · simp [heq, hs k hk]

lemma evalOps_congr_on (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk
    rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hp g (List.mem_cons_of_mem op hg))
      (evalOp_congr_on P (hp op List.mem_cons_self) hs) k hk

lemma evalOps_preserves_not (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    (s : ℕ → Bool) : ∀ k, ¬ P k → evalOps ops s k = s k := by
  intro k hnk
  exact evalOps_unchanged ops s fun op hop heq => hnk (heq ▸ opAllWires_target (hp op hop))

lemma evalOps_bennett_at {W : ℕ} (outP : ℕ → Prop) (compOps copyOps : List Op) (s : ℕ → Bool)
    (hcompV : ∀ op ∈ compOps, ValidOp W op)
    (hcompW : ∀ op ∈ compOps, opAllWires (fun k => ¬ outP k) op)
    (hcopy_out : ∀ k, ¬ outP k → evalOps copyOps (evalOps compOps s) k = evalOps compOps s k) :
    (∀ k, ¬ outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k = s k) ∧
    (∀ k, outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k =
      evalOps copyOps (evalOps compOps s) k) := by
  have hrevW : ∀ op ∈ compOps.reverse, opAllWires (fun k => ¬ outP k) op := fun op hop =>
    hcompW op (List.mem_reverse.mp hop)
  rw [evalOps_append, evalOps_append]
  constructor
  · intro k hk
    have hcongr := evalOps_congr_on (fun j => ¬ outP j) compOps.reverse hrevW hcopy_out k hk
    rw [hcongr, evalOps_reverse compOps hcompV s]
  · intro k hk
    exact evalOps_preserves_not (fun j => ¬ outP j) compOps.reverse hrevW _ k (not_not.mpr hk)

def expandOp (W : ℕ) (op : Op) : List (Instr W) :=
  if op.1 = 0 then
    if hi : op.2.1 < W then [.x ⟨op.2.1, hi⟩] else []
  else if op.1 = 1 then
    if hct : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1 then
      [.cnot ⟨op.2.1, hct.1⟩ ⟨op.2.2.1, hct.2.1⟩ (fun h => hct.2.2 (congrArg Fin.val h))]
    else []
  else if op.1 = 2 then
    if habc : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
        op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2 then
      mapCirc (wire3 ⟨op.2.1, habc.1⟩ ⟨op.2.2.1, habc.2.1⟩ ⟨op.2.2.2, habc.2.2.1⟩
        (fun h => habc.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.2 (congrArg Fin.val h))) ccx3
    else []
  else []

def compileOps (W : ℕ) (ops : List Op) : List (Instr W) :=
  ops.flatMap (expandOp W)

lemma compileOps_append (W : ℕ) (l₁ l₂ : List Op) :
    compileOps W (l₁ ++ l₂) = compileOps W l₁ ++ compileOps W l₂ := by
  simp [compileOps]

lemma expandOp_length_le (W : ℕ) (op : Op) : (expandOp W op).length ≤ 24 := by
  unfold expandOp
  split_ifs
  all_goals simp [mapCirc, ccx3_length_eq]

lemma compileOps_length_le (W : ℕ) (ops : List Op) :
    (compileOps W ops).length ≤ 24 * ops.length := by
  induction ops with
  | nil => simp [compileOps]
  | cons op ops ih =>
    simp only [compileOps, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := expandOp_length_le W op
    have h2 : (ops.flatMap (expandOp W)).length ≤ 24 * ops.length := ih
    omega

def toInf {W : ℕ} (q : Qubits W) : ℕ → Bool := fun k => if hk : k < W then q ⟨k, hk⟩ else false
def ofInf {W : ℕ} (s : ℕ → Bool) : Qubits W := fun i => s i.val

@[simp] lemma ofInf_toInf {W : ℕ} (q : Qubits W) : ofInf (toInf q) = q := by
  funext i; simp [ofInf, toInf, i.isLt]

lemma toInf_ofInf_agree {W : ℕ} (s : ℕ → Bool) : ∀ k < W, toInf (ofInf s : Qubits W) k = s k := by
  intro k hk; simp [toInf, ofInf, hk]

lemma evalOp_agree {W : ℕ} {op : Op} (hv : ValidOp W op) {s₁ s₂ : ℕ → Bool}
    (hs : ∀ k < W, s₁ k = s₂ k) : ∀ k < W, evalOp op s₁ k = evalOp op s₂ k := by
  have hop : opAllWires (fun k => k < W) op := by
    rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, _⟩ | ⟨h2, ha, hb, hc, _, _, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h1, ha, hb⟩)
    · exact Or.inr (Or.inr ⟨h2, ha, hb, hc⟩)
  exact evalOp_congr_on (fun k => k < W) hop hs

lemma evalOps_agree {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k < W, s₁ k = s₂ k) :
    ∀ k < W, evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk
    rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (evalOp_agree (hv op List.mem_cons_self) hs) k hk

lemma circUnitary_expandOp {W : ℕ} {op : Op} (hv : ValidOp W op) :
    circUnitary (expandOp W op) = permMat (fun q : Qubits W => ofInf (evalOp op (toInf q))) := by
  rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, hne⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
  · simp only [expandOp, h0, ↓reduceIte, ↓reduceDIte, h1, instr_x_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a
    simp only [ofInf, toInf, evalOp, h0, ↓reduceIte, Function.update_apply]
    by_cases ha' : a.val = op.2.1
    · have : a = ⟨op.2.1, h1⟩ := Fin.ext ha'
      subst this; simp [h1]
    · have : a ≠ ⟨op.2.1, h1⟩ := fun h => ha' (congrArg Fin.val h)
      simp [ha', this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_pos h1, dif_pos ⟨ha, hb, hne⟩, instr_cnot_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a
    simp only [ofInf, toInf, evalOp, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.1
    · have : a = ⟨op.2.2.1, hb⟩ := Fin.ext h
      subst this; simp [ha, hb]
    · have : a ≠ ⟨op.2.2.1, hb⟩ := fun h' => h (congrArg Fin.val h')
      simp [h, this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_neg (by omega), if_pos h2,
      dif_pos ⟨ha, hb, hc, h12, h13, h23⟩, circUnitary_mapCirc, circUnitary_ccx3,
      embedOp_wire3_ccx]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a
    simp only [ofInf, toInf, evalOp, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.2
    · have : a = ⟨op.2.2.2, hc⟩ := Fin.ext h
      subst this; simp [ha, hb, hc]
    · have : a ≠ ⟨op.2.2.2, hc⟩ := fun h' => h (congrArg Fin.val h')
      simp [h, this, a.isLt]

lemma circUnitary_compileOps {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    circUnitary (compileOps W ops) = permMat (fun q : Qubits W => ofInf (evalOps ops (toInf q))) := by
  induction ops with
  | nil =>
    simp only [compileOps, List.flatMap_nil, circUnitary_nil, evalOps_nil, ofInf_toInf]
    ext y z
    simp [permMat, Matrix.one_apply]
  | cons op ops ih =>
    have hc : compileOps W (op :: ops) = expandOp W op ++ compileOps W ops := rfl
    rw [hc, circUnitary_append, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)),
      circUnitary_expandOp (hv op List.mem_cons_self), permMat_mul]
    congr 1
    funext q i
    simp only [Function.comp_apply, ofInf]
    exact evalOps_agree ops (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (toInf_ofInf_agree (evalOp op (toInf q))) i.val i.isLt

/-! ### Bit-level arithmetic helpers and `Op` macros -/

lemma natBits_getElem?_getD (n i : ℕ) : n.bits[i]?.getD false = n.testBit i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      rw [Nat.bits_append_bit n b hne]
      cases i with
      | zero => cases b <;> simp [Nat.bit, Nat.testBit_zero]
      | succ i =>
        simp only [List.getElem?_cons_succ]
        rw [ih i, Nat.testBit_bit_succ]

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  induction n using Nat.binaryRec generalizing k with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      rw [Nat.bits_append_bit n b hne, List.length_cons]
      have hbv := Nat.bit_val b n
      cases k with
      | zero =>
        simp only [Nat.pow_zero]
        constructor <;> intro h <;> cases b <;> simp_all
      | succ k =>
        rw [Nat.pow_succ']
        have ihk := @ih k
        cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] at hbv <;> omega

lemma bits_length_sub_one_eq_clog2 {m : ℕ} (hm : 1 ≤ m) :
    (m - 1).bits.length = Nat.clog 2 m := by
  apply Nat.le_antisymm
  · rw [natBits_length_le_iff]
    have h := (Nat.clog_le_iff_le_pow (by decide) (x := m) (y := Nat.clog 2 m)).mp le_rfl
    omega
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    have h := natBits_length_le_iff.mp (le_refl (m - 1).bits.length)
    omega

lemma packNat_eval (k L : ℕ) (u : Fin k → ℕ) (j : Fin (k * L)) :
    packNat k L u j =
      (u ⟨j.val / L, Nat.div_lt_of_lt_mul (mul_comm k L ▸ j.isLt)⟩).testBit (j.val % L) :=
  rfl

def rangeFuel (fuel : List ℕ) (n : ℕ) : List ℕ :=
  fuel.filter (fun i => decide (i < n))

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have h : (List.range n).filter (fun i => decide (i < n)) = (List.range n).filter (fun _ => true) :=
      List.filter_congr (fun i hi => by rw [List.mem_range] at hi; simp [hi])
    rw [h, List.filter_true]
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    have hnot : ¬ (n + d < n) := by omega
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ih (by omega)

lemma rangeFuel_eq_range {N n : ℕ} (hn : n ≤ N) :
    rangeFuel (List.range N) n = List.range n :=
  filter_range_lt_eq hn

def cnotCopyOps (fuel : List ℕ) (src dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opCnot (src + i) (dst + i))

def ctrlCopyOps (fuel : List ℕ) (ctrl src dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opCcx ctrl (src + i) (dst + i))

def ctrlCopyInvOps (fuel : List ℕ) (ctrl src dst len : ℕ) : List Op :=
  [opX ctrl] ++ ctrlCopyOps fuel ctrl src dst len ++ [opX ctrl]

def swapRangeOps (fuel : List ℕ) (a b len : ℕ) : List Op :=
  (rangeFuel fuel len).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])

def initConstOps (fuel : List ℕ) (dst val len : ℕ) : List Op :=
  ((rangeFuel fuel len).filter (fun i => val.bits[i]?.getD false)).map (fun i => opX (dst + i))

def flipRangeOps (fuel : List ℕ) (dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opX (dst + i))

def rippleAddOps (fuel : List ℕ) (a b d c len : ℕ) : List Op :=
  (rangeFuel fuel len).flatMap (fun i =>
    [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
     opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
     opCnot (c + i) (d + i)])

lemma cnotCopyOps_valid {W N src dst len : ℕ} (hN : len ≤ N)
    (h1 : src + len ≤ W) (h2 : dst + len ≤ W) (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ cnotCopyOps (List.range N) src dst len, ValidOp W op := by
  intro op hop
  simp only [cnotCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp [ValidOp, opCnot]
  exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma ctrlCopyOps_valid {W N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : ctrl < W) (h1 : src + len ≤ W) (h2 : dst + len ≤ W)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ ctrlCopyOps (List.range N) ctrl src dst len, ValidOp W op := by
  intro op hop
  simp only [ctrlCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp [ValidOp, opCcx]
  exact Or.inr (Or.inr ⟨rfl, hc, by omega, by omega, by omega, by omega, by omega⟩)

lemma ctrlCopyInvOps_valid {W N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : ctrl < W) (h1 : src + len ≤ W) (h2 : dst + len ≤ W)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ ctrlCopyInvOps (List.range N) ctrl src dst len, ValidOp W op := by
  intro op hop
  simp only [ctrlCopyInvOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with (rfl | h) | rfl
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_valid hN hc h1 h2 hc1 hc2 hdisj op h
  · exact Or.inl ⟨rfl, hc⟩

lemma swapRangeOps_valid {W N a b len : ℕ} (hN : len ≤ N)
    (h1 : a + len ≤ W) (h2 : b + len ≤ W) (hdisj : a + len ≤ b ∨ b + len ≤ a) :
    ∀ op ∈ swapRangeOps (List.range N) a b len, ValidOp W op := by
  intro op hop
  simp only [swapRangeOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl⟩ <;>
    (dsimp [ValidOp, opCnot]; exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩))

lemma initConstOps_valid {W N dst val len : ℕ} (hN : len ≤ N) (h : dst + len ≤ W) :
    ∀ op ∈ initConstOps (List.range N) dst val len, ValidOp W op := by
  intro op hop
  simp only [initConstOps, rangeFuel_eq_range hN, List.mem_map, List.mem_filter,
    List.mem_range] at hop
  rcases hop with ⟨i, ⟨hi, _⟩, rfl⟩
  dsimp [ValidOp, opX]
  exact Or.inl ⟨rfl, by omega⟩

lemma flipRangeOps_valid {W N dst len : ℕ} (hN : len ≤ N) (h : dst + len ≤ W) :
    ∀ op ∈ flipRangeOps (List.range N) dst len, ValidOp W op := by
  intro op hop
  simp only [flipRangeOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp [ValidOp, opX]
  exact Or.inl ⟨rfl, by omega⟩

lemma rippleAddOps_valid {W N a b d c len : ℕ} (hN : len ≤ N)
    (ha : a + len ≤ W) (hb : b + len ≤ W) (hd : d + len ≤ W) (hc : c + len + 1 ≤ W)
    (hab : a + len ≤ b ∨ b + len ≤ a) (had : a + len ≤ d ∨ d + len ≤ a)
    (hac : a + len ≤ c ∨ c + len + 1 ≤ a) (hbd : b + len ≤ d ∨ d + len ≤ b)
    (hbc : b + len ≤ c ∨ c + len + 1 ≤ b) (hdc : d + len ≤ c ∨ c + len + 1 ≤ d) :
    ∀ op ∈ rippleAddOps (List.range N) a b d c len, ValidOp W op := by
  intro op hop
  simp only [rippleAddOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩
  · dsimp [ValidOp, opCnot]; exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · dsimp [ValidOp, opCnot]; exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · dsimp [ValidOp, opCcx]; exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · dsimp [ValidOp, opCcx]; exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · dsimp [ValidOp, opCnot]; exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma cnotCopyOps_eval {N src dst len : ℕ} (hN : len ≤ N)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (cnotCopyOps (List.range N) src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (s (src + (k - dst))) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opCnot (src + i) (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (s (src + (k - dst))) else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons,
        evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst, hst]
        have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have hsrc : ¬ (dst ≤ src + m ∧ src + m < dst + m) := by omega
        have hin : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_pos hin, if_neg hsrc, if_neg (fun h => hlt h.2), show dst + m - dst = m by omega]
      · rw [if_neg hkm, hst]
        split_ifs <;> first | rfl | omega
  intro k
  simpa [cnotCopyOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma ctrlCopyOps_eval {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (_hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (ctrlCopyOps (List.range N) ctrl src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (s ctrl && s (src + (k - dst))) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opCcx ctrl (src + i) (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (s ctrl && s (src + (k - dst))) else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons,
        evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst, hst, hst]
        have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have hctrl : ¬ (dst ≤ ctrl ∧ ctrl < dst + m) := by omega
        have hsrc : ¬ (dst ≤ src + m ∧ src + m < dst + m) := by omega
        have hin : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_pos hin, if_neg hctrl, if_neg hsrc, if_neg (fun h => hlt h.2),
          show dst + m - dst = m by omega]
      · rw [if_neg hkm, hst]
        split_ifs <;> first | rfl | omega
  intro k
  simpa [ctrlCopyOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma ctrlCopyInvOps_eval {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (ctrlCopyInvOps (List.range N) ctrl src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (!(s ctrl) && s (src + (k - dst))) else s k := by
  intro k
  simp only [ctrlCopyInvOps, evalOps_append, evalOps_cons, evalOps_nil]
  have hmid := ctrlCopyOps_eval hN hc1 hc2 hdisj (evalOp (opX ctrl) s)
  simp only [evalOp, opX, ↓reduceIte, Function.update_apply] at hmid ⊢
  by_cases hk : k = ctrl
  · rw [hk, if_pos rfl, hmid]
    have hnc : ¬ (dst ≤ ctrl ∧ ctrl < dst + len) := by omega
    rw [if_neg hnc, if_neg hnc, if_pos rfl]
    cases s ctrl <;> rfl
  · rw [if_neg hk, hmid]
    have hcc : ∀ i, i < len → src + i ≠ ctrl := by intro i hi; omega
    by_cases hrange : dst ≤ k ∧ k < dst + len
    · have hcneq : src + (k - dst) ≠ ctrl := hcc (k - dst) (by omega)
      rw [if_pos hrange, if_pos hrange, if_neg hk, if_neg hcneq]
    · rw [if_neg hrange, if_neg hrange, if_neg hk]

lemma swapRangeOps_eval {N a b len : ℕ} (hN : len ≤ N)
    (hdisj : a + len ≤ b ∨ b + len ≤ a) (s : ℕ → Bool) :
    ∀ k, evalOps (swapRangeOps (List.range N) a b len) s k =
      if a ≤ k ∧ k < a + len then s (b + (k - a))
      else if b ≤ k ∧ k < b + len then s (a + (k - b))
      else s k := by
  have hstep : ∀ (i : ℕ) (hi : i < len) (st : ℕ → Bool) k,
      evalOps [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)] st k =
        if k = a + i then st (b + i) else if k = b + i then st (a + i) else st k := by
    intro i hi st k
    have hne : a + i ≠ b + i := by omega
    simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      Function.update_apply]
    by_cases ha : k = a + i
    · rw [ha]
      simp only [↓reduceIte, hne]
      cases st (b + i) <;> cases st (a + i) <;> rfl
    · by_cases hb : k = b + i
      · rw [hb]
        have hba : b + i ≠ a + i := hne.symm
        simp only [↓reduceIte, hba, hne]
        cases st (b + i) <;> cases st (a + i) <;> rfl
      · simp only [if_neg ha, if_neg hb]
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])) s k =
        if a ≤ k ∧ k < a + m then s (b + (k - a))
        else if b ≤ k ∧ k < b + m then s (a + (k - b))
        else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp; split_ifs <;> first | rfl | omega
    | succ m ih =>
      intro k
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      rw [hstep m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)]
      have hst := ih (Nat.le_of_lt hm)
      rw [hst, hst, hst]
      by_cases hka : k = a + m
      · rw [hka]
        have h1 : a ≤ a + m ∧ a + m < a + (m + 1) := by omega
        have h2 : ¬ (a ≤ b + m ∧ b + m < a + m) := by omega
        have h3 : ¬ (b ≤ b + m ∧ b + m < b + m) := by omega
        rw [if_pos rfl, if_pos h1, if_neg h2, if_neg h3]
        congr 1; omega
      · by_cases hkb : k = b + m
        · rw [hkb]
          have hna0 : b + m ≠ a + m := by omega
          have h1 : ¬ (a ≤ b + m ∧ b + m < a + (m + 1)) := by omega
          have h2 : b ≤ b + m ∧ b + m < b + (m + 1) := by omega
          have h3 : ¬ (a ≤ a + m ∧ a + m < a + m) := by omega
          have h4 : ¬ (b ≤ a + m ∧ a + m < b + m) := by omega
          rw [if_neg hna0, if_pos rfl, if_neg h1, if_pos h2, if_neg h3, if_neg h4]
          congr 1; omega
        · rw [if_neg hka, if_neg hkb]
          split_ifs <;> first | (congr 1; omega) | rfl
  intro k
  simpa [swapRangeOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma initConstOps_eval {N dst val len : ℕ} (hN : len ≤ N) (s : ℕ → Bool) :
    ∀ k, evalOps (initConstOps (List.range N) dst val len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (val.testBit (k - dst)) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps (((List.range m).filter (fun i => val.bits[i]?.getD false)).map (fun i => opX (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (val.testBit (k - dst)) else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      have hst := ih (Nat.le_of_lt hm)
      cases hbit : val.bits[m]?.getD false
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [hst]
        by_cases hkm : k = dst + m
        · rw [hkm]
          have htb : val.testBit m = false := by rw [← natBits_getElem?_getD, hbit]
          have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
          have h2 : ¬ (dst ≤ dst + m ∧ dst + m < dst + m) := by omega
          rw [if_neg h2, if_pos h1, show dst + m - dst = m by omega, htb, Bool.xor_false]
        · split_ifs <;> first | rfl | omega
      · simp only [↓reduceIte, List.map_append, List.map_singleton, evalOps_append, evalOps_cons,
          evalOps_nil]
        simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
        by_cases hkm : k = dst + m
        · rw [hkm, if_pos rfl, hst]
          have htb : val.testBit m = true := by rw [← natBits_getElem?_getD, hbit]
          have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
          have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
          rw [if_neg (fun h => hlt h.2), if_pos h1, show dst + m - dst = m by omega, htb,
            Bool.xor_true]
        · rw [if_neg hkm, hst]
          split_ifs <;> first | rfl | omega
  intro k
  simpa [initConstOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma flipRangeOps_eval {N dst len : ℕ} (hN : len ≤ N) (s : ℕ → Bool) :
    ∀ k, evalOps (flipRangeOps (List.range N) dst len) s k =
      if dst ≤ k ∧ k < dst + len then !s k else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opX (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then !s k else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons,
        evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst]
        have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_neg (fun h => hlt h.2), if_pos h1]
      · rw [if_neg hkm, hst]
        split_ifs <;> first | rfl | omega
  intro k
  simpa [flipRangeOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma rippleAdd_bit_carry (x y : ℕ) (cin : Bool) (i : ℕ) :
    let tot := x + y + cin.toNat
    let c := fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)
    tot.testBit i = xor (xor (x.testBit i) (y.testBit i)) (c i) ∧
    c (i + 1) = xor (x.testBit i && y.testBit i) (xor (x.testBit i) (y.testBit i) && c i) := by
  intro tot c
  set r := x % 2 ^ i + y % 2 ^ i + cin.toNat
  have hx : x % 2 ^ (i + 1) = x % 2 ^ i + (x.testBit i).toNat * 2 ^ i := by
    rw [Nat.mod_pow_succ]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  have hy : y % 2 ^ (i + 1) = y % 2 ^ i + (y.testBit i).toNat * 2 ^ i := by
    rw [Nat.mod_pow_succ]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with h | h <;> simp [h]
  have hdiv : tot / 2 ^ i = x / 2 ^ i + y / 2 ^ i + (r / 2 ^ i) := by
    have hxt := Nat.div_add_mod x (2 ^ i)
    have hyt := Nat.div_add_mod y (2 ^ i)
    have hsum : tot = r + (x / 2 ^ i + y / 2 ^ i) * 2 ^ i := by
      dsimp [tot, r]; linarith
    rw [hsum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
  have htb : ∀ n : ℕ, n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
    intro n
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]
  have hrbnd : r < 2 * 2 ^ i := by
    have h1 := Nat.mod_lt x (Nat.two_pow_pos i)
    have h2 := Nat.mod_lt y (Nat.two_pow_pos i)
    dsimp [r]; cases cin <;> simp <;> omega
  have hci : c i = decide (r / 2 ^ i = 1) := by
    dsimp [c]
    change decide (2 ^ i ≤ r) = decide (r / 2 ^ i = 1)
    by_cases hle : 2 ^ i ≤ r
    · have hdiv1 : r / 2 ^ i = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by simpa [two_mul] using hrbnd)
      rw [decide_eq_true hle, decide_eq_true hdiv1]
    · have hdiv0 : r / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [decide_eq_false hle, decide_eq_false (by omega)]
  have htot_bit : tot.testBit i = xor (xor (x.testBit i) (y.testBit i)) (c i) := by
    rw [htb tot, htb x, htb y, hci, hdiv]
    have hrl : r / 2 ^ i < 2 := Nat.div_lt_of_lt_mul (mul_comm 2 (2 ^ i) ▸ hrbnd)
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with hx0 | hx0 <;>
      rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with hy0 | hy0 <;>
      rcases hrl_eq : r / 2 ^ i with _ | _ | _
    · rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0]; simp
    · rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0]; simp
    · omega
    · rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0]; simp
    · rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0]; simp
    · omega
    · rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0]; simp
    · rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0]; simp
    · omega
    · rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0]; simp
    · rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0]; simp
    · omega
  refine ⟨htot_bit, ?_⟩
  dsimp [c]
  have hr2 : x % 2 ^ (i + 1) + y % 2 ^ (i + 1) + cin.toNat =
      r + ((x.testBit i).toNat + (y.testBit i).toNat) * 2 ^ i := by
    rw [hx, hy]; dsimp [r]; ring
  rw [hr2, Nat.pow_succ']
  have hr_def : x % 2 ^ i + y % 2 ^ i + cin.toNat = r := rfl
  rw [hr_def]
  by_cases hci_b : 2 ^ i ≤ r <;> cases hbx : x.testBit i <;> cases hby : y.testBit i
  · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul]
    rw [decide_eq_false (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.one_mul]
    rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.one_mul]
    rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_true]
    rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul]
    rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.one_mul]
    rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.one_mul]
    rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_true]
    rw [decide_eq_true (by omega), decide_eq_false hci_b]; rfl

lemma rippleAddOps_eval {N a b d c len : ℕ} (hN : len ≤ N)
    (_hab : a + len ≤ b ∨ b + len ≤ a) (had : a + len ≤ d ∨ d + len ≤ a)
    (hac : a + len ≤ c ∨ c + len + 1 ≤ a) (hbd : b + len ≤ d ∨ d + len ≤ b)
    (hbc : b + len ≤ c ∨ c + len + 1 ≤ b) (hdc : d + len ≤ c ∨ c + len + 1 ≤ d)
    (x y : ℕ) (cin : Bool) (s : ℕ → Bool)
    (ha_val : ∀ i < len, s (a + i) = x.testBit i)
    (hb_val : ∀ i < len, s (b + i) = y.testBit i)
    (hd_zero : ∀ i < len, s (d + i) = false)
    (hc_zero : s c = cin ∧ ∀ i < len, s (c + i + 1) = false) :
    ∀ k, evalOps (rippleAddOps (List.range N) a b d c len) s k =
      if d ≤ k ∧ k < d + len then (x + y + cin.toNat).testBit (k - d)
      else if c + 1 ≤ k ∧ k < c + len + 1 then
        decide (2 ^ (k - c) ≤ x % 2 ^ (k - c) + y % 2 ^ (k - c) + cin.toNat)
      else s k := by
  let carry := fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)
  have hcarry0 : carry 0 = cin := by
    cases cin <;> simp [carry, Nat.mod_one]
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).flatMap (fun i =>
        [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
         opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
         opCnot (c + i) (d + i)])) s k =
        if d ≤ k ∧ k < d + m then (x + y + cin.toNat).testBit (k - d)
        else if c + 1 ≤ k ∧ k < c + m + 1 then carry (k - c)
        else s k := by
    intro m hm
    induction m with
    | zero =>
      intro k; simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
      split_ifs <;> first | rfl | omega
    | succ m ih =>
      intro k
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      set st := evalOps ((List.range m).flatMap (fun i =>
        [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
         opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
         opCnot (c + i) (d + i)])) s
      have hst : ∀ j, st j =
          if d ≤ j ∧ j < d + m then (x + y + cin.toNat).testBit (j - d)
          else if c + 1 ≤ j ∧ j < c + m + 1 then carry (j - c)
          else s j := ih (Nat.le_of_lt hm)
      have hm_lt : m < len := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have h_am : st (a + m) = x.testBit m := by
        rw [hst]; split_ifs with h1 h2
        · omega
        · omega
        · exact ha_val m hm_lt
      have h_bm : st (b + m) = y.testBit m := by
        rw [hst]; split_ifs with h1 h2
        · omega
        · omega
        · exact hb_val m hm_lt
      have h_dm : st (d + m) = false := by
        rw [hst]; split_ifs with h1 h2
        · omega
        · omega
        · exact hd_zero m hm_lt
      have h_cm : st (c + m) = carry m := by
        rw [hst]
        cases m with
        | zero =>
          have h1 : ¬ (d ≤ c + 0 ∧ c + 0 < d + 0) := by omega
          have h2 : ¬ (c + 1 ≤ c + 0 ∧ c + 0 < c + 0 + 1) := by omega
          rw [if_neg h1, if_neg h2, Nat.add_zero, hc_zero.1, hcarry0]
        | succ m' =>
          have h1 : ¬ (d ≤ c + (m' + 1) ∧ c + (m' + 1) < d + (m' + 1)) := by omega
          have h2 : c + 1 ≤ c + (m' + 1) ∧ c + (m' + 1) < c + (m' + 1) + 1 := by omega
          rw [if_neg h1, if_pos h2]
          congr 1; omega
      have h_cm1 : st (c + m + 1) = false := by
        rw [hst]; split_ifs with h1 h2
        · omega
        · omega
        · exact hc_zero.2 m hm_lt
      have hbc_step := rippleAdd_bit_carry x y cin m
      have hne_ad : a + m ≠ d + m := by omega
      have hne_bd : b + m ≠ d + m := by omega
      have hne_cd : c + m ≠ d + m := by omega
      have hne_ac : a + m ≠ c + m + 1 := by omega
      have hne_bc : b + m ≠ c + m + 1 := by omega
      have hne_dc : d + m ≠ c + m + 1 := by omega
      have hne_cc : c + m ≠ c + m + 1 := by omega
      simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, opCcx, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        Function.update_apply]
      by_cases hkd : k = d + m
      · rw [hkd]
        simp only [↓reduceIte, hne_bd, hne_cd, hne_dc, hne_cc, h_dm, h_am, h_bm, h_cm]
        have h1 : d ≤ d + m ∧ d + m < d + (m + 1) := by omega
        rw [if_pos h1, show d + m - d = m by omega, hbc_step.1]
        change (false ^^ x.testBit m ^^ y.testBit m ^^ carry m) =
          (x.testBit m ^^ y.testBit m ^^ carry m)
        cases x.testBit m <;> cases y.testBit m <;> cases carry m <;> rfl
      · by_cases hkc1 : k = c + m + 1
        · rw [hkc1]
          simp only [↓reduceIte, hne_ad, hne_bd, hne_cd, hne_dc, hne_dc.symm, hne_cc,
            h_dm, h_am, h_bm, h_cm, h_cm1]
          have h1 : ¬ (d ≤ c + m + 1 ∧ c + m + 1 < d + (m + 1)) := by omega
          have h2 : c + 1 ≤ c + m + 1 ∧ c + m + 1 < c + (m + 1) + 1 := by omega
          rw [if_neg h1, if_pos h2, show c + m + 1 - c = m + 1 by omega]
          change _ = (fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)) (m + 1)
          rw [hbc_step.2]
          change (false ^^ x.testBit m && y.testBit m ^^ (false ^^ x.testBit m ^^ y.testBit m) && carry m) =
            (x.testBit m && y.testBit m ^^ (x.testBit m ^^ y.testBit m) && carry m)
          cases x.testBit m <;> cases y.testBit m <;> cases carry m <;> rfl
        · simp only [hkd, hkc1, ↓reduceIte]
          rw [hst]
          split_ifs <;> first | (congr 1; omega) | rfl
  intro k
  simpa [rippleAddOps, rangeFuel_eq_range hN, carry] using haux len le_rfl k

/-! ### `opAllWires` lemmas and modular arithmetic Bennett blocks -/

lemma cnotCopyOps_wires {P : ℕ → Prop} {N src dst len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ cnotCopyOps (List.range N) src dst len, opAllWires P op := by
  intro op hop
  simp only [cnotCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2⟩)

lemma ctrlCopyOps_wires {P : ℕ → Prop} {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ ctrlCopyOps (List.range N) ctrl src dst len, opAllWires P op := by
  intro op hop
  simp only [ctrlCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  exact Or.inr (Or.inr ⟨rfl, hc, (h i hi).1, (h i hi).2⟩)

lemma initConstOps_wires {P : ℕ → Prop} {N dst val len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (dst + i)) :
    ∀ op ∈ initConstOps (List.range N) dst val len, opAllWires P op := by
  intro op hop
  simp only [initConstOps, rangeFuel_eq_range hN, List.mem_map, List.mem_filter,
    List.mem_range] at hop
  rcases hop with ⟨i, ⟨hi, _⟩, rfl⟩
  exact Or.inl ⟨rfl, h i hi⟩

lemma flipRangeOps_wires {P : ℕ → Prop} {N dst len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (dst + i)) :
    ∀ op ∈ flipRangeOps (List.range N) dst len, opAllWires P op := by
  intro op hop
  simp only [flipRangeOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  exact Or.inl ⟨rfl, h i hi⟩

lemma rippleAddOps_wires {P : ℕ → Prop} {N a b d c len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (a + i) ∧ P (b + i) ∧ P (d + i) ∧ P (c + i) ∧ P (c + i + 1)) :
    ∀ op ∈ rippleAddOps (List.range N) a b d c len, opAllWires P op := by
  intro op hop
  simp only [rippleAddOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2.2.1⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).2.1, (h i hi).2.2.1⟩)
  · exact Or.inr (Or.inr ⟨rfl, (h i hi).1, (h i hi).2.1, (h i hi).2.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨rfl, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).2.2.2.1, (h i hi).2.2.1⟩)

lemma testBit_two_pow_add (u L i : ℕ) (hi : i < L) :
    (2 ^ L + u).testBit i = u.testBit i := by
  have h1 : ((2 ^ L + u) % 2 ^ L).testBit i = (decide (i < L) && (2 ^ L + u).testBit i) :=
    Nat.testBit_mod_two_pow (2 ^ L + u) L i
  have h2 : (u % 2 ^ L).testBit i = (decide (i < L) && u.testBit i) :=
    Nat.testBit_mod_two_pow u L i
  rw [Nat.add_mod_left] at h1
  rw [h1, decide_eq_true hi, Bool.true_and] at h2
  exact h2

lemma testBit_two_pow_sub_one_sub (L y i : ℕ) (hy : y < 2 ^ L) (hi : i < L) :
    (2 ^ L - 1 - y).testBit i = !y.testBit i := by
  induction L generalizing y i with
  | zero => omega
  | succ L ih =>
    have hy_div : y / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hy; omega)
    have hsub_eq : 2 ^ (L + 1) - 1 - y = 2 * (2 ^ L - 1 - y / 2) + (1 - y % 2) := by
      have hpow1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [Nat.pow_succ']
      omega
    rw [hsub_eq]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
      · simp [hy0]
      · simp [hy1]
    | succ i =>
      have hi' : i < L := Nat.lt_of_succ_lt_succ hi
      have hdiv_sub : (2 * (2 ^ L - 1 - y / 2) + (1 - y % 2)) / 2 = 2 ^ L - 1 - y / 2 := by
        rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
        · simp [hy0]; omega
        · simp [hy1]
      rw [Nat.testBit_succ, hdiv_sub, Nat.testBit_succ]
      exact ih (y / 2) i hy_div hi'

def modReduceComp (fuel : List ℕ) (sOff scr K L : ℕ) : List Op :=
  initConstOps fuel scr K L ++ rippleAddOps fuel sOff scr (scr + L) (scr + 2 * L) L

def modReduceCopy (fuel : List ℕ) (xDst sOff scr L : ℕ) : List Op :=
  ctrlCopyOps fuel (scr + 3 * L) (scr + L) xDst L ++
  ctrlCopyInvOps fuel (scr + 3 * L) sOff xDst L

def modReduceOps (fuel : List ℕ) (xDst sOff scr K L : ℕ) : List Op :=
  modReduceComp fuel sOff scr K L ++
  modReduceCopy fuel xDst sOff scr L ++
  (modReduceComp fuel sOff scr K L).reverse

lemma modReduceComp_valid {W N sOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W) (hdisj : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff) :
    ∀ op ∈ modReduceComp (List.range N) sOff scr K L, ValidOp W op := by
  intro op hop
  rw [modReduceComp, List.mem_append] at hop
  rcases hop with h1 | h2
  · exact initConstOps_valid hN (by omega) op h1
  · exact rippleAddOps_valid hN hs (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2

lemma modReduceOps_valid {W N xDst sOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (hx : xDst + L ≤ W) (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W)
    (hxs : xDst + L ≤ sOff ∨ sOff + L ≤ xDst)
    (hxscr : xDst + L ≤ scr ∨ scr + 3 * L + 1 ≤ xDst)
    (hsscr : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff) :
    ∀ op ∈ modReduceOps (List.range N) xDst sOff scr K L, ValidOp W op := by
  intro op hop
  simp only [modReduceOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modReduceComp_valid hN hL hs hscr hsscr op h1
  · rw [modReduceCopy, List.mem_append] at h2
    rcases h2 with h2a | h2b
    · exact ctrlCopyOps_valid hN (by omega) (by omega) hx (by omega) (by omega) (by omega) op h2a
    · exact ctrlCopyInvOps_valid hN (by omega) hs hx (by omega) (by omega) hxs.symm op h2b
  · exact modReduceComp_valid hN hL hs hscr hsscr op h3

lemma modReduceOps_eval {W N xDst sOff scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (_hx : xDst + L ≤ W) (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W)
    (hxs : xDst + L ≤ sOff ∨ sOff + L ≤ xDst)
    (hxscr : xDst + L ≤ scr ∨ scr + 3 * L + 1 ≤ xDst)
    (hsscr : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (v : ℕ) (hv : v < 2 * M)
    (s : ℕ → Bool)
    (hs_val : ∀ i < L, s (sOff + i) = v.testBit i)
    (hscr_zero : ∀ j < 3 * L + 1, s (scr + j) = false) :
    (∀ k, ¬ (xDst ≤ k ∧ k < xDst + L) →
      evalOps (modReduceOps (List.range N) xDst sOff scr K L) s k = s k) ∧
    (∀ k, xDst ≤ k ∧ k < xDst + L →
      evalOps (modReduceOps (List.range N) xDst sOff scr K L) s k =
        xor (s k) ((v % M).testBit (k - xDst))) := by
  let outP := fun k => xDst ≤ k ∧ k < xDst + L
  have hcompV : ∀ op ∈ modReduceComp (List.range N) sOff scr K L, ValidOp W op :=
    modReduceComp_valid hN hL hs hscr hsscr
  have hcompW : ∀ op ∈ modReduceComp (List.range N) sOff scr K L,
      opAllWires (fun k => ¬ outP k) op := by
    intro op hop
    rw [modReduceComp, List.mem_append] at hop
    rcases hop with h1 | h2
    · exact initConstOps_wires hN (fun i hi => by dsimp [outP]; omega) op h1
    · exact rippleAddOps_wires hN (fun i hi => by
        dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) op h2
  set s1 := evalOps (initConstOps (List.range N) scr K L) s
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + L then xor (s k) (K.testBit (k - scr)) else s k :=
    initConstOps_eval hN s
  have hs1_sOff : ∀ i < L, s1 (sOff + i) = v.testBit i := by
    intro i hi; rw [hs1, if_neg (by omega)]; exact hs_val i hi
  have hs1_K : ∀ i < L, s1 (scr + i) = K.testBit i := by
    intro i hi
    rw [hs1, if_pos (by omega), hscr_zero i (by omega), show scr + i - scr = i by omega, Bool.false_xor]
  have hs1_diff : ∀ i < L, s1 (scr + L + i) = false := by
    intro i hi; rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (L + i) (by omega)
  have hs1_c : s1 (scr + 2 * L) = false ∧ ∀ i < L, s1 (scr + 2 * L + i + 1) = false := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hs1, if_neg (by omega)]; exact hscr_zero (2 * L) (by omega)
    · rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + i + 1) (by omega)
  set s2 := evalOps (modReduceComp (List.range N) sOff scr K L) s
  have hs2_eq : s2 = evalOps (rippleAddOps (List.range N) sOff scr (scr + L) (scr + 2 * L) L) s1 :=
    evalOps_append _ _ s
  have hs2_eval : ∀ k, s2 k =
      if scr + L ≤ k ∧ k < scr + L + L then (v + K + (false : Bool).toNat).testBit (k - (scr + L))
      else if scr + 2 * L + 1 ≤ k ∧ k < scr + 2 * L + L + 1 then
        decide (2 ^ (k - (scr + 2 * L)) ≤ v % 2 ^ (k - (scr + 2 * L)) + K % 2 ^ (k - (scr + 2 * L)) + (false : Bool).toNat)
      else s1 k := by
    rw [hs2_eq]
    exact rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      v K false s1 hs1_sOff hs1_K hs1_diff hs1_c
  have hcopy_eval : ∀ k, evalOps (modReduceCopy (List.range N) xDst sOff scr L) s2 k =
      if xDst ≤ k ∧ k < xDst + L then xor (s k) ((v % M).testBit (k - xDst)) else s2 k := by
    intro k
    rw [modReduceCopy, evalOps_append]
    set s3 := evalOps (ctrlCopyOps (List.range N) (scr + 3 * L) (scr + L) xDst L) s2
    have hs3 : ∀ j, s3 j =
        if xDst ≤ j ∧ j < xDst + L then xor (s2 j) (s2 (scr + 3 * L) && s2 (scr + L + (j - xDst))) else s2 j :=
      ctrlCopyOps_eval hN (by omega) (by omega) (by omega) s2
    have hs4 : evalOps (ctrlCopyInvOps (List.range N) (scr + 3 * L) sOff xDst L) s3 k =
        if xDst ≤ k ∧ k < xDst + L then xor (s3 k) (!(s3 (scr + 3 * L)) && s3 (sOff + (k - xDst))) else s3 k :=
      ctrlCopyInvOps_eval hN (by omega) (by omega) hxs.symm s3 k
    rw [hs4]
    by_cases hk : xDst ≤ k ∧ k < xDst + L
    · simp only [hk]
      have hs2_k : s2 k = s k := by rw [hs2_eval, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      have hs3_k : s3 k = xor (s k) (s2 (scr + 3 * L) && s2 (scr + L + (k - xDst))) := by
        rw [hs3, if_pos hk, hs2_k]
      have hs3_ctrl : s3 (scr + 3 * L) = s2 (scr + 3 * L) := by
        rw [hs3, if_neg (by omega)]
      have hs3_sOff : s3 (sOff + (k - xDst)) = v.testBit (k - xDst) := by
        rw [hs3, if_neg (by omega), hs2_eval, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
        exact hs_val (k - xDst) (by omega)
      have hv_bnd : v < 2 ^ L := by omega
      have hK_bnd : K < 2 ^ L := by rw [hK]; omega
      have hctrl_val : s2 (scr + 3 * L) = decide (M ≤ v) := by
        rw [hs2_eval, if_neg (by omega), if_pos (by omega)]
        rw [show scr + 3 * L - (scr + 2 * L) = L by omega]
        rw [Nat.mod_eq_of_lt hv_bnd, Nat.mod_eq_of_lt hK_bnd, Bool.toNat_false, Nat.add_zero]
        by_cases hmv : M ≤ v
        · rw [decide_eq_true (by omega), decide_eq_true hmv]
        · rw [decide_eq_false (by omega), decide_eq_false hmv]
      rw [hs3_k, hs3_ctrl, hs3_sOff, hctrl_val]
      by_cases hmv : M ≤ v
      · have hmod : v % M = v - M := Nat.mod_eq_sub_mod hmv |>.trans (Nat.mod_eq_of_lt (by omega))
        have hdiff_val : s2 (scr + L + (k - xDst)) = (v - M).testBit (k - xDst) := by
          rw [hs2_eval, if_pos (by omega)]
          have : scr + L + (k - xDst) - (scr + L) = k - xDst := by omega
          rw [this, Bool.toNat_false, Nat.add_zero, hK,
            show v + (2 ^ L - M) = 2 ^ L + (v - M) by omega]
          exact testBit_two_pow_add (v - M) L (k - xDst) (by omega)
        simp [hmv, hmod, hdiff_val]
      · have hmod : v % M = v := Nat.mod_eq_of_lt (by omega)
        simp [hmv, hmod]
    · simp only [hk, ↓reduceIte, hs3]
  have hcopy_out : ∀ k, ¬ outP k → evalOps (modReduceCopy (List.range N) xDst sOff scr L) s2 k = s2 k := by
    intro k hk; rw [hcopy_eval k, if_neg hk]
  have hb := evalOps_bennett_at outP (modReduceComp (List.range N) sOff scr K L)
    (modReduceCopy (List.range N) xDst sOff scr L) s hcompV hcompW hcopy_out
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modReduceOps]; exact hb.1 k hk
  · dsimp only [modReduceOps]; rw [hb.2 k hk, hcopy_eval k, if_pos hk]

def modAddOps (fuel : List ℕ) (aOff bOff dst scr K L : ℕ) : List Op :=
  let comp := rippleAddOps fuel aOff bOff scr (scr + L) L
  let copy := modReduceOps fuel dst scr (scr + 2 * L + 1) K L
  comp ++ copy ++ comp.reverse

lemma modAddOps_valid {W N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + L ≤ bOff ∨ bOff + L ≤ aOff)
    (_had : aOff + L ≤ dst ∨ dst + L ≤ aOff)
    (has : aOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff)
    (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff)
    (hbs : bOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 5 * L + 2 ≤ dst) :
    ∀ op ∈ modAddOps (List.range N) aOff bOff dst scr K L, ValidOp W op := by
  intro op hop
  simp only [modAddOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega)
      (by omega) (by omega) (by omega) op h1
  · exact modReduceOps_valid hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega)
      (by omega) (by omega) (by omega) op h3

lemma modAddOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + L ≤ bOff ∨ bOff + L ≤ aOff)
    (had : aOff + L ≤ dst ∨ dst + L ≤ aOff)
    (has : aOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff)
    (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff)
    (hbs : bOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 5 * L + 2 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool)
    (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i)
    (hscr_zero : ∀ j < 5 * L + 2, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) →
      evalOps (modAddOps (List.range N) aOff bOff dst scr K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L →
      evalOps (modAddOps (List.range N) aOff bOff dst scr K L) s k =
        xor (s k) (((x + y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  let comp := rippleAddOps (List.range N) aOff bOff scr (scr + L) L
  let copy := modReduceOps (List.range N) dst scr (scr + 2 * L + 1) K L
  have hcompV : ∀ op ∈ comp, ValidOp W op :=
    rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hcompW : ∀ op ∈ comp, opAllWires (fun k => ¬ outP k) op :=
    rippleAddOps_wires hN (fun i hi => by
      dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
  set s1 := evalOps comp s
  have hs1 : ∀ k, s1 k =
      if scr ≤ k ∧ k < scr + L then (x + y + (false : Bool).toNat).testBit (k - scr)
      else if scr + L + 1 ≤ k ∧ k < scr + L + L + 1 then
        decide (2 ^ (k - (scr + L)) ≤ x % 2 ^ (k - (scr + L)) + y % 2 ^ (k - (scr + L)) + (false : Bool).toNat)
      else s k :=
    rippleAddOps_eval hN hab (by omega) (by omega) (by omega) (by omega) (by omega)
      x y false s ha_val hb_val (fun i hi => hscr_zero i (by omega))
      ⟨hscr_zero L (by omega), fun i hi => by simpa [Nat.add_assoc] using hscr_zero (L + i + 1) (by omega)⟩
  have hs1_sum : ∀ i < L, s1 (scr + i) = (x + y).testBit i := by
    intro i hi; rw [hs1, if_pos (by omega), show scr + i - scr = i by omega, Bool.toNat_false, Nat.add_zero]
  have hs1_scr2 : ∀ j < 3 * L + 1, s1 (scr + 2 * L + 1 + j) = false := by
    intro j hj; rw [hs1, if_neg (by omega), if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + 1 + j) (by omega)
  have hred := modReduceOps_eval hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK (x + y) (by omega) s1 hs1_sum hs1_scr2
  have hcopy_out : ∀ k, ¬ outP k → evalOps copy s1 k = s1 k := hred.1
  have hb := evalOps_bennett_at outP comp copy s hcompV hcompW hcopy_out
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modAddOps]; exact hb.1 k hk
  · dsimp only [modAddOps]
    rw [hb.2 k hk, hred.2 k hk]
    have hs1_k : s1 k = s k := by rw [hs1, if_neg (by omega), if_neg (by omega)]
    rw [hs1_k]

def modSubComp (fuel : List ℕ) (aOff bOff scr M L : ℕ) : List Op :=
  initConstOps fuel scr M L ++
  rippleAddOps fuel scr aOff (scr + L) (scr + 2 * L) L ++
  cnotCopyOps fuel bOff (scr + 3 * L + 1) L ++
  flipRangeOps fuel (scr + 3 * L + 1) L ++
  [opX (scr + 5 * L + 1)] ++
  rippleAddOps fuel (scr + L) (scr + 3 * L + 1) (scr + 4 * L + 1) (scr + 5 * L + 1) L

def modSubOps (fuel : List ℕ) (aOff bOff dst scr M K L : ℕ) : List Op :=
  modSubComp fuel aOff bOff scr M L ++
  modReduceOps fuel dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L ++
  (modSubComp fuel aOff bOff scr M L).reverse

lemma modSubComp_valid {W N aOff bOff scr M L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hscr : scr + 6 * L + 2 ≤ W)
    (has : aOff + L ≤ scr ∨ scr + 6 * L + 2 ≤ aOff)
    (hbs : bOff + L ≤ scr ∨ scr + 6 * L + 2 ≤ bOff) :
    ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, ValidOp W op := by
  intro op hop
  simp only [modSubComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | rfl) | h6
  · exact initConstOps_valid hN (by omega) op h1
  · exact rippleAddOps_valid hN (by omega) ha (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact cnotCopyOps_valid hN hb (by omega) (by omega) op h3
  · exact flipRangeOps_valid hN (by omega) op h4
  · dsimp [opX]; exact Or.inl ⟨rfl, show scr + 5 * L + 1 < W by omega⟩
  · exact rippleAddOps_valid hN (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h6

lemma modSubOps_valid {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (has : aOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbs : bOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 9 * L + 3 ≤ dst) :
    ∀ op ∈ modSubOps (List.range N) aOff bOff dst scr M K L, ValidOp W op := by
  intro op hop
  simp only [modSubOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega) op h1
  · exact modReduceOps_valid hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega) op h3

lemma modSubOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (had : aOff + L ≤ dst ∨ dst + L ≤ aOff)
    (has : aOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff)
    (hbs : bOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 9 * L + 3 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool)
    (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i)
    (hscr_zero : ∀ j < 9 * L + 3, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) →
      evalOps (modSubOps (List.range N) aOff bOff dst scr M K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L →
      evalOps (modSubOps (List.range N) aOff bOff dst scr M K L) s k =
        xor (s k) (((M + x - y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  have hcompV : ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, ValidOp W op :=
    modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega)
  have hcompW : ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L,
      opAllWires (fun k => ¬ outP k) op := by
    intro op hop
    simp only [modSubComp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((((h1 | h2) | h3) | h4) | rfl) | h6
    · exact initConstOps_wires hN (fun i hi => by dsimp [outP]; omega) op h1
    · exact rippleAddOps_wires hN (fun i hi => by
        dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) op h2
    · exact cnotCopyOps_wires hN (fun i hi => by dsimp [outP]; exact ⟨by omega, by omega⟩) op h3
    · exact flipRangeOps_wires hN (fun i hi => by dsimp [outP]; omega) op h4
    · exact Or.inl ⟨rfl, by dsimp [outP]; omega⟩
    · exact rippleAddOps_wires hN (fun i hi => by
        dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) op h6
  set s1 := evalOps (initConstOps (List.range N) scr M L) s
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + L then xor (s k) (M.testBit (k - scr)) else s k :=
    initConstOps_eval hN s
  set s2 := evalOps (rippleAddOps (List.range N) scr aOff (scr + L) (scr + 2 * L) L) s1
  have hs2 : ∀ k, s2 k =
      if scr + L ≤ k ∧ k < scr + L + L then (M + x + (false : Bool).toNat).testBit (k - (scr + L))
      else if scr + 2 * L + 1 ≤ k ∧ k < scr + 2 * L + L + 1 then
        decide (2 ^ (k - (scr + 2 * L)) ≤ M % 2 ^ (k - (scr + 2 * L)) + x % 2 ^ (k - (scr + 2 * L)) + (false : Bool).toNat)
      else s1 k := by
    apply rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      M x false s1
    · intro i hi; rw [hs1, if_pos (by omega), hscr_zero i (by omega), show scr + i - scr = i by omega, Bool.false_xor]
    · intro i hi; rw [hs1, if_neg (by omega)]; exact ha_val i hi
    · intro i hi; rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (L + i) (by omega)
    · refine ⟨by rw [hs1, if_neg (by omega)]; exact hscr_zero (2 * L) (by omega),
        fun i hi => by rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + i + 1) (by omega)⟩
  set s3 := evalOps (cnotCopyOps (List.range N) bOff (scr + 3 * L + 1) L) s2
  have hs3 : ∀ k, s3 k =
      if scr + 3 * L + 1 ≤ k ∧ k < scr + 3 * L + 1 + L then xor (s2 k) (s2 (bOff + (k - (scr + 3 * L + 1))))
      else s2 k := cnotCopyOps_eval hN (by omega) s2
  set s4 := evalOps (flipRangeOps (List.range N) (scr + 3 * L + 1) L) s3
  have hs4 : ∀ k, s4 k = if scr + 3 * L + 1 ≤ k ∧ k < scr + 3 * L + 1 + L then !s3 k else s3 k :=
    flipRangeOps_eval hN s3
  set s5 := evalOp (opX (scr + 5 * L + 1)) s4
  have hs5 : ∀ k, s5 k = if k = scr + 5 * L + 1 then !s4 (scr + 5 * L + 1) else s4 k := by
    intro k; simp [s5, evalOp, Function.update_apply]
  have hs_comp_eq : evalOps (modSubComp (List.range N) aOff bOff scr M L) s =
      evalOps (rippleAddOps (List.range N) (scr + L) (scr + 3 * L + 1) (scr + 4 * L + 1) (scr + 5 * L + 1) L) s5 := by
    simp only [modSubComp, evalOps_append, evalOps_cons, evalOps_nil]; rfl
  set s6 := evalOps (modSubComp (List.range N) aOff bOff scr M L) s
  have hs5_unchanged : ∀ k, ¬ (scr ≤ k ∧ k < scr + 6 * L + 2) → s5 k = s k := by
    intro k hk
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2,
      if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
  have hs5_Mx : ∀ i < L, s5 (scr + L + i) = (M + x).testBit i := by
    intro i hi
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_pos (by omega)]
    rw [show scr + L + i - (scr + L) = i by omega, Bool.toNat_false, Nat.add_zero]
  have hs5_notY : ∀ i < L, s5 (scr + 3 * L + 1 + i) = (2 ^ L - 1 - y).testBit i := by
    intro i hi
    rw [hs5, if_neg (by omega), hs4, if_pos (by omega), hs3, if_pos (by omega)]
    have hs2_zero : s2 (scr + 3 * L + 1 + i) = false := by
      rw [hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      simpa [Nat.add_assoc] using hscr_zero (3 * L + 1 + i) (by omega)
    have hs2_b : s2 (bOff + (scr + 3 * L + 1 + i - (scr + 3 * L + 1))) = y.testBit i := by
      rw [show scr + 3 * L + 1 + i - (scr + 3 * L + 1) = i by omega, hs2,
        if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      exact hb_val i hi
    rw [hs2_zero, hs2_b, Bool.false_xor]
    exact (testBit_two_pow_sub_one_sub L y i (by omega) hi).symm
  have hs5_diff0 : ∀ i < L, s5 (scr + 4 * L + 1 + i) = false := by
    intro i hi
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2,
      if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
    simpa [Nat.add_assoc] using hscr_zero (4 * L + 1 + i) (by omega)
  have hs5_c0 : s5 (scr + 5 * L + 1) = true ∧ ∀ i < L, s5 (scr + 5 * L + 1 + i + 1) = false := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hs5, if_pos rfl, hs4, if_neg (by omega), hs3, if_neg (by omega), hs2,
        if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      rw [show scr + 5 * L + 1 = scr + (5 * L + 1) by omega, hscr_zero (5 * L + 1) (by omega)]
      rfl
    · rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2,
        if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      simpa [Nat.add_assoc] using hscr_zero (5 * L + 1 + i + 1) (by omega)
  have hs6_eval : ∀ k, s6 k =
      if scr + 4 * L + 1 ≤ k ∧ k < scr + 4 * L + 1 + L then
        (M + x + (2 ^ L - 1 - y) + (true : Bool).toNat).testBit (k - (scr + 4 * L + 1))
      else if scr + 5 * L + 2 ≤ k ∧ k < scr + 5 * L + 2 + L then
        decide (2 ^ (k - (scr + 5 * L + 1)) ≤ (M + x) % 2 ^ (k - (scr + 5 * L + 1)) +
          (2 ^ L - 1 - y) % 2 ^ (k - (scr + 5 * L + 1)) + (true : Bool).toNat)
      else s5 k := by
    intro k
    rw [hs_comp_eq]
    have hadd := rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (M + x) (2 ^ L - 1 - y) true s5 hs5_Mx hs5_notY hs5_diff0 hs5_c0 k
    simp only [Nat.add_assoc] at hadd ⊢
    rw [show (2 : ℕ) + L = 1 + (L + 1) by omega]
    exact hadd
  have hs6_diff : ∀ i < L, s6 (scr + 4 * L + 1 + i) = (M + x - y).testBit i := by
    intro i hi
    rw [hs6_eval, if_pos (by omega), show scr + 4 * L + 1 + i - (scr + 4 * L + 1) = i by omega]
    have heq : M + x + (2 ^ L - 1 - y) + (true : Bool).toNat = 2 ^ L + (M + x - y) := by
      simp only [Bool.toNat_true]; omega
    rw [heq]
    exact testBit_two_pow_add (M + x - y) L i hi
  have hs6_scr2 : ∀ j < 3 * L + 1, s6 (scr + 6 * L + 2 + j) = false := by
    intro j hj
    rw [hs6_eval, if_neg (by omega), if_neg (by omega)]
    rw [hs5_unchanged _ (by omega)]
    simpa [Nat.add_assoc] using hscr_zero (6 * L + 2 + j) (by omega)
  have hred := modReduceOps_eval hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK (M + x - y) (by omega) s6 hs6_diff hs6_scr2
  have hcopy_out : ∀ k, ¬ outP k → evalOps (modReduceOps (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L) s6 k = s6 k :=
    hred.1
  have hb_res := evalOps_bennett_at outP (modSubComp (List.range N) aOff bOff scr M L)
    (modReduceOps (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L) s hcompV hcompW hcopy_out
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modSubOps]; exact hb_res.1 k hk
  · dsimp only [modSubOps]
    rw [hb_res.2 k hk, hred.2 k hk]
    have hs6_k : s6 k = s k := by
      rw [hs6_eval, if_neg (by omega), if_neg (by omega)]
      exact hs5_unchanged k (by omega)
    rw [hs6_k]

/-! ### Section 3D: `postPerm` reversible `Op` circuit and bit-level verification -/

lemma ctrlCopyInvOps_wires {P : ℕ → Prop} {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ ctrlCopyInvOps (List.range N) ctrl src dst len, opAllWires P op := by
  intro op hop
  simp only [ctrlCopyInvOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with (rfl | h1) | rfl
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_wires hN hc h op h1
  · exact Or.inl ⟨rfl, hc⟩

lemma swapRangeOps_wires {P : ℕ → Prop} {N a b len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (a + i) ∧ P (b + i)) :
    ∀ op ∈ swapRangeOps (List.range N) a b len, opAllWires P op := by
  intro op hop
  simp only [swapRangeOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).2, (h i hi).1⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2⟩)

lemma modReduceComp_wires {P : ℕ → Prop} {N sOff scr K L : ℕ} (hN : L ≤ N)
    (hs : ∀ i < L, P (sOff + i)) (hscr : ∀ j < 3 * L + 1, P (scr + j)) :
    ∀ op ∈ modReduceComp (List.range N) sOff scr K L, opAllWires P op := by
  intro op hop
  simp only [modReduceComp, List.mem_append] at hop
  rcases hop with h1 | h2
  · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h1
  · exact rippleAddOps_wires hN (fun i hi => by
      refine ⟨hs i hi, hscr i (by omega), ?_, ?_, ?_⟩
      · rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega)
      · rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega)
      · rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)) op h2

lemma modReduceOps_wires {P : ℕ → Prop} {N xDst sOff scr K L : ℕ} (hN : L ≤ N)
    (hx : ∀ i < L, P (xDst + i)) (hs : ∀ i < L, P (sOff + i)) (hscr : ∀ j < 3 * L + 1, P (scr + j)) :
    ∀ op ∈ modReduceOps (List.range N) xDst sOff scr K L, opAllWires P op := by
  intro op hop
  simp only [modReduceOps, modReduceCopy, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | (h2a | h2b)) | h3
  · exact modReduceComp_wires hN hs hscr op h1
  · exact ctrlCopyOps_wires hN (hscr (3 * L) (by omega)) (fun i hi => by
      refine ⟨?_, hx i hi⟩
      rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega)) op h2a
  · exact ctrlCopyInvOps_wires hN (hscr (3 * L) (by omega)) (fun i hi => ⟨hs i hi, hx i hi⟩) op h2b
  · exact modReduceComp_wires hN hs hscr op h3

lemma modAddOps_wires {P : ℕ → Prop} {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hd : ∀ i < L, P (dst + i)) (hscr : ∀ j < 5 * L + 2, P (scr + j)) :
    ∀ op ∈ modAddOps (List.range N) aOff bOff dst scr K L, opAllWires P op := by
  intro op hop
  simp only [modAddOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact rippleAddOps_wires hN (fun i hi => by
      refine ⟨ha i hi, hb i hi, hscr i (by omega), ?_, ?_⟩
      · rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega)
      · rw [show scr + L + i + 1 = scr + (L + i + 1) by omega]; exact hscr (L + i + 1) (by omega)) op h1
  · exact modReduceOps_wires hN hd (fun i hi => hscr i (by omega)) (fun j hj => by
      rw [show scr + 2 * L + 1 + j = scr + (2 * L + 1 + j) by omega]; exact hscr (2 * L + 1 + j) (by omega)) op h2
  · exact rippleAddOps_wires hN (fun i hi => by
      refine ⟨ha i hi, hb i hi, hscr i (by omega), ?_, ?_⟩
      · rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega)
      · rw [show scr + L + i + 1 = scr + (L + i + 1) by omega]; exact hscr (L + i + 1) (by omega)) op h3

lemma modSubComp_wires {P : ℕ → Prop} {N aOff bOff scr M L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hscr : ∀ j < 6 * L + 2, P (scr + j)) :
    ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, opAllWires P op := by
  intro op hop
  simp only [modSubComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | rfl) | h6
  · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h1
  · exact rippleAddOps_wires hN (fun i hi => by
      refine ⟨hscr i (by omega), ha i hi, ?_, ?_, ?_⟩
      · rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega)
      · rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega)
      · rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)) op h2
  · exact cnotCopyOps_wires hN (fun i hi => by
      refine ⟨hb i hi, ?_⟩
      rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega)) op h3
  · exact flipRangeOps_wires hN (fun i hi => by
      rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega)) op h4
  · exact Or.inl ⟨rfl, hscr (5 * L + 1) (by omega)⟩
  · exact rippleAddOps_wires hN (fun i hi => by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega)
      · rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega)
      · rw [show scr + 4 * L + 1 + i = scr + (4 * L + 1 + i) by omega]; exact hscr (4 * L + 1 + i) (by omega)
      · rw [show scr + 5 * L + 1 + i = scr + (5 * L + 1 + i) by omega]; exact hscr (5 * L + 1 + i) (by omega)
      · rw [show scr + 5 * L + 1 + i + 1 = scr + (5 * L + 1 + i + 1) by omega]; exact hscr (5 * L + 1 + i + 1) (by omega)) op h6

lemma modSubOps_wires {P : ℕ → Prop} {N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hd : ∀ i < L, P (dst + i)) (hscr : ∀ j < 9 * L + 3, P (scr + j)) :
    ∀ op ∈ modSubOps (List.range N) aOff bOff dst scr M K L, opAllWires P op := by
  intro op hop
  simp only [modSubOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modSubComp_wires hN ha hb (fun j hj => hscr j (by omega)) op h1
  · exact modReduceOps_wires hN hd
      (fun i hi => by rw [show scr + 4 * L + 1 + i = scr + (4 * L + 1 + i) by omega]; exact hscr (4 * L + 1 + i) (by omega))
      (fun j hj => by rw [show scr + 6 * L + 2 + j = scr + (6 * L + 2 + j) by omega]; exact hscr (6 * L + 2 + j) (by omega)) op h2
  · exact modSubComp_wires hN ha hb (fun j hj => hscr j (by omega)) op h3

/-! ### Length bounds for `Op` macros -/

lemma cnotCopyOps_length {N src dst len : ℕ} (hN : len ≤ N) :
    (cnotCopyOps (List.range N) src dst len).length = len := by
  simp [cnotCopyOps, rangeFuel_eq_range hN]

lemma ctrlCopyOps_length {N ctrl src dst len : ℕ} (hN : len ≤ N) :
    (ctrlCopyOps (List.range N) ctrl src dst len).length = len := by
  simp [ctrlCopyOps, rangeFuel_eq_range hN]

lemma ctrlCopyInvOps_length {N ctrl src dst len : ℕ} (hN : len ≤ N) :
    (ctrlCopyInvOps (List.range N) ctrl src dst len).length = len + 2 := by
  simp [ctrlCopyInvOps, ctrlCopyOps_length hN]

lemma swapRangeOps_length {N a b len : ℕ} (hN : len ≤ N) :
    (swapRangeOps (List.range N) a b len).length = 3 * len := by
  simp [swapRangeOps, rangeFuel_eq_range hN, List.length_flatMap]; omega

lemma initConstOps_length_le {N dst val len : ℕ} (hN : len ≤ N) :
    (initConstOps (List.range N) dst val len).length ≤ len := by
  unfold initConstOps
  rw [rangeFuel_eq_range hN, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma flipRangeOps_length {N dst len : ℕ} (hN : len ≤ N) :
    (flipRangeOps (List.range N) dst len).length = len := by
  simp [flipRangeOps, rangeFuel_eq_range hN]

lemma rippleAddOps_length {N a b d c len : ℕ} (hN : len ≤ N) :
    (rippleAddOps (List.range N) a b d c len).length = 5 * len := by
  simp [rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]; omega

lemma modReduceOps_length_le {N xDst sOff scr K L : ℕ} (hN : L ≤ N) :
    (modReduceOps (List.range N) xDst sOff scr K L).length ≤ 14 * L + 2 := by
  have h1 := initConstOps_length_le (dst := scr) (val := K) hN
  have h2 := rippleAddOps_length (a := sOff) (b := scr) (d := scr + L) (c := scr + 2 * L) hN
  have h3 := ctrlCopyOps_length (ctrl := scr + 3 * L) (src := scr + L) (dst := xDst) hN
  have h4 := ctrlCopyInvOps_length (ctrl := scr + 3 * L) (src := sOff) (dst := xDst) hN
  simp only [modReduceOps, modReduceComp, modReduceCopy, List.length_append, List.length_reverse]
  omega

lemma modAddOps_length_le {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) :
    (modAddOps (List.range N) aOff bOff dst scr K L).length ≤ 24 * L + 2 := by
  have h1 := rippleAddOps_length (a := aOff) (b := bOff) (d := scr) (c := scr + L) hN
  have h2 := modReduceOps_length_le (xDst := dst) (sOff := scr) (scr := scr + 2 * L + 1) (K := K) hN
  simp only [modAddOps, List.length_append, List.length_reverse]
  omega

lemma modSubOps_length_le {N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) :
    (modSubOps (List.range N) aOff bOff dst scr M K L).length ≤ 40 * L + 4 := by
  have h1 := initConstOps_length_le (dst := scr) (val := M) hN
  have h2 := rippleAddOps_length (a := scr) (b := aOff) (d := scr + L) (c := scr + 2 * L) hN
  have h3 := cnotCopyOps_length (src := bOff) (dst := scr + 3 * L + 1) hN
  have h4 := flipRangeOps_length (dst := scr + 3 * L + 1) hN
  have h6 := rippleAddOps_length (a := scr + L) (b := scr + 3 * L + 1) (d := scr + 4 * L + 1)
    (c := scr + 5 * L + 1) hN
  have hr := modReduceOps_length_le (xDst := dst) (sOff := scr + 4 * L + 1) (scr := scr + 6 * L + 2)
    (K := K) hN
  simp only [modSubOps, modSubComp, List.length_append, List.length_reverse, List.length_singleton]
  omega

/-! ### `andFlagOps` and `andNotFlagOps` macros -/

def andFlagOps (fuel : List ℕ) (c1 c2 flag src dst len : ℕ) : List Op :=
  [opCcx c1 c2 flag] ++ ctrlCopyOps fuel flag src dst len ++ [opCcx c1 c2 flag]

def andNotFlagOps (fuel : List ℕ) (c1 c2 flag src dst len : ℕ) : List Op :=
  [opX c2, opCcx c1 c2 flag, opX c2] ++ ctrlCopyOps fuel flag src dst len ++
  [opX c2, opCcx c1 c2 flag, opX c2]

lemma andFlagOps_valid {W N c1 c2 flag src dst len : ℕ} (hN : len ≤ N)
    (hc1 : c1 < W) (hc2 : c2 < W) (hf : flag < W) (h1 : src + len ≤ W) (h2 : dst + len ≤ W)
    (h12 : c1 ≠ c2) (h1f : c1 ≠ flag) (h2f : c2 ≠ flag)
    (hfs : flag < src ∨ src + len ≤ flag) (hfd : flag < dst ∨ dst + len ≤ flag)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ andFlagOps (List.range N) c1 c2 flag src dst len, ValidOp W op := by
  intro op hop
  simp only [andFlagOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with (rfl | h) | rfl
  · exact Or.inr (Or.inr ⟨rfl, hc1, hc2, hf, h12, h1f, h2f⟩)
  · exact ctrlCopyOps_valid hN hf h1 h2 hfs hfd hdisj op h
  · exact Or.inr (Or.inr ⟨rfl, hc1, hc2, hf, h12, h1f, h2f⟩)

lemma andNotFlagOps_valid {W N c1 c2 flag src dst len : ℕ} (hN : len ≤ N)
    (hc1 : c1 < W) (hc2 : c2 < W) (hf : flag < W) (h1 : src + len ≤ W) (h2 : dst + len ≤ W)
    (h12 : c1 ≠ c2) (h1f : c1 ≠ flag) (h2f : c2 ≠ flag)
    (hfs : flag < src ∨ src + len ≤ flag) (hfd : flag < dst ∨ dst + len ≤ flag)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ andNotFlagOps (List.range N) c1 c2 flag src dst len, ValidOp W op := by
  intro op hop
  simp only [andNotFlagOps, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hop
  rcases hop with ((rfl | rfl | rfl) | h) | (rfl | rfl | rfl)
  · exact Or.inl ⟨rfl, hc2⟩
  · exact Or.inr (Or.inr ⟨rfl, hc1, hc2, hf, h12, h1f, h2f⟩)
  · exact Or.inl ⟨rfl, hc2⟩
  · exact ctrlCopyOps_valid hN hf h1 h2 hfs hfd hdisj op h
  · exact Or.inl ⟨rfl, hc2⟩
  · exact Or.inr (Or.inr ⟨rfl, hc1, hc2, hf, h12, h1f, h2f⟩)
  · exact Or.inl ⟨rfl, hc2⟩

lemma andFlagOps_length {N c1 c2 flag src dst len : ℕ} (hN : len ≤ N) :
    (andFlagOps (List.range N) c1 c2 flag src dst len).length = len + 2 := by
  simp [andFlagOps, ctrlCopyOps_length hN]

lemma andNotFlagOps_length {N c1 c2 flag src dst len : ℕ} (hN : len ≤ N) :
    (andNotFlagOps (List.range N) c1 c2 flag src dst len).length = len + 6 := by
  simp [andNotFlagOps, ctrlCopyOps_length hN]

lemma andFlagOps_eval {N c1 c2 flag src dst len : ℕ} (hN : len ≤ N)
    (_h12 : c1 ≠ c2) (h1f : c1 ≠ flag) (h2f : c2 ≠ flag)
    (hc1d : c1 < dst ∨ dst + len ≤ c1) (hc2d : c2 < dst ∨ dst + len ≤ c2)
    (hfs : flag < src ∨ src + len ≤ flag) (hfd : flag < dst ∨ dst + len ≤ flag)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (s : ℕ → Bool) (hf_zero : s flag = false) :
    ∀ k, evalOps (andFlagOps (List.range N) c1 c2 flag src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) ((s c1 && s c2) && s (src + (k - dst))) else s k := by
  intro k
  simp only [andFlagOps, evalOps_append, evalOps_cons, evalOps_nil]
  set s1 := evalOp (opCcx c1 c2 flag) s
  have hs1 : ∀ j, s1 j = if j = flag then (s c1 && s c2) else s j := by
    intro j
    simp only [s1, evalOp, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, Function.update_apply]
    split_ifs with hj
    · subst hj; rw [hf_zero, Bool.false_xor]
    · rfl
  set s2 := evalOps (ctrlCopyOps (List.range N) flag src dst len) s1
  have hs2 : ∀ j, s2 j =
      if dst ≤ j ∧ j < dst + len then xor (s1 j) (s1 flag && s1 (src + (j - dst))) else s1 j :=
    ctrlCopyOps_eval hN hfs hfd hdisj s1
  have hs2_c1 : s2 c1 = s c1 := by rw [hs2, if_neg (by omega), hs1, if_neg h1f]
  have hs2_c2 : s2 c2 = s c2 := by rw [hs2, if_neg (by omega), hs1, if_neg h2f]
  have hs2_f : s2 flag = (s c1 && s c2) := by rw [hs2, if_neg (by omega), hs1, if_pos rfl]
  simp only [evalOp, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, Function.update_apply]
  by_cases hkf : k = flag
  · have hnd : ¬ (dst ≤ flag ∧ flag < dst + len) := by omega
    rw [hkf, if_pos rfl, hs2_c1, hs2_c2, hs2_f, if_neg hnd, hf_zero]
    cases (s c1 && s c2) <;> rfl
  · rw [if_neg hkf, hs2]
    by_cases hkd : dst ≤ k ∧ k < dst + len
    · rw [if_pos hkd, if_pos hkd, hs1, if_neg hkf, hs1, if_pos rfl, hs1, if_neg (by omega)]
    · rw [if_neg hkd, if_neg hkd, hs1, if_neg hkf]

lemma andNotFlagOps_eval {N c1 c2 flag src dst len : ℕ} (hN : len ≤ N)
    (h12 : c1 ≠ c2) (h1f : c1 ≠ flag) (h2f : c2 ≠ flag)
    (hc1d : c1 < dst ∨ dst + len ≤ c1) (hc2d : c2 < dst ∨ dst + len ≤ c2)
    (hfs : flag < src ∨ src + len ≤ flag) (hfd : flag < dst ∨ dst + len ≤ flag)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (s : ℕ → Bool) (hf_zero : s flag = false) :
    ∀ k, evalOps (andNotFlagOps (List.range N) c1 c2 flag src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) ((s c1 && !(s c2)) && s (src + (k - dst))) else s k := by
  have hstep : ∀ (st : ℕ → Bool) (j : ℕ),
      evalOp (opX c2) (evalOp (opCcx c1 c2 flag) (evalOp (opX c2) st)) j =
        if j = flag then xor (st flag) (st c1 && !(st c2)) else st j := by
    intro st j
    simp only [evalOp, opX, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, Function.update_apply]
    by_cases hjc2 : j = c2
    · subst hjc2; simp [h2f]
    · by_cases hjf : j = flag
      · subst hjf; simp [h2f.symm, h12]
      · simp [hjc2, hjf]
  intro k
  simp only [andNotFlagOps, evalOps_append, evalOps_cons, evalOps_nil]
  set s1 := evalOp (opX c2) (evalOp (opCcx c1 c2 flag) (evalOp (opX c2) s))
  have hs1 : ∀ j, s1 j = if j = flag then (s c1 && !(s c2)) else s j := by
    intro j; rw [show s1 j = _ from hstep s j, hf_zero]
    split_ifs <;> simp
  set s2 := evalOps (ctrlCopyOps (List.range N) flag src dst len) s1
  have hs2 : ∀ j, s2 j =
      if dst ≤ j ∧ j < dst + len then xor (s1 j) (s1 flag && s1 (src + (j - dst))) else s1 j :=
    ctrlCopyOps_eval hN hfs hfd hdisj s1
  have hs2_c1 : s2 c1 = s c1 := by rw [hs2, if_neg (by omega), hs1, if_neg h1f]
  have hs2_c2 : s2 c2 = s c2 := by rw [hs2, if_neg (by omega), hs1, if_neg h2f]
  have hs2_f : s2 flag = (s c1 && !(s c2)) := by rw [hs2, if_neg (by omega), hs1, if_pos rfl]
  rw [hstep s2 k]
  by_cases hkf : k = flag
  · have hnd : ¬ (dst ≤ flag ∧ flag < dst + len) := by omega
    rw [hkf, if_pos rfl, hs2_c1, hs2_c2, hs2_f, if_neg hnd, hf_zero]
    cases (s c1 && !(s c2)) <;> rfl
  · rw [if_neg hkf, hs2]
    by_cases hkd : dst ≤ k ∧ k < dst + len
    · rw [if_pos hkd, if_pos hkd, hs1, if_neg hkf, hs1, if_pos rfl, hs1, if_neg (by omega)]
    · rw [if_neg hkd, if_neg hkd, hs1, if_neg hkf]

/-! ### `postPerm` circuit layout and `postOpsF` -/

abbrev postInW (T L : ℕ) : ℕ := 1 + T + 5 * L
abbrev postOutStart (T L : ℕ) : ℕ := max (1 + T + 5 * L) (12 * L)
abbrev postScrStart (T L : ℕ) : ℕ := postOutStart T L + 12 * L
abbrev postW (T L : ℕ) : ℕ := postScrStart T L + 14 * L + 4

lemma postOut_ge_inW (T L : ℕ) : 1 + T + 5 * L ≤ postOutStart T L := le_max_left _ _
lemma postOut_ge_12L (T L : ℕ) : 12 * L ≤ postOutStart T L := le_max_right _ _
lemma postScr_eq (T L : ℕ) : postScrStart T L = postOutStart T L + 12 * L := rfl
lemma postW_eq (T L : ℕ) : postW T L = postScrStart T L + 14 * L + 4 := rfl

def postAb0Ops (fuel : List ℕ) (T M K L : ℕ) : List Op :=
  let inB := 1 + T
  let scr := postScrStart T L
  modSubOps fuel (inB + L) (inB + 3 * L) (scr + 4 * L) (scr + 5 * L + 1) M K L ++
  ctrlCopyOps fuel inB (scr + 4 * L) scr L ++
  ctrlCopyInvOps fuel inB (inB + 2 * L) scr L ++
  (modSubOps fuel (inB + L) (inB + 3 * L) (scr + 4 * L) (scr + 5 * L + 1) M K L).reverse ++
  ctrlCopyOps fuel inB (inB + 3 * L) (scr + L) L ++
  ctrlCopyInvOps fuel inB (inB + L) (scr + L) L

def postScratchOps (fuel : List ℕ) (T M K L : ℕ) : List Op :=
  let scr := postScrStart T L
  postAb0Ops fuel T M K L ++
  modAddOps fuel scr (scr + L) (scr + 2 * L) (scr + 5 * L + 1) K L ++
  modAddOps fuel scr (1 + L) (scr + 3 * L) (scr + 5 * L + 1) K L

def postPopOps (fuel : List ℕ) (T L : ℕ) : List Op :=
  let inB := 1 + T
  let out := postOutStart T L
  let scr := postScrStart T L
  cnotCopyOps fuel (inB + 4 * L) (out + L) L ++
  cnotCopyOps fuel inB (out + 2 * L) (3 * L) ++
  [opCnot 0 (out + 8 * L)] ++
  ctrlCopyInvOps fuel 0 inB (out + 5 * L) (3 * L) ++
  ctrlCopyOps fuel 0 scr (out + 6 * L) L ++
  ctrlCopyOps fuel 0 (scr + L) (out + 7 * L) L ++
  ctrlCopyInvOps fuel 0 (inB + 3 * L) out L ++
  ctrlCopyInvOps fuel 0 inB (out + 9 * L) (3 * L) ++
  andNotFlagOps fuel 0 1 (scr + 5 * L) scr (out + 10 * L) L ++
  andNotFlagOps fuel 0 1 (scr + 5 * L) (scr + L) (out + 11 * L) L ++
  andFlagOps fuel 0 1 (scr + 5 * L) (scr + 3 * L) out L ++
  [opCcx 0 1 (out + 9 * L)] ++
  andFlagOps fuel 0 1 (scr + 5 * L) (scr + 2 * L) (out + 10 * L) L

def postPhaseAOps (fuel : List ℕ) (T M K L : ℕ) : List Op :=
  postScratchOps fuel T M K L ++ postPopOps fuel T L ++ (postScratchOps fuel T M K L).reverse

def postUncompOps (fuel : List ℕ) (T M K L : ℕ) : List Op :=
  let inB := 1 + T
  let out := postOutStart T L
  let scr := postScrStart T L
  modSubOps fuel out (out + 6 * L) (scr + 4 * L) (scr + 5 * L + 1) M K L ++
  ctrlCopyOps fuel 1 (scr + 4 * L) (1 + L) L ++
  (modSubOps fuel out (out + 6 * L) (scr + 4 * L) (scr + 5 * L + 1) M K L).reverse ++
  [opCcx (out + 8 * L) (out + 9 * L) 1] ++
  cnotCopyOps fuel (out + 2 * L) inB (3 * L) ++
  cnotCopyOps fuel (out + L) (inB + 4 * L) L ++
  andNotFlagOps fuel (out + 2 * L) (out + 8 * L) (scr + 5 * L) out (inB + 3 * L) L ++
  andFlagOps fuel (out + 2 * L) (out + 8 * L) (scr + 5 * L) (out + 7 * L) (inB + 3 * L) L ++
  [opCnot (out + 8 * L) 0]

def postOpsF (fuel : List ℕ) (T M K L : ℕ) : List Op :=
  postPhaseAOps fuel T M K L ++ postUncompOps fuel T M K L ++
  swapRangeOps fuel 0 (postOutStart T L) (12 * L)

lemma postAb0Ops_valid {N T M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (_hT : 2 * L ≤ T) :
    ∀ op ∈ postAb0Ops (List.range N) T M K L, ValidOp (postW T L) op := by
  have ho1 := postOut_ge_inW T L; have ho2 := postOut_ge_12L T L
  have hsc := postScr_eq T L; have hw := postW_eq T L
  intro op hop
  simp only [postAb0Ops, List.mem_append, List.mem_reverse] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact modSubOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) op h1
  · exact ctrlCopyOps_valid hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact ctrlCopyInvOps_valid hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h3
  · exact modSubOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) op h4
  · exact ctrlCopyOps_valid hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h5
  · exact ctrlCopyInvOps_valid hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h6

lemma postAb0Ops_wires {N T M K L : ℕ} (hN : L ≤ N) :
    ∀ op ∈ postAb0Ops (List.range N) T M K L,
      opAllWires (fun k => ¬ (postOutStart T L ≤ k ∧ k < postOutStart T L + 12 * L)) op := by
  have ho1 := postOut_ge_inW T L; have ho2 := postOut_ge_12L T L
  have hsc := postScr_eq T L
  intro op hop
  simp only [postAb0Ops, List.mem_append, List.mem_reverse] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact modSubOps_wires hN (fun i hi => by omega) (fun i hi => by omega)
      (fun i hi => by omega) (fun j hj => by omega) op h1
  · exact ctrlCopyOps_wires hN (by omega) (fun i hi => ⟨by omega, by omega⟩) op h2
  · exact ctrlCopyInvOps_wires hN (by omega) (fun i hi => ⟨by omega, by omega⟩) op h3
  · exact modSubOps_wires hN (fun i hi => by omega) (fun i hi => by omega)
      (fun i hi => by omega) (fun j hj => by omega) op h4
  · exact ctrlCopyOps_wires hN (by omega) (fun i hi => ⟨by omega, by omega⟩) op h5
  · exact ctrlCopyInvOps_wires hN (by omega) (fun i hi => ⟨by omega, by omega⟩) op h6

lemma postAb0Ops_length_le {N T M K L : ℕ} (hN : L ≤ N) :
    (postAb0Ops (List.range N) T M K L).length ≤ 84 * L + 12 := by
  have hm := modSubOps_length_le (aOff := 1 + T + L) (bOff := 1 + T + 3 * L)
    (dst := postScrStart T L + 4 * L) (scr := postScrStart T L + 5 * L + 1) (M := M) (K := K) hN
  have hc1 := ctrlCopyOps_length (ctrl := 1 + T) (src := postScrStart T L + 4 * L)
    (dst := postScrStart T L) hN
  have hc2 := ctrlCopyInvOps_length (ctrl := 1 + T) (src := 1 + T + 2 * L)
    (dst := postScrStart T L) hN
  have hc3 := ctrlCopyOps_length (ctrl := 1 + T) (src := 1 + T + 3 * L)
    (dst := postScrStart T L + L) hN
  have hc4 := ctrlCopyInvOps_length (ctrl := 1 + T) (src := 1 + T + L)
    (dst := postScrStart T L + L) hN
  simp only [postAb0Ops, List.length_append, List.length_reverse]
  omega

lemma postScratchOps_valid {N T M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (hT : 2 * L ≤ T) :
    ∀ op ∈ postScratchOps (List.range N) T M K L, ValidOp (postW T L) op := by
  have ho1 := postOut_ge_inW T L; have ho2 := postOut_ge_12L T L
  have hsc := postScr_eq T L; have hw := postW_eq T L
  intro op hop
  simp only [postScratchOps, List.mem_append] at hop
  rcases hop with (h1 | h2) | h3
  · exact postAb0Ops_valid hN hL hT op h1
  · exact modAddOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact modAddOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h3

lemma postScratchOps_wires {N T M K L : ℕ} (hN : L ≤ N) (_hT : 2 * L ≤ T) :
    ∀ op ∈ postScratchOps (List.range N) T M K L,
      opAllWires (fun k => ¬ (postOutStart T L ≤ k ∧ k < postOutStart T L + 12 * L)) op := by
  have ho1 := postOut_ge_inW T L; have ho2 := postOut_ge_12L T L
  have hsc := postScr_eq T L
  intro op hop
  simp only [postScratchOps, List.mem_append] at hop
  rcases hop with (h1 | h2) | h3
  · exact postAb0Ops_wires hN op h1
  · exact modAddOps_wires hN (fun i hi => by omega) (fun i hi => by omega)
      (fun i hi => by omega) (fun j hj => by omega) op h2
  · exact modAddOps_wires hN (fun i hi => by omega) (fun i hi => by omega)
      (fun i hi => by omega) (fun j hj => by omega) op h3

lemma postScratchOps_length_le {N T M K L : ℕ} (hN : L ≤ N) :
    (postScratchOps (List.range N) T M K L).length ≤ 132 * L + 16 := by
  have ha := postAb0Ops_length_le (T := T) (M := M) (K := K) hN
  have h1 := modAddOps_length_le (aOff := postScrStart T L) (bOff := postScrStart T L + L)
    (dst := postScrStart T L + 2 * L) (scr := postScrStart T L + 5 * L + 1) (K := K) hN
  have h2 := modAddOps_length_le (aOff := postScrStart T L) (bOff := 1 + L)
    (dst := postScrStart T L + 3 * L) (scr := postScrStart T L + 5 * L + 1) (K := K) hN
  simp only [postScratchOps, List.length_append]
  omega

lemma postPopOps_valid {N T L : ℕ} (hN : 3 * L ≤ N) (hL : 1 ≤ L) (hT : 2 * L ≤ T) :
    ∀ op ∈ postPopOps (List.range N) T L, ValidOp (postW T L) op := by
  have hN1 : L ≤ N := by omega
  have ho1 := postOut_ge_inW T L; have ho2 := postOut_ge_12L T L
  have hsc := postScr_eq T L; have hw := postW_eq T L
  intro op hop
  simp only [postPopOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((((((((((((h1 | h2) | rfl) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | rfl) | h13)
  · exact cnotCopyOps_valid hN1 (by omega) (by omega) (by omega) op h1
  · exact cnotCopyOps_valid hN (by omega) (by omega) (by omega) op h2
  · dsimp only [ValidOp, opCnot]; exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact ctrlCopyInvOps_valid hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h4
  · exact ctrlCopyOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h5
  · exact ctrlCopyOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h6
  · exact ctrlCopyInvOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h7
  · exact ctrlCopyInvOps_valid hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h8
  · exact andNotFlagOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h9
  · exact andNotFlagOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h10
  · exact andFlagOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h11
  · dsimp only [ValidOp, opCcx]; exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · exact andFlagOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h13

lemma postPopOps_length_le {N T L : ℕ} (hN : 3 * L ≤ N) :
    (postPopOps (List.range N) T L).length ≤ 18 * L + 24 := by
  have hN1 : L ≤ N := by omega
  have h1 := cnotCopyOps_length (src := 1 + T + 4 * L) (dst := postOutStart T L + L) hN1
  have h2 := cnotCopyOps_length (src := 1 + T) (dst := postOutStart T L + 2 * L) hN
  have h4 := ctrlCopyInvOps_length (ctrl := 0) (src := 1 + T) (dst := postOutStart T L + 5 * L) hN
  have h5 := ctrlCopyOps_length (ctrl := 0) (src := postScrStart T L) (dst := postOutStart T L + 6 * L) hN1
  have h6 := ctrlCopyOps_length (ctrl := 0) (src := postScrStart T L + L) (dst := postOutStart T L + 7 * L) hN1
  have h7 := ctrlCopyInvOps_length (ctrl := 0) (src := 1 + T + 3 * L) (dst := postOutStart T L) hN1
  have h8 := ctrlCopyInvOps_length (ctrl := 0) (src := 1 + T) (dst := postOutStart T L + 9 * L) hN
  have h9 := andNotFlagOps_length (c1 := 0) (c2 := 1) (flag := postScrStart T L + 5 * L)
    (src := postScrStart T L) (dst := postOutStart T L + 10 * L) hN1
  have h10 := andNotFlagOps_length (c1 := 0) (c2 := 1) (flag := postScrStart T L + 5 * L)
    (src := postScrStart T L + L) (dst := postOutStart T L + 11 * L) hN1
  have h11 := andFlagOps_length (c1 := 0) (c2 := 1) (flag := postScrStart T L + 5 * L)
    (src := postScrStart T L + 3 * L) (dst := postOutStart T L) hN1
  have h13 := andFlagOps_length (c1 := 0) (c2 := 1) (flag := postScrStart T L + 5 * L)
    (src := postScrStart T L + 2 * L) (dst := postOutStart T L + 10 * L) hN1
  simp only [postPopOps, List.length_append, List.length_singleton]
  omega

lemma postUncompOps_valid {N T M K L : ℕ} (hN : 3 * L ≤ N) (hL : 1 ≤ L) (hT : 2 * L ≤ T) :
    ∀ op ∈ postUncompOps (List.range N) T M K L, ValidOp (postW T L) op := by
  have hN1 : L ≤ N := by omega
  have ho1 := postOut_ge_inW T L; have ho2 := postOut_ge_12L T L
  have hsc := postScr_eq T L; have hw := postW_eq T L
  intro op hop
  simp only [postUncompOps, List.mem_append, List.mem_reverse, List.mem_singleton] at hop
  rcases hop with ((((((((h1 | h2) | h3) | rfl) | h5) | h6) | h7) | h8) | rfl)
  · exact modSubOps_valid hN1 hL (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) op h1
  · exact ctrlCopyOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact modSubOps_valid hN1 hL (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) op h3
  · dsimp only [ValidOp, opCcx]; exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · exact cnotCopyOps_valid hN (by omega) (by omega) (by omega) op h5
  · exact cnotCopyOps_valid hN1 (by omega) (by omega) (by omega) op h6
  · exact andNotFlagOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h7
  · exact andFlagOps_valid hN1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h8
  · dsimp only [ValidOp, opCnot]; exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma postUncompOps_length_le {N T M K L : ℕ} (hN : 3 * L ≤ N) :
    (postUncompOps (List.range N) T M K L).length ≤ 87 * L + 18 := by
  have hN1 : L ≤ N := by omega
  have hm := modSubOps_length_le (aOff := postOutStart T L) (bOff := postOutStart T L + 6 * L)
    (dst := postScrStart T L + 4 * L) (scr := postScrStart T L + 5 * L + 1) (M := M) (K := K) hN1
  have hc := ctrlCopyOps_length (ctrl := 1) (src := postScrStart T L + 4 * L) (dst := 1 + L) hN1
  have hb0 := cnotCopyOps_length (src := postOutStart T L + 2 * L) (dst := 1 + T) hN
  have hb4 := cnotCopyOps_length (src := postOutStart T L + L) (dst := 1 + T + 4 * L) hN1
  have ha1 := andNotFlagOps_length (c1 := postOutStart T L + 2 * L) (c2 := postOutStart T L + 8 * L)
    (flag := postScrStart T L + 5 * L) (src := postOutStart T L) (dst := 1 + T + 3 * L) hN1
  have ha2 := andFlagOps_length (c1 := postOutStart T L + 2 * L) (c2 := postOutStart T L + 8 * L)
    (flag := postScrStart T L + 5 * L) (src := postOutStart T L + 7 * L) (dst := 1 + T + 3 * L) hN1
  simp only [postUncompOps, List.length_append, List.length_reverse, List.length_singleton]
  omega

lemma postOpsF_valid {N T M K L : ℕ} (hN : 12 * L ≤ N) (hL : 1 ≤ L) (hT : 2 * L ≤ T) :
    ∀ op ∈ postOpsF (List.range N) T M K L, ValidOp (postW T L) op := by
  have hN1 : L ≤ N := by omega
  have hN3 : 3 * L ≤ N := by omega
  have ho1 := postOut_ge_inW T L; have ho2 := postOut_ge_12L T L
  have hsc := postScr_eq T L; have hw := postW_eq T L
  intro op hop
  simp only [postOpsF, postPhaseAOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (((h1a | h1b) | h1c) | h2) | h3
  · exact postScratchOps_valid hN1 hL hT op h1a
  · exact postPopOps_valid hN3 hL hT op h1b
  · exact postScratchOps_valid hN1 hL hT op h1c
  · exact postUncompOps_valid hN3 hL hT op h2
  · exact swapRangeOps_valid hN (by omega) (by omega) (by omega) op h3

lemma postOpsF_length_le {N T M K L : ℕ} (hN : 12 * L ≤ N) :
    (postOpsF (List.range N) T M K L).length ≤ 405 * L + 74 := by
  have hN1 : L ≤ N := by omega
  have hN3 : 3 * L ≤ N := by omega
  have hs := postScratchOps_length_le (T := T) (M := M) (K := K) hN1
  have hp := postPopOps_length_le (T := T) hN3
  have hu := postUncompOps_length_le (T := T) (M := M) (K := K) hN3
  have hsw := swapRangeOps_length (a := 0) (b := postOutStart T L) hN
  simp only [postOpsF, postPhaseAOps, List.length_append, List.length_reverse]
  omega

lemma postAb0Ops_eval {N T M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (_hT : 2 * L ≤ T)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (isInr : Bool) (v1 v2 v3 : ℕ) (hv1 : v1 < M) (_hv2 : v2 < M) (hv3 : v3 < M)
    (s : ℕ → Bool)
    (hb0 : s (1 + T) = isInr)
    (hb1 : ∀ i < L, s (1 + T + L + i) = v1.testBit i)
    (hb2 : ∀ i < L, s (1 + T + 2 * L + i) = v2.testBit i)
    (hb3 : ∀ i < L, s (1 + T + 3 * L + i) = v3.testBit i)
    (hscr_zero : ∀ j < 14 * L + 4, s (postScrStart T L + j) = false) :
    ∀ k, evalOps (postAb0Ops (List.range N) T M K L) s k =
      if postScrStart T L ≤ k ∧ k < postScrStart T L + L then
        (if isInr then (M + v1 - v3) % M else v2).testBit (k - postScrStart T L)
      else if postScrStart T L + L ≤ k ∧ k < postScrStart T L + 2 * L then
        (if isInr then v3 else v1).testBit (k - (postScrStart T L + L))
      else s k := by
  let inB := 1 + T
  let scr := postScrStart T L
  have ho1 := postOut_ge_inW T L; have ho2 := postOut_ge_12L T L
  have hsc : scr = postOutStart T L + 12 * L := rfl
  have hw := postW_eq T L
  let comp := modSubOps (List.range N) (inB + L) (inB + 3 * L) (scr + 4 * L) (scr + 5 * L + 1) M K L
  let copy := ctrlCopyOps (List.range N) inB (scr + 4 * L) scr L ++
    ctrlCopyInvOps (List.range N) inB (inB + 2 * L) scr L
  let outP := fun k => scr ≤ k ∧ k < scr + L
  have hcompV : ∀ op ∈ comp, ValidOp (postW T L) op :=
    modSubOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hcompW : ∀ op ∈ comp, opAllWires (fun k => ¬ outP k) op :=
    modSubOps_wires hN (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega)
      (fun i hi => by dsimp [outP]; omega) (fun j hj => by dsimp [outP]; omega)
  set s1 := evalOps comp s
  have hs1 : ∀ k, s1 k =
      if scr + 4 * L ≤ k ∧ k < scr + 4 * L + L then
        xor (s k) (((M + v1 - v3) % M).testBit (k - (scr + 4 * L)))
      else s k := by
    have hm := modSubOps_eval (W := postW T L) (aOff := inB + L) (bOff := inB + 3 * L)
      (dst := scr + 4 * L) (scr := scr + 5 * L + 1)
      hN hL (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hM1 hML hK v1 v3 hv1 hv3 s hb1 hb3
      (fun j hj => by
        have h0 := hscr_zero (5 * L + 1 + j) (by omega)
        rwa [show postScrStart T L + (5 * L + 1 + j) = scr + 5 * L + 1 + j by dsimp [scr]; omega] at h0)
    intro k
    by_cases hk : scr + 4 * L ≤ k ∧ k < scr + 4 * L + L
    · rw [if_pos hk]; exact hm.2 k hk
    · rw [if_neg hk]; exact hm.1 k hk
  have hcopy_eval : ∀ k, evalOps copy s1 k =
      if outP k then (if isInr then (M + v1 - v3) % M else v2).testBit (k - scr) else s1 k := by
    intro k
    dsimp [copy]
    rw [evalOps_append]
    set s1a := evalOps (ctrlCopyOps (List.range N) inB (scr + 4 * L) scr L) s1
    have hs1a : ∀ j, s1a j =
        if scr ≤ j ∧ j < scr + L then xor (s1 j) (s1 inB && s1 (scr + 4 * L + (j - scr))) else s1 j :=
      ctrlCopyOps_eval (ctrl := inB) (src := scr + 4 * L) (dst := scr) hN (by omega) (by omega) (by omega) s1
    have hs1b := ctrlCopyInvOps_eval (ctrl := inB) (src := inB + 2 * L) (dst := scr) hN
      (by omega) (by omega) (by omega) s1a k
    rw [hs1b]
    by_cases hk : outP k
    · dsimp [outP] at hk
      have hs1_k : s1 k = false := by
        rw [hs1, if_neg (by omega)]
        have h0 := hscr_zero (k - scr) (by omega)
        rwa [show postScrStart T L + (k - scr) = k by dsimp [scr]; omega] at h0
      have hs1_inB : s1 inB = isInr := by
        rw [hs1, if_neg (by omega)]; exact hb0
      have hs1_aux : s1 (scr + 4 * L + (k - scr)) = ((M + v1 - v3) % M).testBit (k - scr) := by
        rw [hs1, if_pos (by omega)]
        have hzero : s (scr + 4 * L + (k - scr)) = false := by
          have h0 := hscr_zero (4 * L + (k - scr)) (by omega)
          rwa [show postScrStart T L + (4 * L + (k - scr)) = scr + 4 * L + (k - scr) by dsimp [scr]; omega] at h0
        rw [hzero, Bool.false_xor, show scr + 4 * L + (k - scr) - (scr + 4 * L) = k - scr by omega]
      have hs1a_k : s1a k = (isInr && ((M + v1 - v3) % M).testBit (k - scr)) := by
        rw [hs1a, if_pos hk, hs1_k, hs1_inB, hs1_aux, Bool.false_xor]
      have hs1a_inB : s1a inB = isInr := by
        rw [hs1a, if_neg (by omega), hs1_inB]
      have hs1a_b2 : s1a (inB + 2 * L + (k - scr)) = v2.testBit (k - scr) := by
        rw [hs1a, if_neg (by omega), hs1, if_neg (by omega)]
        exact hb2 (k - scr) (by omega)
      rw [if_pos hk, if_pos hk, hs1a_k, hs1a_inB, hs1a_b2]
      cases isInr <;> simp
    · dsimp [outP] at hk
      rw [if_neg hk, if_neg hk, hs1a, if_neg hk]
  have hcopy_out : ∀ k, ¬ outP k → evalOps copy s1 k = s1 k := fun k hk => by
    rw [hcopy_eval, if_neg hk]
  have hb := evalOps_bennett_at outP comp copy s hcompV hcompW hcopy_out
  obtain ⟨s4, hs4_def⟩ : ∃ st, evalOps (comp ++ copy ++ comp.reverse) s = st := ⟨_, rfl⟩
  have hs4 : ∀ k, s4 k =
      if scr ≤ k ∧ k < scr + L then (if isInr then (M + v1 - v3) % M else v2).testBit (k - scr)
      else s k := by
    intro k
    rw [← hs4_def]
    by_cases hk : outP k
    · dsimp [outP] at hk
      rw [if_pos hk]
      have h1 := hb.2 k hk
      rw [hcopy_eval, if_pos hk] at h1
      exact h1
    · dsimp [outP] at hk
      rw [if_neg hk]
      exact hb.1 k hk
  intro k
  have happ : evalOps (postAb0Ops (List.range N) T M K L) s k =
      evalOps (ctrlCopyInvOps (List.range N) inB (inB + L) (scr + L) L)
        (evalOps (ctrlCopyOps (List.range N) inB (inB + 3 * L) (scr + L) L) s4) k := by
    have hsplit : postAb0Ops (List.range N) T M K L =
        (comp ++ copy ++ comp.reverse) ++
          (ctrlCopyOps (List.range N) inB (inB + 3 * L) (scr + L) L ++
           ctrlCopyInvOps (List.range N) inB (inB + L) (scr + L) L) := by
      simp [postAb0Ops, comp, copy, List.append_assoc, inB, scr]
    rw [hsplit, evalOps_append, hs4_def, evalOps_append]
  rw [happ]
  obtain ⟨s5, hs5_def⟩ : ∃ st, evalOps (ctrlCopyOps (List.range N) inB (inB + 3 * L) (scr + L) L) s4 = st :=
    ⟨_, rfl⟩
  have hs5 : ∀ j, s5 j =
      if scr + L ≤ j ∧ j < scr + 2 * L then xor (s4 j) (s4 inB && s4 (inB + 3 * L + (j - (scr + L)))) else s4 j := by
    intro j
    rw [← hs5_def]
    have hc := ctrlCopyOps_eval (ctrl := inB) (src := inB + 3 * L) (dst := scr + L) hN
      (by omega) (by omega) (by omega) s4 j
    rwa [show scr + L + L = scr + 2 * L by omega] at hc
  rw [hs5_def, ctrlCopyInvOps_eval (ctrl := inB) (src := inB + L) (dst := scr + L) hN
    (by omega) (by omega) (by omega) s5 k]
  rw [show scr + L + L = scr + 2 * L by omega]
  by_cases hk1 : scr ≤ k ∧ k < scr + L
  · rw [if_pos hk1, if_neg (by omega), hs5, if_neg (by omega), hs4, if_pos hk1]
  · by_cases hk2 : scr + L ≤ k ∧ k < scr + 2 * L
    · rw [if_neg hk1, if_pos hk2, if_pos hk2]
      have hs4_k : s4 k = false := by
        rw [hs4, if_neg (by omega)]
        have h0 := hscr_zero (k - scr) (by omega)
        rwa [show postScrStart T L + (k - scr) = k by dsimp [scr]; omega] at h0
      have hs4_inB : s4 inB = isInr := by rw [hs4, if_neg (by omega)]; exact hb0
      have hs4_b3 : s4 (inB + 3 * L + (k - (scr + L))) = v3.testBit (k - (scr + L)) := by
        rw [hs4, if_neg (by omega)]; exact hb3 (k - (scr + L)) (by omega)
      have hs5_k : s5 k = (isInr && v3.testBit (k - (scr + L))) := by
        rw [hs5, if_pos hk2, hs4_k, hs4_inB, hs4_b3, Bool.false_xor]
      have hs5_inB : s5 inB = isInr := by rw [hs5, if_neg (by omega), hs4_inB]
      have hs5_b1 : s5 (inB + L + (k - (scr + L))) = v1.testBit (k - (scr + L)) := by
        rw [hs5, if_neg (by omega), hs4, if_neg (by omega)]; exact hb1 (k - (scr + L)) (by omega)
      rw [hs5_k, hs5_inB, hs5_b1]
      cases isInr <;> simp [scr]
    · rw [if_neg hk1, if_neg hk2, if_neg (by omega), hs5, if_neg (by omega), hs4, if_neg hk1]

lemma postScratchOps_eval {N T M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (hT : 2 * L ≤ T)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (isInr : Bool) (v1 v2 v3 vEta : ℕ) (hv1 : v1 < M) (hv2 : v2 < M) (hv3 : v3 < M) (hvEta : vEta < M)
    (s : ℕ → Bool)
    (hEta : ∀ i < L, s (1 + L + i) = vEta.testBit i)
    (hb0 : s (1 + T) = isInr)
    (hb1 : ∀ i < L, s (1 + T + L + i) = v1.testBit i)
    (hb2 : ∀ i < L, s (1 + T + 2 * L + i) = v2.testBit i)
    (hb3 : ∀ i < L, s (1 + T + 3 * L + i) = v3.testBit i)
    (hscr_zero : ∀ j < 14 * L + 4, s (postScrStart T L + j) = false) :
    let ab1 := if isInr then (M + v1 - v3) % M else v2
    let ab2 := if isInr then v3 else v1
    ∀ k, evalOps (postScratchOps (List.range N) T M K L) s k =
      if postScrStart T L ≤ k ∧ k < postScrStart T L + L then
        ab1.testBit (k - postScrStart T L)
      else if postScrStart T L + L ≤ k ∧ k < postScrStart T L + 2 * L then
        ab2.testBit (k - (postScrStart T L + L))
      else if postScrStart T L + 2 * L ≤ k ∧ k < postScrStart T L + 3 * L then
        ((ab1 + ab2) % M).testBit (k - (postScrStart T L + 2 * L))
      else if postScrStart T L + 3 * L ≤ k ∧ k < postScrStart T L + 4 * L then
        ((ab1 + vEta) % M).testBit (k - (postScrStart T L + 3 * L))
      else s k := by
  intro ab1 ab2
  let scr := postScrStart T L
  have ho1 := postOut_ge_inW T L; have ho2 := postOut_ge_12L T L
  have hsc : scr = postOutStart T L + 12 * L := rfl
  have hw := postW_eq T L
  have hab1_lt : ab1 < M := by
    dsimp [ab1]; cases isInr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact hv2
    · exact Nat.mod_lt _ (by omega)
  have hab2_lt : ab2 < M := by
    dsimp [ab2]; cases isInr <;> simp [hv1, hv3]
  set s1 := evalOps (postAb0Ops (List.range N) T M K L) s
  have hs1 : ∀ k, s1 k =
      if scr ≤ k ∧ k < scr + L then ab1.testBit (k - scr)
      else if scr + L ≤ k ∧ k < scr + 2 * L then ab2.testBit (k - (scr + L))
      else s k :=
    postAb0Ops_eval hN hL hT hM1 hML hK isInr v1 v2 v3 hv1 hv2 hv3 s hb0 hb1 hb2 hb3 hscr_zero
  have hs1_ab1 : ∀ i < L, s1 (scr + i) = ab1.testBit i := by
    intro i hi; rw [hs1, if_pos (by omega), show scr + i - scr = i by omega]
  have hs1_ab2 : ∀ i < L, s1 (scr + L + i) = ab2.testBit i := by
    intro i hi; rw [hs1, if_neg (by omega), if_pos (by omega), show scr + L + i - (scr + L) = i by omega]
  have hs1_eta : ∀ i < L, s1 (1 + L + i) = vEta.testBit i := by
    intro i hi; rw [hs1, if_neg (by omega), if_neg (by omega)]; exact hEta i hi
  have hs1_arith : ∀ j < 5 * L + 2, s1 (scr + 5 * L + 1 + j) = false := by
    intro j hj; rw [hs1, if_neg (by omega), if_neg (by omega)]
    have h0 := hscr_zero (5 * L + 1 + j) (by omega)
    rwa [show postScrStart T L + (5 * L + 1 + j) = scr + 5 * L + 1 + j by dsimp [scr]; omega] at h0
  obtain ⟨s2, hs2_def⟩ : ∃ st, evalOps (modAddOps (List.range N) scr (scr + L) (scr + 2 * L)
      (scr + 5 * L + 1) K L) s1 = st := ⟨_, rfl⟩
  have hs2 := modAddOps_eval (W := postW T L) (aOff := scr) (bOff := scr + L)
    (dst := scr + 2 * L) (scr := scr + 5 * L + 1)
    hN hL (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK ab1 ab2 hab1_lt hab2_lt s1 hs1_ab1 hs1_ab2 hs1_arith
  rw [hs2_def] at hs2
  have hs2_eval : ∀ k, s2 k =
      if scr + 2 * L ≤ k ∧ k < scr + 3 * L then
        ((ab1 + ab2) % M).testBit (k - (scr + 2 * L))
      else s1 k := by
    intro k
    by_cases hk : scr + 2 * L ≤ k ∧ k < scr + 3 * L
    · rw [if_pos hk]
      have h2 := hs2.2 k (by omega)
      have hs1_k : s1 k = false := by
        rw [hs1, if_neg (by omega), if_neg (by omega)]
        have h0 := hscr_zero (k - scr) (by omega)
        rwa [show postScrStart T L + (k - scr) = k by dsimp [scr]; omega] at h0
      rw [h2, hs1_k, Bool.false_xor]
    · rw [if_neg hk]; exact hs2.1 k (by omega)
  have hs2_ab1 : ∀ i < L, s2 (scr + i) = ab1.testBit i := by
    intro i hi; rw [hs2_eval, if_neg (by omega)]; exact hs1_ab1 i hi
  have hs2_eta : ∀ i < L, s2 (1 + L + i) = vEta.testBit i := by
    intro i hi; rw [hs2_eval, if_neg (by omega)]; exact hs1_eta i hi
  have hs2_arith : ∀ j < 5 * L + 2, s2 (scr + 5 * L + 1 + j) = false := by
    intro j hj; rw [hs2_eval, if_neg (by omega)]; exact hs1_arith j hj
  have hs3 := modAddOps_eval (W := postW T L) (aOff := scr) (bOff := 1 + L)
    (dst := scr + 3 * L) (scr := scr + 5 * L + 1)
    hN hL (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK ab1 vEta hab1_lt hvEta s2 hs2_ab1 hs2_eta hs2_arith
  intro k
  have happ : evalOps (postScratchOps (List.range N) T M K L) s k =
      evalOps (modAddOps (List.range N) scr (1 + L) (scr + 3 * L) (scr + 5 * L + 1) K L) s2 k := by
    rw [postScratchOps, evalOps_append, evalOps_append, hs2_def]
  rw [happ]
  by_cases hk0 : scr ≤ k ∧ k < scr + L
  · rw [hs3.1 k (by omega), hs2_eval, if_neg (by omega), hs1, if_pos hk0, if_pos hk0]
  · by_cases hk1 : scr + L ≤ k ∧ k < scr + 2 * L
    · rw [hs3.1 k (by omega), hs2_eval, if_neg (by omega), hs1, if_neg hk0, if_pos hk1,
        if_neg hk0, if_pos hk1]
    · by_cases hk2 : scr + 2 * L ≤ k ∧ k < scr + 3 * L
      · rw [hs3.1 k (by omega), hs2_eval, if_pos hk2, if_neg hk0, if_neg hk1, if_pos hk2]
      · by_cases hk3 : scr + 3 * L ≤ k ∧ k < scr + 4 * L
        · have hs2_k : s2 k = false := by
            rw [hs2_eval, if_neg hk2, hs1, if_neg hk0, if_neg hk1]
            have h0 := hscr_zero (k - scr) (by omega)
            rwa [show postScrStart T L + (k - scr) = k by dsimp [scr]; omega] at h0
          rw [hs3.2 k (by omega), hs2_k, Bool.false_xor, if_neg hk0, if_neg hk1, if_neg hk2, if_pos hk3]
        · rw [hs3.1 k (by omega), hs2_eval, if_neg hk2, hs1, if_neg hk0, if_neg hk1,
            if_neg hk0, if_neg hk1, if_neg hk2, if_neg hk3]

lemma postPopOps_eval {N T L : ℕ} (hN : 3 * L ≤ N) (hL : 1 ≤ L) (hT : 2 * L ≤ T)
    (s : ℕ → Bool)
    (hout_zero : ∀ j < 12 * L, s (postOutStart T L + j) = false)
    (hflag_zero : s (postScrStart T L + 5 * L) = false) :
    let inB := 1 + T
    let out := postOutStart T L
    let scr := postScrStart T L
    let ω := s 0
    let isSome := s 1
    (∀ k, k < out ∨ out + 12 * L ≤ k → evalOps (postPopOps (List.range N) T L) s k = s k) ∧
    (∀ i < L, evalOps (postPopOps (List.range N) T L) s (out + i) =
      if !ω then s (inB + 3 * L + i) else if isSome then s (scr + 3 * L + i) else false) ∧
    (∀ i < L, evalOps (postPopOps (List.range N) T L) s (out + L + i) = s (inB + 4 * L + i)) ∧
    (∀ j < 3 * L, evalOps (postPopOps (List.range N) T L) s (out + 2 * L + j) = s (inB + j)) ∧
    (∀ j < 3 * L, evalOps (postPopOps (List.range N) T L) s (out + 5 * L + j) =
      if !ω then s (inB + j)
      else if j < L then false
      else if j < 2 * L then s (scr + (j - L))
      else s (scr + L + (j - 2 * L))) ∧
    (∀ i < L, evalOps (postPopOps (List.range N) T L) s (out + 8 * L + i) = (decide (i = 0) && ω)) ∧
    (∀ i < L, evalOps (postPopOps (List.range N) T L) s (out + 9 * L + i) =
      if !ω then s (inB + i) else if isSome then decide (i = 0) else false) ∧
    (∀ i < L, evalOps (postPopOps (List.range N) T L) s (out + 10 * L + i) =
      if !ω then s (inB + L + i) else if isSome then s (scr + 2 * L + i) else s (scr + i)) ∧
    (∀ i < L, evalOps (postPopOps (List.range N) T L) s (out + 11 * L + i) =
      if !ω then s (inB + 2 * L + i) else if isSome then false else s (scr + L + i)) := by
  have hN1 : L ≤ N := by omega
  let inB := 1 + T
  let out := postOutStart T L
  let scr := postScrStart T L
  have ho1 : 1 + T + 5 * L ≤ out := le_max_left _ _
  have ho2 : 12 * L ≤ out := le_max_right _ _
  have hsc : scr = out + 12 * L := rfl
  have hw := postW_eq T L
  obtain ⟨st1, hst1_def⟩ : ∃ st, evalOps (cnotCopyOps (List.range N) (inB + 4 * L) (out + L) L) s = st := ⟨_, rfl⟩
  have hst1 : ∀ k, st1 k =
      if out + L ≤ k ∧ k < out + 2 * L then xor (s k) (s (inB + 4 * L + (k - (out + L)))) else s k := by
    intro k; rw [← hst1_def]
    have hc := cnotCopyOps_eval (src := inB + 4 * L) (dst := out + L) hN1 (by omega) s k
    rwa [show out + L + L = out + 2 * L by omega] at hc
  obtain ⟨st2, hst2_def⟩ : ∃ st, evalOps (cnotCopyOps (List.range N) inB (out + 2 * L) (3 * L)) st1 = st := ⟨_, rfl⟩
  have hst2 : ∀ k, st2 k =
      if out + 2 * L ≤ k ∧ k < out + 5 * L then xor (st1 k) (st1 (inB + (k - (out + 2 * L)))) else st1 k := by
    intro k; rw [← hst2_def]
    have hc := cnotCopyOps_eval (src := inB) (dst := out + 2 * L) hN (by omega) st1 k
    rwa [show out + 2 * L + 3 * L = out + 5 * L by omega] at hc
  obtain ⟨st3, hst3_def⟩ : ∃ st, evalOps [opCnot 0 (out + 8 * L)] st2 = st := ⟨_, rfl⟩
  have hst3 : ∀ k, st3 k =
      if k = out + 8 * L then xor (st2 k) (st2 0) else st2 k := by
    intro k; rw [← hst3_def]
    simp only [evalOps_cons, evalOps_nil, evalOp, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
    by_cases hk : k = out + 8 * L
    · subst hk; simp
    · simp [hk]
  obtain ⟨st4, hst4_def⟩ : ∃ st, evalOps (ctrlCopyInvOps (List.range N) 0 inB (out + 5 * L) (3 * L)) st3 = st := ⟨_, rfl⟩
  have hst4 : ∀ k, st4 k =
      if out + 5 * L ≤ k ∧ k < out + 8 * L then xor (st3 k) (!(st3 0) && st3 (inB + (k - (out + 5 * L)))) else st3 k := by
    intro k; rw [← hst4_def]
    have hc := ctrlCopyInvOps_eval (ctrl := 0) (src := inB) (dst := out + 5 * L) hN
      (by omega) (by omega) (by omega) st3 k
    rwa [show out + 5 * L + 3 * L = out + 8 * L by omega] at hc
  obtain ⟨st5, hst5_def⟩ : ∃ st, evalOps (ctrlCopyOps (List.range N) 0 scr (out + 6 * L) L) st4 = st := ⟨_, rfl⟩
  have hst5 : ∀ k, st5 k =
      if out + 6 * L ≤ k ∧ k < out + 7 * L then xor (st4 k) (st4 0 && st4 (scr + (k - (out + 6 * L)))) else st4 k := by
    intro k; rw [← hst5_def]
    have hc := ctrlCopyOps_eval (ctrl := 0) (src := scr) (dst := out + 6 * L) hN1
      (by omega) (by omega) (by omega) st4 k
    rwa [show out + 6 * L + L = out + 7 * L by omega] at hc
  obtain ⟨st6, hst6_def⟩ : ∃ st, evalOps (ctrlCopyOps (List.range N) 0 (scr + L) (out + 7 * L) L) st5 = st := ⟨_, rfl⟩
  have hst6 : ∀ k, st6 k =
      if out + 7 * L ≤ k ∧ k < out + 8 * L then xor (st5 k) (st5 0 && st5 (scr + L + (k - (out + 7 * L)))) else st5 k := by
    intro k; rw [← hst6_def]
    have hc := ctrlCopyOps_eval (ctrl := 0) (src := scr + L) (dst := out + 7 * L) hN1
      (by omega) (by omega) (by omega) st5 k
    rwa [show out + 7 * L + L = out + 8 * L by omega] at hc
  obtain ⟨st7, hst7_def⟩ : ∃ st, evalOps (ctrlCopyInvOps (List.range N) 0 (inB + 3 * L) out L) st6 = st := ⟨_, rfl⟩
  have hst7 : ∀ k, st7 k =
      if out ≤ k ∧ k < out + L then xor (st6 k) (!(st6 0) && st6 (inB + 3 * L + (k - out))) else st6 k := by
    intro k; rw [← hst7_def]
    exact ctrlCopyInvOps_eval (ctrl := 0) (src := inB + 3 * L) (dst := out) hN1 (by omega) (by omega) (by omega) st6 k
  obtain ⟨st8, hst8_def⟩ : ∃ st, evalOps (ctrlCopyInvOps (List.range N) 0 inB (out + 9 * L) (3 * L)) st7 = st := ⟨_, rfl⟩
  have hst8 : ∀ k, st8 k =
      if out + 9 * L ≤ k ∧ k < out + 12 * L then xor (st7 k) (!(st7 0) && st7 (inB + (k - (out + 9 * L)))) else st7 k := by
    intro k; rw [← hst8_def]
    have hc := ctrlCopyInvOps_eval (ctrl := 0) (src := inB) (dst := out + 9 * L) hN
      (by omega) (by omega) (by omega) st7 k
    rwa [show out + 9 * L + 3 * L = out + 12 * L by omega] at hc
  have hst8_flag : st8 (scr + 5 * L) = false := by
    rw [hst8, if_neg (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
      hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
      hst2, if_neg (by omega), hst1, if_neg (by omega)]
    exact hflag_zero
  obtain ⟨st9, hst9_def⟩ : ∃ st, evalOps (andNotFlagOps (List.range N) 0 1 (scr + 5 * L) scr (out + 10 * L) L) st8 = st := ⟨_, rfl⟩
  have hst9 : ∀ k, st9 k =
      if out + 10 * L ≤ k ∧ k < out + 11 * L then
        xor (st8 k) ((st8 0 && !(st8 1)) && st8 (scr + (k - (out + 10 * L))))
      else st8 k := by
    intro k; rw [← hst9_def]
    have ha := andNotFlagOps_eval (c1 := 0) (c2 := 1) (flag := scr + 5 * L) (src := scr) (dst := out + 10 * L)
      hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) st8 hst8_flag k
    rwa [show out + 10 * L + L = out + 11 * L by omega] at ha
  have hst9_flag : st9 (scr + 5 * L) = false := by
    rw [hst9, if_neg (by omega)]; exact hst8_flag
  obtain ⟨st10, hst10_def⟩ : ∃ st, evalOps (andNotFlagOps (List.range N) 0 1 (scr + 5 * L) (scr + L) (out + 11 * L) L) st9 = st := ⟨_, rfl⟩
  have hst10 : ∀ k, st10 k =
      if out + 11 * L ≤ k ∧ k < out + 12 * L then
        xor (st9 k) ((st9 0 && !(st9 1)) && st9 (scr + L + (k - (out + 11 * L))))
      else st9 k := by
    intro k; rw [← hst10_def]
    have ha := andNotFlagOps_eval (c1 := 0) (c2 := 1) (flag := scr + 5 * L) (src := scr + L) (dst := out + 11 * L)
      hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) st9 hst9_flag k
    rwa [show out + 11 * L + L = out + 12 * L by omega] at ha
  have hst10_flag : st10 (scr + 5 * L) = false := by
    rw [hst10, if_neg (by omega)]; exact hst9_flag
  obtain ⟨st11, hst11_def⟩ : ∃ st, evalOps (andFlagOps (List.range N) 0 1 (scr + 5 * L) (scr + 3 * L) out L) st10 = st := ⟨_, rfl⟩
  have hst11 : ∀ k, st11 k =
      if out ≤ k ∧ k < out + L then
        xor (st10 k) ((st10 0 && st10 1) && st10 (scr + 3 * L + (k - out)))
      else st10 k := by
    intro k; rw [← hst11_def]
    exact andFlagOps_eval (c1 := 0) (c2 := 1) (flag := scr + 5 * L) (src := scr + 3 * L) (dst := out)
      hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) st10 hst10_flag k
  obtain ⟨st12, hst12_def⟩ : ∃ st, evalOps [opCcx 0 1 (out + 9 * L)] st11 = st := ⟨_, rfl⟩
  have hst12 : ∀ k, st12 k =
      if k = out + 9 * L then xor (st11 k) (st11 0 && st11 1) else st11 k := by
    intro k; rw [← hst12_def]
    simp only [evalOps_cons, evalOps_nil, evalOp, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, Function.update_apply]
    by_cases hk : k = out + 9 * L
    · subst hk; simp
    · simp [hk]
  have hst12_flag : st12 (scr + 5 * L) = false := by
    rw [hst12, if_neg (by omega), hst11, if_neg (by omega)]; exact hst10_flag
  obtain ⟨st13, hst13_def⟩ : ∃ st, evalOps (andFlagOps (List.range N) 0 1 (scr + 5 * L) (scr + 2 * L) (out + 10 * L) L) st12 = st := ⟨_, rfl⟩
  have hst13 : ∀ k, st13 k =
      if out + 10 * L ≤ k ∧ k < out + 11 * L then
        xor (st12 k) ((st12 0 && st12 1) && st12 (scr + 2 * L + (k - (out + 10 * L))))
      else st12 k := by
    intro k; rw [← hst13_def]
    have ha := andFlagOps_eval (c1 := 0) (c2 := 1) (flag := scr + 5 * L) (src := scr + 2 * L) (dst := out + 10 * L)
      hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) st12 hst12_flag k
    rwa [show out + 10 * L + L = out + 11 * L by omega] at ha
  have h_fin : evalOps (postPopOps (List.range N) T L) s = st13 := by
    rw [← hst13_def, ← hst12_def, ← hst11_def, ← hst10_def, ← hst9_def, ← hst8_def,
      ← hst7_def, ← hst6_def, ← hst5_def, ← hst4_def, ← hst3_def, ← hst2_def, ← hst1_def]
    dsimp only [postPopOps, inB, out, scr]
    simp only [List.append_assoc, evalOps_append]
  clear hst1_def hst2_def hst3_def hst4_def hst5_def hst6_def hst7_def hst8_def
    hst9_def hst10_def hst11_def hst12_def hst13_def hst8_flag hst9_flag hst10_flag hst12_flag
  have hpres : ∀ k, k < out ∨ out + 12 * L ≤ k → st13 k = s k := by
    intro k hk
    rw [hst13, if_neg (by omega), hst12, if_neg (by omega), hst11, if_neg (by omega),
      hst10, if_neg (by omega), hst9, if_neg (by omega), hst8, if_neg (by omega),
      hst7, if_neg (by omega), hst6, if_neg (by omega), hst5, if_neg (by omega),
      hst4, if_neg (by omega), hst3, if_neg (by omega), hst2, if_neg (by omega),
      hst1, if_neg (by omega)]
  have hs11_01 : st11 0 = s 0 ∧ st11 1 = s 1 := by
    have h0 : st11 0 = s 0 := by
      rw [hst11, if_neg (by omega), hst10, if_neg (by omega), hst9, if_neg (by omega),
        hst8, if_neg (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
        hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
        hst2, if_neg (by omega), hst1, if_neg (by omega)]
    have h1 : st11 1 = s 1 := by
      rw [hst11, if_neg (by omega), hst10, if_neg (by omega), hst9, if_neg (by omega),
        hst8, if_neg (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
        hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
        hst2, if_neg (by omega), hst1, if_neg (by omega)]
    exact ⟨h0, h1⟩
  have h_all_pres : ∀ k, k < out ∨ out + 12 * L ≤ k → st12 k = s k ∧ st11 k = s k ∧ st10 k = s k ∧
      st9 k = s k ∧ st8 k = s k ∧ st7 k = s k ∧ st6 k = s k ∧ st5 k = s k ∧ st4 k = s k ∧
      st3 k = s k ∧ st2 k = s k ∧ st1 k = s k := by
    intro k hk
    have h1 : st1 k = s k := by rw [hst1, if_neg (by omega)]
    have h2 : st2 k = s k := by rw [hst2, if_neg (by omega), h1]
    have h3 : st3 k = s k := by rw [hst3, if_neg (by omega), h2]
    have h4 : st4 k = s k := by rw [hst4, if_neg (by omega), h3]
    have h5 : st5 k = s k := by rw [hst5, if_neg (by omega), h4]
    have h6 : st6 k = s k := by rw [hst6, if_neg (by omega), h5]
    have h7 : st7 k = s k := by rw [hst7, if_neg (by omega), h6]
    have h8 : st8 k = s k := by rw [hst8, if_neg (by omega), h7]
    have h9 : st9 k = s k := by rw [hst9, if_neg (by omega), h8]
    have h10 : st10 k = s k := by rw [hst10, if_neg (by omega), h9]
    have h11 : st11 k = s k := by rw [hst11, if_neg (by omega), h10]
    have h12 : st12 k = s k := by rw [hst12, if_neg (by omega), h11]
    exact ⟨h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1⟩
  have hp1 : ∀ k, k < out ∨ out + 12 * L ≤ k → st1 k = s k := fun k hk => (h_all_pres k hk).2.2.2.2.2.2.2.2.2.2.2
  have hp2 : ∀ k, k < out ∨ out + 12 * L ≤ k → st2 k = s k := fun k hk => (h_all_pres k hk).2.2.2.2.2.2.2.2.2.2.1
  have hp3 : ∀ k, k < out ∨ out + 12 * L ≤ k → st3 k = s k := fun k hk => (h_all_pres k hk).2.2.2.2.2.2.2.2.2.1
  have hp4 : ∀ k, k < out ∨ out + 12 * L ≤ k → st4 k = s k := fun k hk => (h_all_pres k hk).2.2.2.2.2.2.2.2.1
  have hp5 : ∀ k, k < out ∨ out + 12 * L ≤ k → st5 k = s k := fun k hk => (h_all_pres k hk).2.2.2.2.2.2.2.1
  have hp6 : ∀ k, k < out ∨ out + 12 * L ≤ k → st6 k = s k := fun k hk => (h_all_pres k hk).2.2.2.2.2.2.1
  have hp7 : ∀ k, k < out ∨ out + 12 * L ≤ k → st7 k = s k := fun k hk => (h_all_pres k hk).2.2.2.2.2.1
  have hp8 : ∀ k, k < out ∨ out + 12 * L ≤ k → st8 k = s k := fun k hk => (h_all_pres k hk).2.2.2.2.1
  have hp9 : ∀ k, k < out ∨ out + 12 * L ≤ k → st9 k = s k := fun k hk => (h_all_pres k hk).2.2.2.1
  have hp10 : ∀ k, k < out ∨ out + 12 * L ≤ k → st10 k = s k := fun k hk => (h_all_pres k hk).2.2.1
  have hp11 : ∀ k, k < out ∨ out + 12 * L ≤ k → st11 k = s k := fun k hk => (h_all_pres k hk).2.1
  have hp12 : ∀ k, k < out ∨ out + 12 * L ≤ k → st12 k = s k := fun k hk => (h_all_pres k hk).1
  rw [h_fin]
  have hc0 : ∀ i < L, st13 (out + i) =
      if !s 0 then s (inB + 3 * L + i) else if s 1 then s (scr + 3 * L + i) else false := by
    intro i hi
    have h10 : st10 (out + i) = (!(s 0) && s (inB + 3 * L + i)) := by
      rw [hst10, if_neg (by omega), hst9, if_neg (by omega), hst8, if_neg (by omega),
        hst7, if_pos (by omega), hst6, if_neg (by omega), hst5, if_neg (by omega),
        hst4, if_neg (by omega), hst3, if_neg (by omega), hst2, if_neg (by omega),
        hst1, if_neg (by omega), show out + i - out = i by omega, hout_zero i (by omega),
        hp6 0 (by omega), hp6 (inB + 3 * L + i) (by omega), Bool.false_xor]
    rw [hst13, if_neg (by omega), hst12, if_neg (by omega), hst11, if_pos (by omega),
      show out + i - out = i by omega, h10, hp10 0 (by omega), hp10 1 (by omega),
      hp10 (scr + 3 * L + i) (by omega)]
    dsimp only [inB, out, scr]
    cases s 0 <;> cases s 1 <;> simp
  have hc1 : ∀ i < L, st13 (out + L + i) = s (inB + 4 * L + i) := by
    intro i hi
    rw [hst13, if_neg (by omega), hst12, if_neg (by omega), hst11, if_neg (by omega),
      hst10, if_neg (by omega), hst9, if_neg (by omega), hst8, if_neg (by omega),
      hst7, if_neg (by omega), hst6, if_neg (by omega), hst5, if_neg (by omega),
      hst4, if_neg (by omega), hst3, if_neg (by omega), hst2, if_neg (by omega),
      hst1, if_pos (by omega), show out + L + i - (out + L) = i by omega]
    have h0 := hout_zero (L + i) (by omega)
    rw [show postOutStart T L + (L + i) = out + L + i by dsimp [out]; omega] at h0
    rw [h0, Bool.false_xor]
  have hc2 : ∀ j < 3 * L, st13 (out + 2 * L + j) = s (inB + j) := by
    intro j hj
    rw [hst13, if_neg (by omega), hst12, if_neg (by omega), hst11, if_neg (by omega),
      hst10, if_neg (by omega), hst9, if_neg (by omega), hst8, if_neg (by omega),
      hst7, if_neg (by omega), hst6, if_neg (by omega), hst5, if_neg (by omega),
      hst4, if_neg (by omega), hst3, if_neg (by omega), hst2, if_pos (by omega),
      hst1, if_neg (by omega), show out + 2 * L + j - (out + 2 * L) = j by omega,
      hp1 (inB + j) (by omega)]
    have h0 := hout_zero (2 * L + j) (by omega)
    rw [show postOutStart T L + (2 * L + j) = out + 2 * L + j by dsimp [out]; omega] at h0
    rw [h0, Bool.false_xor]
  have hc5 : ∀ j < 3 * L, st13 (out + 5 * L + j) =
      if !s 0 then s (inB + j)
      else if j < L then false
      else if j < 2 * L then s (scr + (j - L))
      else s (scr + L + (j - 2 * L)) := by
    intro j hj
    have h4 : st4 (out + 5 * L + j) = (!(s 0) && s (inB + j)) := by
      rw [hst4, if_pos (by omega), hst3, if_neg (by omega), hst2, if_neg (by omega),
        hst1, if_neg (by omega), show out + 5 * L + j - (out + 5 * L) = j by omega,
        hp3 0 (by omega), hp3 (inB + j) (by omega)]
      have h0 := hout_zero (5 * L + j) (by omega)
      rw [show postOutStart T L + (5 * L + j) = out + 5 * L + j by dsimp [out]; omega] at h0
      rw [h0, Bool.false_xor]
    rw [hst13, if_neg (by omega), hst12, if_neg (by omega), hst11, if_neg (by omega),
      hst10, if_neg (by omega), hst9, if_neg (by omega), hst8, if_neg (by omega),
      hst7, if_neg (by omega)]
    by_cases hj1 : j < L
    · rw [hst6, if_neg (by omega), hst5, if_neg (by omega), h4, if_pos hj1]
      dsimp only [inB, out, scr]
      cases s 0 <;> simp
    · by_cases hj2 : j < 2 * L
      · rw [hst6, if_neg (by omega), hst5, if_pos (by omega), h4,
          show out + 5 * L + j - (out + 6 * L) = j - L by omega,
          hp4 0 (by omega), hp4 (scr + (j - L)) (by omega), if_neg hj1, if_pos hj2]
        dsimp only [inB, out, scr]
        cases s 0 <;> simp
      · rw [hst6, if_pos (by omega), hst5, if_neg (by omega), h4,
          show out + 5 * L + j - (out + 7 * L) = j - 2 * L by omega,
          hp5 0 (by omega), hp5 (scr + L + (j - 2 * L)) (by omega), if_neg hj1, if_neg hj2]
        dsimp only [inB, out, scr]
        cases s 0 <;> simp
  have hc8 : ∀ i < L, st13 (out + 8 * L + i) = (decide (i = 0) && s 0) := by
    intro i hi
    rw [hst13, if_neg (by omega), hst12, if_neg (by omega), hst11, if_neg (by omega),
      hst10, if_neg (by omega), hst9, if_neg (by omega), hst8, if_neg (by omega),
      hst7, if_neg (by omega), hst6, if_neg (by omega), hst5, if_neg (by omega),
      hst4, if_neg (by omega), hst3]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos (by omega), hst2, if_neg (by omega), hst1, if_neg (by omega),
        hp2 0 (by omega)]
      have h0 := hout_zero (8 * L) (by omega)
      rw [show postOutStart T L + 8 * L = out + 8 * L + 0 by rfl] at h0
      rw [h0, Bool.false_xor]; simp
    · rw [if_neg (by omega), hst2, if_neg (by omega), hst1, if_neg (by omega)]
      have h0 := hout_zero (8 * L + i) (by omega)
      rw [show postOutStart T L + (8 * L + i) = out + 8 * L + i by dsimp [out]; omega] at h0
      rw [h0]; simp [hi0]
  have hc9 : ∀ i < L, st13 (out + 9 * L + i) =
      if !s 0 then s (inB + i) else if s 1 then decide (i = 0) else false := by
    intro i hi
    have h11 : st11 (out + 9 * L + i) = (!(s 0) && s (inB + i)) := by
      rw [hst11, if_neg (by omega), hst10, if_neg (by omega), hst9, if_neg (by omega),
        hst8, if_pos (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
        hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
        hst2, if_neg (by omega), hst1, if_neg (by omega),
        show out + 9 * L + i - (out + 9 * L) = i by omega,
        hp7 0 (by omega), hp7 (inB + i) (by omega)]
      have h0 := hout_zero (9 * L + i) (by omega)
      rw [show postOutStart T L + (9 * L + i) = out + 9 * L + i by dsimp [out]; omega] at h0
      rw [h0, Bool.false_xor]
    rw [hst13, if_neg (by omega), hst12]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos (by omega), h11, hp11 0 (by omega), hp11 1 (by omega)]
      dsimp only [inB, out, scr]
      cases s 0 <;> cases s 1 <;> simp
    · rw [if_neg (by omega), h11]
      dsimp only [inB, out, scr]
      cases s 0 <;> cases s 1 <;> simp [hi0]
  have hc10 : ∀ i < L, st13 (out + 10 * L + i) =
      if !s 0 then s (inB + L + i) else if s 1 then s (scr + 2 * L + i) else s (scr + i) := by
    intro i hi
    have h9 : st9 (out + 10 * L + i) = xor (!(s 0) && s (inB + L + i)) ((s 0 && !(s 1)) && s (scr + i)) := by
      rw [hst9, if_pos (by omega), hst8, if_pos (by omega), hst7, if_neg (by omega),
        hst6, if_neg (by omega), hst5, if_neg (by omega), hst4, if_neg (by omega),
        hst3, if_neg (by omega), hst2, if_neg (by omega), hst1, if_neg (by omega),
        show out + 10 * L + i - (out + 9 * L) = L + i by omega,
        show out + 10 * L + i - (out + 10 * L) = i by omega,
        hp7 0 (by omega), hp7 (inB + (L + i)) (by omega), hp8 0 (by omega), hp8 1 (by omega),
        hp8 (scr + i) (by omega)]
      have h0 := hout_zero (10 * L + i) (by omega)
      rw [show postOutStart T L + (10 * L + i) = out + 10 * L + i by dsimp [out]; omega] at h0
      rw [h0, Bool.false_xor]
      simp [Nat.add_assoc]
    rw [hst13, if_pos (by omega), hst12, if_neg (by omega), hst11, if_neg (by omega),
      hst10, if_neg (by omega), show out + 10 * L + i - (out + 10 * L) = i by omega,
      h9, hp12 0 (by omega), hp12 1 (by omega), hp12 (scr + 2 * L + i) (by omega)]
    dsimp only [inB, out, scr]
    cases s 0 <;> cases s 1 <;> simp
  have hc11 : ∀ i < L, st13 (out + 11 * L + i) =
      if !s 0 then s (inB + 2 * L + i) else if s 1 then false else s (scr + L + i) := by
    intro i hi
    rw [hst13, if_neg (by omega), hst12, if_neg (by omega), hst11, if_neg (by omega),
      hst10, if_pos (by omega), hst9, if_neg (by omega), hst8, if_pos (by omega),
      hst7, if_neg (by omega), hst6, if_neg (by omega), hst5, if_neg (by omega),
      hst4, if_neg (by omega), hst3, if_neg (by omega), hst2, if_neg (by omega),
      hst1, if_neg (by omega),
      show out + 11 * L + i - (out + 9 * L) = 2 * L + i by omega,
      show out + 11 * L + i - (out + 11 * L) = i by omega,
      hp7 0 (by omega), hp7 (inB + (2 * L + i)) (by omega),
      hp9 0 (by omega), hp9 1 (by omega), hp9 (scr + L + i) (by omega)]
    have h0 := hout_zero (11 * L + i) (by omega)
    rw [show postOutStart T L + (11 * L + i) = out + 11 * L + i by dsimp [out]; omega] at h0
    rw [h0, Bool.false_xor]
    dsimp only [inB, out, scr]
    cases s 0 <;> cases s 1 <;> simp [Nat.add_assoc]
  exact ⟨hpres, hc0, hc1, hc2, hc5, hc8, hc9, hc10, hc11⟩

def postOutVals (M : ℕ) (ω isSome isInr : Bool) (v1 v2 v3 v4 vEta : ℕ) : Fin 12 → ℕ
  | ⟨0, _⟩ => if !ω then v3 else if isSome then (((if isInr then (M + v1 - v3) % M else v2) + vEta) % M) else 0
  | ⟨1, _⟩ => v4
  | ⟨2, _⟩ => if isInr then 1 else 0
  | ⟨3, _⟩ => v1
  | ⟨4, _⟩ => v2
  | ⟨5, _⟩ => if !ω then (if isInr then 1 else 0) else 0
  | ⟨6, _⟩ => if !ω then v1 else (if isInr then (M + v1 - v3) % M else v2)
  | ⟨7, _⟩ => if !ω then v2 else (if isInr then v3 else v1)
  | ⟨8, _⟩ => if ω then 1 else 0
  | ⟨9, _⟩ => if !ω then (if isInr then 1 else 0) else if isSome then 1 else 0
  | ⟨10, _⟩ =>
      let ab1 := if isInr then (M + v1 - v3) % M else v2
      let ab2 := if isInr then v3 else v1
      if !ω then v1 else if isSome then (ab1 + ab2) % M else ab1
  | ⟨11, _⟩ =>
      let ab2 := if isInr then v3 else v1
      if !ω then v2 else if isSome then 0 else ab2

lemma testBit_one_eq_decide (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  cases i with
  | zero => decide
  | succ n => simp [Nat.testBit_succ]

lemma postPhaseAOps_eval {N T M K L : ℕ} (hN : 3 * L ≤ N) (hL : 1 ≤ L) (hT : 2 * L ≤ T)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (ω isSome isInr : Bool) (v1 v2 v3 v4 vEta : ℕ)
    (hv1 : v1 < M) (hv2 : v2 < M) (hv3 : v3 < M) (hvEta : vEta < M)
    (s : ℕ → Bool)
    (h0 : s 0 = ω) (h1 : s 1 = isSome)
    (hEta : ∀ i < L, s (1 + L + i) = vEta.testBit i)
    (hb0 : ∀ i < L, s (1 + T + i) = (if isInr then 1 else 0).testBit i)
    (hb1 : ∀ i < L, s (1 + T + L + i) = v1.testBit i)
    (hb2 : ∀ i < L, s (1 + T + 2 * L + i) = v2.testBit i)
    (hb3 : ∀ i < L, s (1 + T + 3 * L + i) = v3.testBit i)
    (hb4 : ∀ i < L, s (1 + T + 4 * L + i) = v4.testBit i)
    (hout_zero : ∀ j < 12 * L, s (postOutStart T L + j) = false)
    (hscr_zero : ∀ j < 14 * L + 4, s (postScrStart T L + j) = false) :
    (∀ k, ¬ (postOutStart T L ≤ k ∧ k < postOutStart T L + 12 * L) →
      evalOps (postPhaseAOps (List.range N) T M K L) s k = s k) ∧
    (∀ f : Fin 12, ∀ i < L,
      evalOps (postPhaseAOps (List.range N) T M K L) s (postOutStart T L + f.val * L + i) =
        (postOutVals M ω isSome isInr v1 v2 v3 v4 vEta f).testBit i) := by
  have hN1 : L ≤ N := by omega
  let inB := 1 + T
  let out := postOutStart T L
  let scr := postScrStart T L
  have ho1 : 1 + T + 5 * L ≤ out := le_max_left _ _
  have ho2 : 12 * L ≤ out := le_max_right _ _
  have hsc : scr = out + 12 * L := rfl
  have hw := postW_eq T L
  let outP := fun k => out ≤ k ∧ k < out + 12 * L
  have hb0_0 : s inB = isInr := by
    have := hb0 0 hL; cases isInr <;> simpa using this
  have hcompV : ∀ op ∈ postScratchOps (List.range N) T M K L, ValidOp (postW T L) op :=
    postScratchOps_valid hN1 hL hT
  have hcompW : ∀ op ∈ postScratchOps (List.range N) T M K L, opAllWires (fun k => ¬ outP k) op :=
    postScratchOps_wires hN1 hT
  obtain ⟨s1, hs1_def⟩ : ∃ st, evalOps (postScratchOps (List.range N) T M K L) s = st := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k =
      if scr ≤ k ∧ k < scr + L then
        (if isInr then (M + v1 - v3) % M else v2).testBit (k - scr)
      else if scr + L ≤ k ∧ k < scr + 2 * L then
        (if isInr then v3 else v1).testBit (k - (scr + L))
      else if scr + 2 * L ≤ k ∧ k < scr + 3 * L then
        (((if isInr then (M + v1 - v3) % M else v2) + (if isInr then v3 else v1)) % M).testBit
          (k - (scr + 2 * L))
      else if scr + 3 * L ≤ k ∧ k < scr + 4 * L then
        (((if isInr then (M + v1 - v3) % M else v2) + vEta) % M).testBit (k - (scr + 3 * L))
      else s k := by
    rw [← hs1_def]
    exact postScratchOps_eval hN1 hL hT hM1 hML hK isInr v1 v2 v3 vEta hv1 hv2 hv3 hvEta s hEta hb0_0
      hb1 hb2 hb3 hscr_zero
  have hs1_out_zero : ∀ j < 12 * L, s1 (out + j) = false := by
    intro j hj
    rw [hs1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hout_zero j hj
  have hs1_flag_zero : s1 (scr + 5 * L) = false := by
    rw [hs1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hscr_zero (5 * L) (by omega)
  have hpop := postPopOps_eval hN hL hT s1 hs1_out_zero hs1_flag_zero
  have hb := evalOps_bennett_at outP (postScratchOps (List.range N) T M K L)
    (postPopOps (List.range N) T L) s hcompV hcompW
    (fun k hk => by rw [hs1_def]; exact hpop.1 k (by dsimp [outP] at hk; omega))
  refine ⟨fun k hk => hb.1 k hk, fun f i hi => ?_⟩
  have hk_in : outP (out + f.val * L + i) :=
    ⟨by omega, by
      have hf : f.val + 1 ≤ 12 := f.isLt
      have hmul : (f.val + 1) * L ≤ 12 * L := Nat.mul_le_mul_right L hf
      have hadd : f.val * L + L = (f.val + 1) * L := by ring
      omega⟩
  have heq := hb.2 (out + f.val * L + i) hk_in
  change evalOps (postPhaseAOps (List.range N) T M K L) s (out + f.val * L + i) = _
  rw [postPhaseAOps, heq, hs1_def]
  have hs1_0 : s1 0 = ω := by
    rw [hs1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h0
  have hs1_1 : s1 1 = isSome := by
    rw [hs1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h1
  have hs1_inB : ∀ m < 5 * L, s1 (1 + T + m) = s (1 + T + m) := by
    intro m hm
    change s1 (inB + m) = s (inB + m)
    rw [hs1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hs1_ab1 : ∀ j < L, s1 (postScrStart T L + j) = (if isInr then (M + v1 - v3) % M else v2).testBit j := by
    intro j hj; change s1 (scr + j) = _
    rw [hs1, if_pos (by omega), show scr + j - scr = j by omega]
  have hs1_ab2 : ∀ j < L, s1 (postScrStart T L + L + j) = (if isInr then v3 else v1).testBit j := by
    intro j hj; change s1 (scr + L + j) = _
    rw [hs1, if_neg (by omega), if_pos (by omega), show scr + L + j - (scr + L) = j by omega]
  have hs1_sum : ∀ j < L, s1 (postScrStart T L + 2 * L + j) =
      (((if isInr then (M + v1 - v3) % M else v2) + (if isInr then v3 else v1)) % M).testBit j := by
    intro j hj; change s1 (scr + 2 * L + j) = _
    rw [hs1, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show scr + 2 * L + j - (scr + 2 * L) = j by omega]
  have hs1_eta : ∀ j < L, s1 (postScrStart T L + 3 * L + j) =
      (((if isInr then (M + v1 - v3) % M else v2) + vEta) % M).testBit j := by
    intro j hj; change s1 (scr + 3 * L + j) = _
    rw [hs1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show scr + 3 * L + j - (scr + 3 * L) = j by omega]
  fin_cases f <;> simp only [zero_mul, one_mul, add_zero]
  · rw [hpop.2.1 i hi, hs1_0, hs1_1, show 1 + T + 3 * L + i = 1 + T + (3 * L + i) by omega,
      hs1_inB (3 * L + i) (by omega), show 1 + T + (3 * L + i) = 1 + T + 3 * L + i by omega,
      hb3 i hi, hs1_eta i hi]
    cases ω <;> cases isSome <;> simp [postOutVals]
  · rw [hpop.2.2.1 i hi, show 1 + T + 4 * L + i = 1 + T + (4 * L + i) by omega,
      hs1_inB (4 * L + i) (by omega), show 1 + T + (4 * L + i) = 1 + T + 4 * L + i by omega,
      hb4 i hi]
    rfl
  · rw [hpop.2.2.2.1 i (by omega), hs1_inB i (by omega), hb0 i hi]
    rfl
  · rw [show out + 3 * L + i = out + 2 * L + (L + i) by ring, hpop.2.2.2.1 (L + i) (by omega),
      hs1_inB (L + i) (by omega), show 1 + T + (L + i) = 1 + T + L + i by omega, hb1 i hi]
    rfl
  · rw [show out + 4 * L + i = out + 2 * L + (2 * L + i) by ring, hpop.2.2.2.1 (2 * L + i) (by omega),
      hs1_inB (2 * L + i) (by omega), show 1 + T + (2 * L + i) = 1 + T + 2 * L + i by omega, hb2 i hi]
    rfl
  · rw [hpop.2.2.2.2.1 i (by omega), hs1_0, hs1_inB i (by omega), hb0 i hi, if_pos hi]
    cases ω <;> simp [postOutVals]
  · rw [show out + 6 * L + i = out + 5 * L + (L + i) by ring, hpop.2.2.2.2.1 (L + i) (by omega),
      hs1_0, hs1_inB (L + i) (by omega), show 1 + T + (L + i) = 1 + T + L + i by omega,
      hb1 i hi, if_neg (by omega : ¬ L + i < L), if_pos (by omega : L + i < 2 * L),
      show L + i - L = i by omega, hs1_ab1 i hi]
    cases ω <;> simp [postOutVals]
  · rw [show out + 7 * L + i = out + 5 * L + (2 * L + i) by ring, hpop.2.2.2.2.1 (2 * L + i) (by omega),
      hs1_0, hs1_inB (2 * L + i) (by omega), show 1 + T + (2 * L + i) = 1 + T + 2 * L + i by omega,
      hb2 i hi, if_neg (by omega : ¬ 2 * L + i < L), if_neg (by omega : ¬ 2 * L + i < 2 * L),
      show 2 * L + i - 2 * L = i by omega, hs1_ab2 i hi]
    cases ω <;> simp [postOutVals]
  · rw [hpop.2.2.2.2.2.1 i hi, hs1_0]
    cases ω <;> simp [postOutVals, testBit_one_eq_decide]
  · rw [hpop.2.2.2.2.2.2.1 i hi, hs1_0, hs1_1, hs1_inB i (by omega), hb0 i hi]
    cases ω <;> cases isSome <;> simp [postOutVals, testBit_one_eq_decide]
  · rw [hpop.2.2.2.2.2.2.2.1 i hi, hs1_0, hs1_1,
      show 1 + T + L + i = 1 + T + (L + i) by omega, hs1_inB (L + i) (by omega),
      show 1 + T + (L + i) = 1 + T + L + i by omega, hb1 i hi,
      hs1_sum i hi, hs1_ab1 i hi]
    cases ω <;> cases isSome <;> simp [postOutVals]
  · rw [hpop.2.2.2.2.2.2.2.2 i hi, hs1_0, hs1_1,
      show 1 + T + 2 * L + i = 1 + T + (2 * L + i) by omega, hs1_inB (2 * L + i) (by omega),
      show 1 + T + (2 * L + i) = 1 + T + 2 * L + i by omega, hb2 i hi, hs1_ab2 i hi]
    cases ω <;> cases isSome <;> simp [postOutVals]

private lemma postUncompEta_eval {N T M K L : ℕ} (hN : 3 * L ≤ N) (hL : 1 ≤ L) (_hT : 2 * L ≤ T)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (ω isSome isInr : Bool) (v1 v2 v3 v4 vEta : ℕ)
    (hv1 : v1 < M) (hv2 : v2 < M) (hv3 : v3 < M) (hvEta : vEta < M)
    (hdom : (ω = false → isSome = false) ∧ (isSome = false → vEta = 0) ∧
      (isInr = false → v3 = 0 ∧ v4 = 0))
    (sA : ℕ → Bool)
    (h1 : sA 1 = isSome)
    (hEta : ∀ i < L, sA (1 + L + i) = vEta.testBit i)
    (hout : ∀ f : Fin 12, ∀ i < L, sA (postOutStart T L + f.val * L + i) =
      (postOutVals M ω isSome isInr v1 v2 v3 v4 vEta f).testBit i)
    (hscr_zero : ∀ j < 14 * L + 4, sA (postScrStart T L + j) = false) :
    let out := postOutStart T L
    let scr := postScrStart T L
    let comp1 := modSubOps (List.range N) out (out + 6 * L) (scr + 4 * L) (scr + 5 * L + 1) M K L
    let copy1 := ctrlCopyOps (List.range N) 1 (scr + 4 * L) (1 + L) L
    ∀ k, evalOps (comp1 ++ copy1 ++ comp1.reverse) sA k =
      if 1 + L ≤ k ∧ k < 1 + 2 * L then false else sA k := by
  have hN1 : L ≤ N := by omega
  let out := postOutStart T L
  let scr := postScrStart T L
  have ho1 : 1 + T + 5 * L ≤ out := le_max_left _ _
  have ho2 : 12 * L ≤ out := le_max_right _ _
  have hsc : scr = out + 12 * L := rfl
  have hw := postW_eq T L
  let comp1 := modSubOps (List.range N) out (out + 6 * L) (scr + 4 * L) (scr + 5 * L + 1) M K L
  let copy1 := ctrlCopyOps (List.range N) 1 (scr + 4 * L) (1 + L) L
  let outP1 := fun k => 1 + L ≤ k ∧ k < 1 + 2 * L
  let o0v := postOutVals M ω isSome isInr v1 v2 v3 v4 vEta ⟨0, by decide⟩
  let o6v := postOutVals M ω isSome isInr v1 v2 v3 v4 vEta ⟨6, by decide⟩
  have ho0v_lt : o0v < M := by
    dsimp [o0v, postOutVals]
    cases ω <;> cases isSome <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, hv3]
    · exact hM1
    · exact Nat.mod_lt _ (by omega)
  have ho6v_lt : o6v < M := by
    dsimp [o6v, postOutVals]
    cases ω <;> cases isInr <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, hv1]
    · exact hv2
    · exact Nat.mod_lt _ (by omega)
  have hcomp1V : ∀ op ∈ comp1, ValidOp (postW T L) op :=
    modSubOps_valid hN1 hL (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hcomp1W : ∀ op ∈ comp1, opAllWires (fun k => ¬ outP1 k) op :=
    modSubOps_wires hN1 (fun i hi => by dsimp [outP1]; omega) (fun i hi => by dsimp [outP1]; omega)
      (fun i hi => by dsimp [outP1]; omega) (fun j hj => by dsimp [outP1]; omega)
  have hst1_eval : ∀ k, evalOps comp1 sA k =
      if scr + 4 * L ≤ k ∧ k < scr + 5 * L then
        xor (sA k) (((M + o0v - o6v) % M).testBit (k - (scr + 4 * L)))
      else sA k := by
    have hm := modSubOps_eval (W := postW T L) (aOff := out) (bOff := out + 6 * L)
      (dst := scr + 4 * L) (scr := scr + 5 * L + 1)
      hN1 hL (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hM1 hML hK o0v o6v ho0v_lt ho6v_lt sA
      (fun i hi => by dsimp [out, o0v]; simpa using hout ⟨0, by decide⟩ i hi)
      (fun i hi => by dsimp [out, o6v]; simpa using hout ⟨6, by decide⟩ i hi)
      (fun j hj => by
        have h0 := hscr_zero (5 * L + 1 + j) (by omega)
        rwa [show postScrStart T L + (5 * L + 1 + j) = scr + 5 * L + 1 + j by dsimp [scr]; omega] at h0)
    intro k
    by_cases hk : scr + 4 * L ≤ k ∧ k < scr + 5 * L
    · rw [if_pos hk]; exact hm.2 k (by omega)
    · rw [if_neg hk]; exact hm.1 k (by omega)
  obtain ⟨st1, hst1_def⟩ : ∃ st, evalOps comp1 sA = st := ⟨_, rfl⟩
  have hst1 : ∀ k, st1 k =
      if scr + 4 * L ≤ k ∧ k < scr + 5 * L then
        xor (sA k) (((M + o0v - o6v) % M).testBit (k - (scr + 4 * L)))
      else sA k := by rw [← hst1_def]; exact hst1_eval
  have hcopy1_out : ∀ k, ¬ outP1 k → evalOps copy1 st1 k = st1 k := fun k hk => by
    dsimp [copy1]
    rw [ctrlCopyOps_eval (ctrl := 1) (src := scr + 4 * L) (dst := 1 + L) hN1
      (by omega) (by omega) (by omega), if_neg (by dsimp [outP1] at hk; omega)]
  have hb1_res := evalOps_bennett_at outP1 comp1 copy1 sA hcomp1V hcomp1W
    (fun k hk => by rw [hst1_def]; exact hcopy1_out k hk)
  dsimp only [out, scr, comp1, copy1]
  intro k
  by_cases hk : outP1 k
  · dsimp [outP1] at hk
    rw [if_pos hk, hb1_res.2 k hk, hst1_def]
    dsimp [copy1]
    rw [ctrlCopyOps_eval (ctrl := 1) (src := scr + 4 * L) (dst := 1 + L) hN1
      (by omega) (by omega) (by omega) st1 k, if_pos (by omega)]
    have hst1_k : st1 k = vEta.testBit (k - (1 + L)) := by
      rw [hst1, if_neg (by omega)]
      simpa [show 1 + L + (k - (1 + L)) = k by omega] using hEta (k - (1 + L)) (by omega)
    have hst1_1 : st1 1 = isSome := by
      rw [hst1, if_neg (by omega)]; exact h1
    have hst1_aux : st1 (scr + 4 * L + (k - (1 + L))) =
        ((M + o0v - o6v) % M).testBit (k - (1 + L)) := by
      rw [hst1, if_pos (by omega)]
      have hz : sA (scr + 4 * L + (k - (1 + L))) = false := by
        have h0 := hscr_zero (4 * L + (k - (1 + L))) (by omega)
        rwa [show postScrStart T L + (4 * L + (k - (1 + L))) = scr + 4 * L + (k - (1 + L)) by
          dsimp [scr]; omega] at h0
      rw [hz, Bool.false_xor, show scr + 4 * L + (k - (1 + L)) - (scr + 4 * L) = k - (1 + L) by omega]
    rw [hst1_k, hst1_1, hst1_aux]
    cases hss : isSome
    · simp [hdom.2.1 hss]
    · have hw_true : ω = true := by
        cases hw0 : ω
        · exfalso; have := hdom.1 hw0; rw [hss] at this; cases this
        · rfl
      let ab1 := if isInr then (M + v1 - v3) % M else v2
      have hab1_lt : ab1 < M := by
        dsimp [ab1]; cases isInr <;> simp [hv2, Nat.mod_lt _ (by omega : 0 < M)]
      have ho0_eq : o0v = (ab1 + vEta) % M := by simp [o0v, postOutVals, hw_true, hss, ab1]
      have ho6_eq : o6v = ab1 := by simp [o6v, postOutVals, hw_true, ab1]
      have hdiff : (M + o0v - o6v) % M = vEta := by
        rw [ho0_eq, ho6_eq]
        by_cases hsum : ab1 + vEta < M
        · rw [Nat.mod_eq_of_lt hsum, show M + (ab1 + vEta) - ab1 = M + vEta by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hvEta]
        · have hlt2 : ab1 + vEta < 2 * M := by omega
          have hmod : (ab1 + vEta) % M = ab1 + vEta - M := by
            have hdm : (ab1 + vEta) % M + M * ((ab1 + vEta) / M) = ab1 + vEta := Nat.mod_add_div _ _
            have hdiv : (ab1 + vEta) / M = 1 :=
              Nat.div_eq_of_lt_le (by linarith) (by linarith)
            rw [hdiv, mul_one] at hdm; omega
          rw [hmod, show M + (ab1 + vEta - M) - ab1 = vEta by omega, Nat.mod_eq_of_lt hvEta]
      rw [hdiff]; simp
  · dsimp [outP1] at hk
    rw [if_neg hk]
    exact hb1_res.1 k hk

lemma postUncompOps_eval {N T M K L : ℕ} (hN : 3 * L ≤ N) (hL : 1 ≤ L) (hT : 2 * L ≤ T)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (ω isSome isInr : Bool) (v1 v2 v3 v4 vEta : ℕ)
    (hv1 : v1 < M) (hv2 : v2 < M) (hv3 : v3 < M) (hvEta : vEta < M)
    (hdom : (ω = false → isSome = false) ∧ (isSome = false → vEta = 0) ∧
      (isInr = false → v3 = 0 ∧ v4 = 0))
    (sA : ℕ → Bool)
    (h0 : sA 0 = ω) (h1 : sA 1 = isSome)
    (hEta : ∀ i < L, sA (1 + L + i) = vEta.testBit i)
    (hb0 : ∀ i < L, sA (1 + T + i) = (if isInr then 1 else 0).testBit i)
    (hb1 : ∀ i < L, sA (1 + T + L + i) = v1.testBit i)
    (hb2 : ∀ i < L, sA (1 + T + 2 * L + i) = v2.testBit i)
    (hb3 : ∀ i < L, sA (1 + T + 3 * L + i) = v3.testBit i)
    (hb4 : ∀ i < L, sA (1 + T + 4 * L + i) = v4.testBit i)
    (hout : ∀ f : Fin 12, ∀ i < L, sA (postOutStart T L + f.val * L + i) =
      (postOutVals M ω isSome isInr v1 v2 v3 v4 vEta f).testBit i)
    (hscr_zero : ∀ j < 14 * L + 4, sA (postScrStart T L + j) = false) :
    (∀ k, (k = 0 ∨ k = 1 ∨ (1 + L ≤ k ∧ k < 1 + 2 * L) ∨
        (1 + T ≤ k ∧ k < 1 + T + 5 * L) ∨ postScrStart T L ≤ k) →
      (k < postScrStart T L + 14 * L + 4) →
      evalOps (postUncompOps (List.range N) T M K L) sA k = false) ∧
    (∀ k, ¬ (k = 0 ∨ k = 1 ∨ (1 + L ≤ k ∧ k < 1 + 2 * L) ∨
        (1 + T ≤ k ∧ k < 1 + T + 5 * L) ∨ (postScrStart T L ≤ k ∧ k < postScrStart T L + 14 * L + 4)) →
      evalOps (postUncompOps (List.range N) T M K L) sA k = sA k) := by
  have hN1 : L ≤ N := by omega
  let inB := 1 + T
  let out := postOutStart T L
  let scr := postScrStart T L
  have ho1 : 1 + T + 5 * L ≤ out := le_max_left _ _
  have ho2 : 12 * L ≤ out := le_max_right _ _
  have hsc : scr = out + 12 * L := rfl
  let comp1 := modSubOps (List.range N) out (out + 6 * L) (scr + 4 * L) (scr + 5 * L + 1) M K L
  let copy1 := ctrlCopyOps (List.range N) 1 (scr + 4 * L) (1 + L) L
  obtain ⟨st2, hst2_def⟩ : ∃ st, evalOps (comp1 ++ copy1 ++ comp1.reverse) sA = st := ⟨_, rfl⟩
  have hst2 : ∀ k, st2 k =
      if 1 + L ≤ k ∧ k < 1 + 2 * L then false else sA k := by
    intro k; rw [← hst2_def]
    exact postUncompEta_eval hN hL hT hM1 hML hK ω isSome isInr v1 v2 v3 v4 vEta
      hv1 hv2 hv3 hvEta hdom sA h1 hEta hout hscr_zero k
  obtain ⟨st3, hst3_def⟩ : ∃ st, evalOps [opCcx (out + 8 * L) (out + 9 * L) 1] st2 = st := ⟨_, rfl⟩
  have hst3 : ∀ k, st3 k = if k = 1 then false else st2 k := by
    intro k
    rw [← hst3_def]
    simp only [evalOps_cons, evalOps_nil, evalOp, opCcx, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, Function.update_apply]
    by_cases hk1 : k = 1
    · subst hk1
      rw [if_pos rfl, if_pos rfl]
      have hs2_1 : st2 1 = isSome := by rw [hst2, if_neg (by omega)]; exact h1
      have hs2_o8 : st2 (out + 8 * L) = ω := by
        rw [hst2, if_neg (by omega)]
        cases ω <;> simpa [postOutVals] using hout ⟨8, by decide⟩ 0 hL
      have hs2_o9 : st2 (out + 9 * L) = (if !ω then (if isInr then 1 else 0) else if isSome then 1 else 0).testBit 0 := by
        rw [hst2, if_neg (by omega)]
        simpa [postOutVals] using hout ⟨9, by decide⟩ 0 hL
      rw [hs2_1, hs2_o8, hs2_o9]
      cases hss : isSome
      · cases hw0 : ω <;> simp
      · have hw0 : ω = true := by
          cases hw1 : ω
          · exfalso; have := hdom.1 hw1; rw [hss] at this; cases this
          · rfl
        simp [hw0]
    · rw [if_neg hk1, if_neg hk1]
  obtain ⟨st4, hst4_def⟩ : ∃ st, evalOps (cnotCopyOps (List.range N) (out + 2 * L) inB (3 * L)) st3 = st :=
    ⟨_, rfl⟩
  have hst4 : ∀ k, st4 k = if inB ≤ k ∧ k < inB + 3 * L then false else st3 k := by
    intro k
    rw [← hst4_def, cnotCopyOps_eval (src := out + 2 * L) (dst := inB) hN (by omega) st3 k]
    by_cases hk : inB ≤ k ∧ k < inB + 3 * L
    · simp only [hk]
      have hs3_k : st3 k = sA k := by rw [hst3, if_neg (by omega), hst2, if_neg (by omega)]
      have hs3_o : st3 (out + 2 * L + (k - inB)) = sA (out + 2 * L + (k - inB)) := by
        rw [hst3, if_neg (by omega), hst2, if_neg (by omega)]
      rw [hs3_k, hs3_o]
      have heq : sA k = sA (out + 2 * L + (k - inB)) := by
        by_cases h1L : k - inB < L
        · conv_lhs => rw [show k = 1 + T + (k - inB) by dsimp [inB]; omega]
          rw [hb0 _ h1L]
          simpa [postOutVals, Nat.add_assoc] using (hout ⟨2, by decide⟩ (k - inB) h1L).symm
        · by_cases h2L : k - inB < 2 * L
          · conv_lhs => rw [show k = 1 + T + L + (k - inB - L) by dsimp [inB]; omega]
            rw [show out + 2 * L + (k - inB) = out + 3 * L + (k - inB - L) by omega, hb1 _ (by omega)]
            simpa [postOutVals] using (hout ⟨3, by decide⟩ (k - inB - L) (by omega)).symm
          · conv_lhs => rw [show k = 1 + T + 2 * L + (k - inB - 2 * L) by dsimp [inB]; omega]
            rw [show out + 2 * L + (k - inB) = out + 4 * L + (k - inB - 2 * L) by omega, hb2 _ (by omega)]
            simpa [postOutVals] using (hout ⟨4, by decide⟩ (k - inB - 2 * L) (by omega)).symm
      rw [heq]; cases sA (out + 2 * L + (k - inB)) <;> rfl
    · simp only [hk, ↓reduceIte]
  obtain ⟨st5, hst5_def⟩ : ∃ st, evalOps (cnotCopyOps (List.range N) (out + L) (inB + 4 * L) L) st4 = st :=
    ⟨_, rfl⟩
  have hst5 : ∀ k, st5 k = if inB + 4 * L ≤ k ∧ k < inB + 5 * L then false else st4 k := by
    intro k
    have hc := cnotCopyOps_eval (src := out + L) (dst := inB + 4 * L) hN1 (by omega) st4 k
    rw [show inB + 4 * L + L = inB + 5 * L by omega] at hc
    rw [← hst5_def, hc]
    by_cases hk : inB + 4 * L ≤ k ∧ k < inB + 5 * L
    · simp only [hk]
      have hs4_k : st4 k = v4.testBit (k - (inB + 4 * L)) := by
        rw [hst4, if_neg (by omega), hst3, if_neg (by omega), hst2, if_neg (by omega)]
        simpa [show 1 + T + 4 * L + (k - (inB + 4 * L)) = k by dsimp [inB]; omega] using
          hb4 (k - (inB + 4 * L)) (by omega)
      have hs4_o : st4 (out + L + (k - (inB + 4 * L))) = v4.testBit (k - (inB + 4 * L)) := by
        rw [hst4, if_neg (by omega), hst3, if_neg (by omega), hst2, if_neg (by omega)]
        simpa [postOutVals] using hout ⟨1, by decide⟩ (k - (inB + 4 * L)) (by omega)
      rw [hs4_k, hs4_o]; cases v4.testBit (k - (inB + 4 * L)) <;> rfl
    · simp only [hk, ↓reduceIte]
  have hst5_flag : st5 (scr + 5 * L) = false := by
    rw [hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
      hst2, if_neg (by omega)]
    have h0 := hscr_zero (5 * L) (by omega)
    rwa [show postScrStart T L + 5 * L = scr + 5 * L by rfl] at h0
  obtain ⟨st6, hst6_def⟩ : ∃ st, evalOps (andNotFlagOps (List.range N) (out + 2 * L) (out + 8 * L)
      (scr + 5 * L) out (inB + 3 * L) L) st5 = st := ⟨_, rfl⟩
  have hst6 : ∀ k, st6 k =
      if inB + 3 * L ≤ k ∧ k < inB + 4 * L then
        xor (v3.testBit (k - (inB + 3 * L))) ((isInr && !ω) && v3.testBit (k - (inB + 3 * L)))
      else st5 k := by
    intro k
    have ha := andNotFlagOps_eval (c1 := out + 2 * L) (c2 := out + 8 * L) (flag := scr + 5 * L)
      (src := out) (dst := inB + 3 * L) hN1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) st5 hst5_flag k
    rw [show inB + 3 * L + L = inB + 4 * L by omega] at ha
    rw [← hst6_def, ha]
    by_cases hk : inB + 3 * L ≤ k ∧ k < inB + 4 * L
    · simp only [hk]
      have hs5_k : st5 k = v3.testBit (k - (inB + 3 * L)) := by
        rw [hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
          hst2, if_neg (by omega)]
        simpa [show 1 + T + 3 * L + (k - (inB + 3 * L)) = k by dsimp [inB]; omega] using
          hb3 (k - (inB + 3 * L)) (by omega)
      have hs5_o2 : st5 (out + 2 * L) = isInr := by
        rw [hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
          hst2, if_neg (by omega)]
        have := hout ⟨2, by decide⟩ 0 hL
        cases isInr <;> simpa [postOutVals, testBit_one_eq_decide] using this
      have hs5_o8 : st5 (out + 8 * L) = ω := by
        rw [hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
          hst2, if_neg (by omega)]
        have := hout ⟨8, by decide⟩ 0 hL
        cases ω <;> simpa [postOutVals, testBit_one_eq_decide] using this
      have hs5_o0 : st5 (out + (k - (inB + 3 * L))) =
          (if !ω then v3 else if isSome then (((if isInr then (M + v1 - v3) % M else v2) + vEta) % M) else 0).testBit
            (k - (inB + 3 * L)) := by
        rw [hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
          hst2, if_neg (by omega)]
        simpa [postOutVals] using hout ⟨0, by decide⟩ (k - (inB + 3 * L)) (by omega)
      rw [hs5_k, hs5_o2, hs5_o8, hs5_o0]
      cases ω <;> simp
    · simp only [hk, ↓reduceIte]
  have hst6_flag : st6 (scr + 5 * L) = false := by rw [hst6, if_neg (by omega)]; exact hst5_flag
  obtain ⟨st7, hst7_def⟩ : ∃ st, evalOps (andFlagOps (List.range N) (out + 2 * L) (out + 8 * L)
      (scr + 5 * L) (out + 7 * L) (inB + 3 * L) L) st6 = st := ⟨_, rfl⟩
  have hst7 : ∀ k, st7 k = if inB + 3 * L ≤ k ∧ k < inB + 4 * L then false else st6 k := by
    intro k
    have ha := andFlagOps_eval (c1 := out + 2 * L) (c2 := out + 8 * L) (flag := scr + 5 * L)
      (src := out + 7 * L) (dst := inB + 3 * L) hN1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) st6 hst6_flag k
    rw [show inB + 3 * L + L = inB + 4 * L by omega] at ha
    rw [← hst7_def, ha]
    by_cases hk : inB + 3 * L ≤ k ∧ k < inB + 4 * L
    · simp only [hk]
      have hs6_k : st6 k = xor (v3.testBit (k - (inB + 3 * L))) ((isInr && !ω) && v3.testBit (k - (inB + 3 * L))) := by
        rw [hst6, if_pos hk]
      have hs6_o2 : st6 (out + 2 * L) = isInr := by
        rw [hst6, if_neg (by omega), hst5, if_neg (by omega), hst4, if_neg (by omega),
          hst3, if_neg (by omega), hst2, if_neg (by omega)]
        have := hout ⟨2, by decide⟩ 0 hL
        cases isInr <;> simpa [postOutVals, testBit_one_eq_decide] using this
      have hs6_o8 : st6 (out + 8 * L) = ω := by
        rw [hst6, if_neg (by omega), hst5, if_neg (by omega), hst4, if_neg (by omega),
          hst3, if_neg (by omega), hst2, if_neg (by omega)]
        have := hout ⟨8, by decide⟩ 0 hL
        cases ω <;> simpa [postOutVals, testBit_one_eq_decide] using this
      have hs6_o7 : st6 (out + 7 * L + (k - (inB + 3 * L))) =
          (if !ω then v2 else (if isInr then v3 else v1)).testBit (k - (inB + 3 * L)) := by
        rw [hst6, if_neg (by omega), hst5, if_neg (by omega), hst4, if_neg (by omega),
          hst3, if_neg (by omega), hst2, if_neg (by omega)]
        simpa [postOutVals] using hout ⟨7, by decide⟩ (k - (inB + 3 * L)) (by omega)
      rw [hs6_k, hs6_o2, hs6_o8, hs6_o7]
      cases hir : isInr
      · have hv30 := (hdom.2.2 hir).1; subst hv30; simp
      · cases ω <;> simp
    · simp only [hk, ↓reduceIte]
  obtain ⟨st8, hst8_def⟩ : ∃ st, evalOps [opCnot (out + 8 * L) 0] st7 = st := ⟨_, rfl⟩
  have hst8 : ∀ k, st8 k = if k = 0 then false else st7 k := by
    intro k
    rw [← hst8_def]
    simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, if_pos rfl]
      have hs7_0 : st7 0 = ω := by
        rw [hst7, if_neg (by omega), hst6, if_neg (by omega), hst5, if_neg (by omega),
          hst4, if_neg (by omega), hst3, if_neg (by omega), hst2, if_neg (by omega)]
        exact h0
      have hs7_o8 : st7 (out + 8 * L) = ω := by
        rw [hst7, if_neg (by omega), hst6, if_neg (by omega), hst5, if_neg (by omega),
          hst4, if_neg (by omega), hst3, if_neg (by omega), hst2, if_neg (by omega)]
        have := hout ⟨8, by decide⟩ 0 hL
        cases ω <;> simpa [postOutVals, testBit_one_eq_decide] using this
      rw [hs7_0, hs7_o8]; cases ω <;> rfl
    · rw [if_neg hk0, if_neg hk0]
  have h_eq : evalOps (postUncompOps (List.range N) T M K L) sA = st8 := by
    rw [← hst8_def, ← hst7_def, ← hst6_def, ← hst5_def, ← hst4_def, ← hst3_def, ← hst2_def,
      postUncompOps]
    dsimp only [comp1, copy1, inB, out, scr]
    simp only [← evalOps_append, List.append_assoc]
  clear hst2_def hst3_def hst4_def hst5_def hst6_def hst7_def hst8_def hst5_flag hst6_flag
    comp1 copy1 h0 h1 hEta hb0 hb1 hb2 hb3 hb4 hv1 hv2 hv3 hvEta hdom hN1
  rw [h_eq]
  refine ⟨fun k hk hk_bnd => ?_, fun k hnk => ?_⟩
  · rcases hk with rfl | rfl | h_eta | h_b | h_scr
    · rw [hst8, if_pos rfl]
    · rw [hst8, if_neg (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
        hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_pos rfl]
    · rw [hst8, if_neg (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
        hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
        hst2, if_pos h_eta]
    · by_cases h02 : inB ≤ k ∧ k < inB + 3 * L
      · rw [hst8, if_neg (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
          hst5, if_neg (by omega), hst4, if_pos h02]
      · by_cases h3 : inB + 3 * L ≤ k ∧ k < inB + 4 * L
        · rw [hst8, if_neg (by omega), hst7, if_pos h3]
        · rw [hst8, if_neg (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
            hst5, if_pos (by omega)]
    · rw [hst8, if_neg (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
        hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
        hst2, if_neg (by omega)]
      have h0 := hscr_zero (k - scr) (by omega)
      rwa [show postScrStart T L + (k - scr) = k by dsimp [scr]; omega] at h0
  · rw [hst8, if_neg (by omega), hst7, if_neg (by omega), hst6, if_neg (by omega),
      hst5, if_neg (by omega), hst4, if_neg (by omega), hst3, if_neg (by omega),
      hst2, if_neg (by omega)]

lemma postOpsF_eval {N T M K L : ℕ} (hN : 12 * L ≤ N) (hL : 1 ≤ L) (hT : 2 * L ≤ T)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (ω isSome isInr : Bool) (v1 v2 v3 v4 vEta : ℕ)
    (hv1 : v1 < M) (hv2 : v2 < M) (hv3 : v3 < M) (hvEta : vEta < M)
    (hdom : (ω = false → isSome = false) ∧ (isSome = false → vEta = 0) ∧
      (isInr = false → v3 = 0 ∧ v4 = 0))
    (s : ℕ → Bool)
    (h0 : s 0 = ω) (h1 : s 1 = isSome)
    (hpad1 : ∀ k, 2 ≤ k → k < 1 + L → s k = false)
    (hEta : ∀ i < L, s (1 + L + i) = vEta.testBit i)
    (hpad2 : ∀ k, 1 + 2 * L ≤ k → k < 1 + T → s k = false)
    (hb0 : ∀ i < L, s (1 + T + i) = (if isInr then 1 else 0).testBit i)
    (hb1 : ∀ i < L, s (1 + T + L + i) = v1.testBit i)
    (hb2 : ∀ i < L, s (1 + T + 2 * L + i) = v2.testBit i)
    (hb3 : ∀ i < L, s (1 + T + 3 * L + i) = v3.testBit i)
    (hb4 : ∀ i < L, s (1 + T + 4 * L + i) = v4.testBit i)
    (hhi : ∀ k, postInW T L ≤ k → s k = false) :
    ∀ k, evalOps (postOpsF (List.range N) T M K L) s k =
      if hk : k < 12 * L then
        (postOutVals M ω isSome isInr v1 v2 v3 v4 vEta
          ⟨k / L, Nat.div_lt_of_lt_mul (by omega)⟩).testBit (k % L)
      else false := by
  have hN3 : 3 * L ≤ N := by omega
  let out := postOutStart T L
  let scr := postScrStart T L
  have ho1 : 1 + T + 5 * L ≤ out := le_max_left _ _
  have ho2 : 12 * L ≤ out := le_max_right _ _
  have hsc : scr = out + 12 * L := rfl
  have hpi : postInW T L = 1 + T + 5 * L := rfl
  have hout_zero : ∀ j < 12 * L, s (out + j) = false := fun j hj => hhi _ (by omega)
  have hscr_zero : ∀ j < 14 * L + 4, s (scr + j) = false := fun j hj => hhi _ (by omega)
  have hA := postPhaseAOps_eval hN3 hL hT hM1 hML hK ω isSome isInr v1 v2 v3 v4 vEta
    hv1 hv2 hv3 hvEta s h0 h1 hEta hb0 hb1 hb2 hb3 hb4 hout_zero hscr_zero
  obtain ⟨sA, hsA_def⟩ : ∃ st, evalOps (postPhaseAOps (List.range N) T M K L) s = st := ⟨_, rfl⟩
  rw [hsA_def] at hA
  have hsA_pres : ∀ k, ¬ (out ≤ k ∧ k < out + 12 * L) → sA k = s k := hA.1
  have hsA0 : sA 0 = ω := by rw [hsA_pres _ (by omega)]; exact h0
  have hsA1 : sA 1 = isSome := by rw [hsA_pres _ (by omega)]; exact h1
  have hsAEta : ∀ i < L, sA (1 + L + i) = vEta.testBit i := fun i hi => by
    rw [hsA_pres _ (by omega)]; exact hEta i hi
  have hsAb0 : ∀ i < L, sA (1 + T + i) = (if isInr then 1 else 0).testBit i := fun i hi => by
    rw [hsA_pres _ (by omega)]; exact hb0 i hi
  have hsAb1 : ∀ i < L, sA (1 + T + L + i) = v1.testBit i := fun i hi => by
    rw [hsA_pres _ (by omega)]; exact hb1 i hi
  have hsAb2 : ∀ i < L, sA (1 + T + 2 * L + i) = v2.testBit i := fun i hi => by
    rw [hsA_pres _ (by omega)]; exact hb2 i hi
  have hsAb3 : ∀ i < L, sA (1 + T + 3 * L + i) = v3.testBit i := fun i hi => by
    rw [hsA_pres _ (by omega)]; exact hb3 i hi
  have hsAb4 : ∀ i < L, sA (1 + T + 4 * L + i) = v4.testBit i := fun i hi => by
    rw [hsA_pres _ (by omega)]; exact hb4 i hi
  have hsA_scr : ∀ j < 14 * L + 4, sA (scr + j) = false := fun j hj => by
    rw [hsA_pres _ (by omega)]
    have h0 := hscr_zero j hj
    rwa [show postScrStart T L + j = scr + j by rfl] at h0
  have hU := postUncompOps_eval hN3 hL hT hM1 hML hK ω isSome isInr v1 v2 v3 v4 vEta
    hv1 hv2 hv3 hvEta hdom sA hsA0 hsA1 hsAEta hsAb0 hsAb1 hsAb2 hsAb3 hsAb4 hA.2 hsA_scr
  obtain ⟨sU, hsU_def⟩ : ∃ st, evalOps (postUncompOps (List.range N) T M K L) sA = st := ⟨_, rfl⟩
  rw [hsU_def] at hU
  have hsU_low : ∀ j < 12 * L, sU j = false := by
    intro j hj
    by_cases h0j : j = 0
    · exact hU.1 j (Or.inl h0j) (by omega)
    · by_cases h1j : j = 1
      · exact hU.1 j (Or.inr (Or.inl h1j)) (by omega)
      · by_cases hp1 : 2 ≤ j ∧ j < 1 + L
        · rw [hU.2 j (by omega), hsA_pres j (by omega)]; exact hpad1 j hp1.1 hp1.2
        · by_cases heta : 1 + L ≤ j ∧ j < 1 + 2 * L
          · exact hU.1 j (Or.inr (Or.inr (Or.inl heta))) (by omega)
          · by_cases hp2 : 1 + 2 * L ≤ j ∧ j < 1 + T
            · rw [hU.2 j (by omega), hsA_pres j (by omega)]; exact hpad2 j hp2.1 hp2.2
            · by_cases hb : 1 + T ≤ j ∧ j < 1 + T + 5 * L
              · exact hU.1 j (Or.inr (Or.inr (Or.inr (Or.inl hb)))) (by omega)
              · rw [hU.2 j (by omega), hsA_pres j (by omega)]; exact hhi j (by omega)
  intro k
  have happ : evalOps (postOpsF (List.range N) T M K L) s k =
      evalOps (swapRangeOps (List.range N) 0 out (12 * L)) sU k := by
    dsimp only [postOpsF]; rw [evalOps_append, evalOps_append, hsA_def, hsU_def]
  rw [happ, swapRangeOps_eval (a := 0) (b := out) hN (by omega) sU k]
  by_cases hk : k < 12 * L
  · rw [if_pos (by omega), dif_pos hk, show k - 0 = k by omega]
    have hsU_out : sU (out + k) =
        (postOutVals M ω isSome isInr v1 v2 v3 v4 vEta ⟨k / L, Nat.div_lt_of_lt_mul (by omega)⟩).testBit (k % L) := by
      have hout_k : sU (out + k) = sA (out + k) := hU.2 (out + k) (by omega)
      rw [hout_k]
      have hdm : (k / L) * L + k % L = k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod k L
      have hdecomp : out + k = out + (k / L) * L + (k % L) := by
        conv_lhs => rw [← hdm, ← Nat.add_assoc]
      have hdiv : k / L < 12 := Nat.div_lt_of_lt_mul (by omega)
      have hmod : k % L < L := Nat.mod_lt _ hL
      rw [hdecomp]
      exact hA.2 ⟨k / L, hdiv⟩ (k % L) hmod
    exact hsU_out
  · rw [if_neg (by omega), dif_neg hk]
    by_cases hk_out : out ≤ k ∧ k < out + 12 * L
    · rw [if_pos hk_out, Nat.zero_add]; exact hsU_low (k - out) (by omega)
    · rw [if_neg hk_out]
      by_cases hk_scr : scr ≤ k ∧ k < scr + 14 * L + 4
      · exact hU.1 k (Or.inr (Or.inr (Or.inr (Or.inr hk_scr.1)))) hk_scr.2
      · by_cases hk_lt1 : k < 1 + T
        · rw [hU.2 k (by omega), hsA_pres k hk_out]; exact hpad2 k (by omega) hk_lt1
        · by_cases hk_b : k < 1 + T + 5 * L
          · exact hU.1 k (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hk_b⟩)))) (by omega)
          · rw [hU.2 k (by omega), hsA_pres k hk_out]; exact hhi k (by omega)

end CircuitEngine

/-! ### Section 3E: Connecting `preEquiv` and `postOpsF` to `cosetCode`, `sumCode`, `mackeyMidCode` -/

def cx0 (D : FieldData) (b : D.BOutLabel) : Qubits ((D.r + 1) * D.labW + 5 * D.labW) :=
  appendCode (fun _ : Unit => D.tagCode (.inl 0)) D.bOutCode ((), b)

def cx1 (D : FieldData) : D.Fq × D.BOutLabel → Qubits ((D.r + 1) * D.labW + 5 * D.labW) :=
  appendCode (fun a : D.Fq => D.tagCode (.inl a)) D.bOutCode

def cy1 (D : FieldData) : Option D.Lab × D.BOutLabel → Qubits ((D.r + 1) * D.labW + 5 * D.labW) :=
  appendCode (fun c : Option D.Lab => D.tagCode (D.xEmb c)) D.bOutCode

lemma digit_zero_eq (D : FieldData) (j : ℕ) : D.digit 0 j = 0 := by
  simp [FieldData.digit]

lemma padTo_preEquiv_eq (D : FieldData) (tb : CosetT D × D.BOutLabel) :
    padTo ((1 + (D.r + 1) * D.labW) + 5 * D.labW) (appendCode (cosetCode D) D.bOutCode tb) =
      padTo ((1 + (D.r + 1) * D.labW) + 5 * D.labW) (sumCode (cx0 D) (cx1 D) (preEquiv D tb)) := by
  ext ⟨i, hi⟩
  have hlt1 : i < (1 + (D.r + 1) * D.labW) + 5 * D.labW := by omega
  have hlt2 : i < 1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW) := by omega
  rw [padTo, dif_pos hlt1, padTo, dif_pos hlt2]
  by_cases hltB : i < 1 + (D.r + 1) * D.labW
  · have hL : (⟨i, hlt1⟩ : Fin ((1 + (D.r + 1) * D.labW) + 5 * D.labW)) =
        Fin.castAdd (5 * D.labW) ⟨i, hltB⟩ := rfl
    by_cases h0 : i = 0
    · subst h0
      have h0L : (⟨0, hltB⟩ : Fin (1 + (D.r + 1) * D.labW)) =
          Fin.castAdd ((D.r + 1) * D.labW) ⟨0, by omega⟩ := rfl
      have h0R : (⟨0, hlt2⟩ : Fin (1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW))) =
          Fin.castAdd (max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW)) ⟨0, by omega⟩ := rfl
      rcases tb with ⟨_ | x, b⟩
      · have hpre : preEquiv D (.inl (), b) = .inl b := rfl
        dsimp only [appendCode, cosetCode, boolAppCode, sumCode]
        rw [hpre]
        dsimp only
        rw [hL, Fin.append_left, h0L, Fin.append_left, h0R, Fin.append_left]
      · have hpre : preEquiv D (.inr x, b) = .inr (x, b) := rfl
        dsimp only [appendCode, cosetCode, boolAppCode, sumCode]
        rw [hpre]
        dsimp only
        rw [hL, Fin.append_left, h0L, Fin.append_left, h0R, Fin.append_left]
    · have hp1 : 1 ≤ i := by omega
      have h1L : (⟨i, hltB⟩ : Fin (1 + (D.r + 1) * D.labW)) = Fin.natAdd 1 ⟨i - 1, by omega⟩ := by ext; simp [hp1]
      have h1R : (⟨i, hlt2⟩ : Fin (1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW))) =
          Fin.natAdd 1 ⟨i - 1, by omega⟩ := by ext; simp [hp1]
      have h_tag : (⟨i - 1, by omega⟩ : Fin ((D.r + 1) * D.labW + 5 * D.labW)) =
          Fin.castAdd (5 * D.labW) ⟨i - 1, by omega⟩ := rfl
      rcases tb with ⟨_ | x, b⟩
      · have hpre : preEquiv D (.inl (), b) = .inl b := rfl
        dsimp only [appendCode, cosetCode, boolAppCode, sumCode, cx0]
        rw [hpre]
        dsimp only
        rw [hL, Fin.append_left, h1L, Fin.append_right, h1R, Fin.append_right]
        rw [padTo, dif_pos (by omega), h_tag, Fin.append_left]
      · have hpre : preEquiv D (.inr x, b) = .inr (x, b) := rfl
        dsimp only [appendCode, cosetCode, boolAppCode, sumCode, cx1]
        rw [hpre]
        dsimp only
        rw [hL, Fin.append_left, h1L, Fin.append_right, h1R, Fin.append_right]
        rw [padTo, dif_pos (by omega), h_tag, Fin.append_left]
  · have hgeB : 1 + (D.r + 1) * D.labW ≤ i := by omega
    have hRL : (⟨i, hlt1⟩ : Fin ((1 + (D.r + 1) * D.labW) + 5 * D.labW)) =
        Fin.natAdd (1 + (D.r + 1) * D.labW) ⟨i - (1 + (D.r + 1) * D.labW), by omega⟩ := by
      ext; simp [hgeB]
    have h1R : (⟨i, hlt2⟩ : Fin (1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW))) =
        Fin.natAdd 1 ⟨i - 1, by omega⟩ := by ext; simp [(by omega : 1 ≤ i)]
    have h_b : (⟨i - 1, by omega⟩ : Fin ((D.r + 1) * D.labW + 5 * D.labW)) =
        Fin.natAdd ((D.r + 1) * D.labW) ⟨i - (1 + (D.r + 1) * D.labW), by omega⟩ := by
      ext; dsimp; omega
    rcases tb with ⟨_ | x, b⟩
    · have hpre : preEquiv D (.inl (), b) = .inl b := rfl
      dsimp only [appendCode, cosetCode, boolAppCode, sumCode, cx0]
      rw [hpre]
      dsimp only
      rw [hRL, Fin.append_right, h1R, Fin.append_right, padTo, dif_pos (by omega), h_b, Fin.append_right]
    · have hpre : preEquiv D (.inr x, b) = .inr (x, b) := rfl
      dsimp only [appendCode, cosetCode, boolAppCode, sumCode, cx1]
      rw [hpre]
      dsimp only
      rw [hRL, Fin.append_right, h1R, Fin.append_right, padTo, dif_pos (by omega), h_b, Fin.append_right]

lemma zmod_sub_val {M : ℕ} [NeZero M] (a b : ZMod M) :
    (a - b).val = (M + a.val - b.val) % M := by
  have hM : 0 < M := NeZero.pos M
  have ha : a.val < M := ZMod.val_lt a
  have hb : b.val < M := ZMod.val_lt b
  have hle : b.val ≤ M + a.val := by omega
  have h_eq : a - b = (((M + a.val - b.val) % M : ℕ) : ZMod M) := by
    rw [ZMod.natCast_mod]
    push_cast [hle]
    simp
  rw [h_eq, ZMod.val_natCast, Nat.mod_mod]

lemma mackeyMidCode_bit (D : FieldData) (m : MackeyMid D) (k : ℕ) (hk : k < 12 * D.labW) :
    mackeyMidCode D m ⟨k, by omega⟩ =
      (let v : Fin 12 → ℕ := ![
        (bbasLab D m.1.1.2.2.2 m.2.1).val, (bbasLab D m.1.1.1 m.2.2).val,
        birrFields D m.1.1.1 0, birrFields D m.1.1.1 1, birrFields D m.1.1.1 2,
        birrFields D m.1.1.2.1 0, birrFields D m.1.1.2.1 1, birrFields D m.1.1.2.1 2,
        if m.1.1.2.2.1 then 1 else 0,
        birrFields D m.1.1.2.2.2 0, birrFields D m.1.1.2.2.2 1, birrFields D m.1.1.2.2.2 2]
       v ⟨k / D.labW, Nat.div_lt_of_lt_mul (by omega)⟩).testBit (k % D.labW) := by
  have hL : 0 < D.labW := Nat.clog_pos (by norm_num) (by have hq := D.one_lt_q; have := Nat.mul_le_mul hq hq; rw [sq]; omega)
  dsimp only [mackeyMidCode, appendCode, mackeyMidEmb, inCodeA]
  by_cases h2 : k < 2 * D.labW
  · have heq : (⟨k, by omega⟩ : Fin (2 * D.labW + 10 * D.labW)) = Fin.castAdd (10 * D.labW) ⟨k, h2⟩ := rfl
    rw [heq, Fin.append_left, packNat_eval]
    by_cases hk1 : k < D.labW
    · have hdiv0 : k / D.labW = 0 := Nat.div_eq_of_lt hk1
      have hf2 : (⟨k / D.labW, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) = ⟨0, by decide⟩ := Fin.ext hdiv0
      have hf12 : (⟨k / D.labW, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 12) = ⟨0, by decide⟩ := Fin.ext hdiv0
      rw [hf2, hf12]; rfl
    · have hdiv1 : k / D.labW = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hf2 : (⟨k / D.labW, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) = ⟨1, by decide⟩ := Fin.ext hdiv1
      have hf12 : (⟨k / D.labW, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 12) = ⟨1, by decide⟩ := Fin.ext hdiv1
      rw [hf2, hf12]; rfl
  · have hge : 2 * D.labW ≤ k := by omega
    have hlt10 : k - 2 * D.labW < 10 * D.labW := by omega
    have heq : (⟨k, by omega⟩ : Fin (2 * D.labW + 10 * D.labW)) = Fin.natAdd (2 * D.labW) ⟨k - 2 * D.labW, hlt10⟩ := by
      ext; simp [hge]
    rw [heq, Fin.append_right, packNat_eval]
    have hm_add : k = (k - 2 * D.labW) + 2 * D.labW := by omega
    have hdiv_add : k / D.labW = (k - 2 * D.labW) / D.labW + 2 := by
      conv_lhs => rw [hm_add]
      exact Nat.add_mul_div_right _ _ hL
    have hm_rel : (k - 2 * D.labW) % D.labW = k % D.labW := by
      conv_rhs => rw [hm_add, Nat.add_mul_mod_self_right]
    simp only [hm_rel]
    have hshift : ∀ f : Fin 10,
        (![birrFields D m.1.1.1 0, birrFields D m.1.1.1 1, birrFields D m.1.1.1 2,
            birrFields D m.1.1.2.1 0, birrFields D m.1.1.2.1 1, birrFields D m.1.1.2.1 2,
            if m.1.1.2.2.1 then 1 else 0,
            birrFields D m.1.1.2.2.2 0, birrFields D m.1.1.2.2.2 1, birrFields D m.1.1.2.2.2 2] f).testBit (k % D.labW) =
          (![(bbasLab D m.1.1.2.2.2 m.2.1).val, (bbasLab D m.1.1.1 m.2.2).val,
            birrFields D m.1.1.1 0, birrFields D m.1.1.1 1, birrFields D m.1.1.1 2,
            birrFields D m.1.1.2.1 0, birrFields D m.1.1.2.1 1, birrFields D m.1.1.2.1 2,
            if m.1.1.2.2.1 then 1 else 0,
            birrFields D m.1.1.2.2.2 0, birrFields D m.1.1.2.2.2 1, birrFields D m.1.1.2.2.2 2]
            ⟨f.val + 2, by omega⟩).testBit (k % D.labW) := fun f => by
      fin_cases f <;> rfl
    rw [hshift ⟨(k - 2 * D.labW) / D.labW, Nat.div_lt_of_lt_mul (by omega)⟩]
    congr 2
    ext
    exact hdiv_add.symm

lemma tagCode_zero_bit (D : FieldData) (j : Fin ((D.r + 1) * D.labW)) :
    D.tagCode (.inl 0) j = false := by
  have hL : 0 < D.labW := Nat.clog_pos (by norm_num) (by have hq := D.one_lt_q; have := Nat.mul_le_mul hq hq; rw [sq]; omega)
  dsimp only [FieldData.tagCode]
  rw [packNat_eval]
  split_ifs <;> simp [digit_zero_eq]

lemma tagCode_inr_bit (D : FieldData) (η : D.Lab) (j : Fin ((D.r + 1) * D.labW)) :
    D.tagCode (.inr η) j =
      if j.val < D.labW then decide (j.val = 0)
      else if j.val < 2 * D.labW then η.val.testBit (j.val - D.labW)
      else false := by
  have hL : 0 < D.labW := Nat.clog_pos (by norm_num) (by have hq := D.one_lt_q; have := Nat.mul_le_mul hq hq; rw [sq]; omega)
  dsimp only [FieldData.tagCode]
  rw [packNat_eval]
  by_cases h1 : j.val < D.labW
  · have hd : j.val / D.labW = 0 := Nat.div_eq_of_lt h1
    have hm : j.val % D.labW = j.val := Nat.mod_eq_of_lt h1
    simp [h1, hd, hm, testBit_one_eq_decide]
  · by_cases h2 : j.val < 2 * D.labW
    · have hd : j.val / D.labW = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : j.val % D.labW = j.val - D.labW := by
        have : j.val = (j.val - D.labW) + 1 * D.labW := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp [h1, h2, hd, hm]
    · have hd : 2 ≤ j.val / D.labW := (Nat.le_div_iff_mul_le hL).mpr (by omega)
      have h0 : j.val / D.labW ≠ 0 := by omega
      have h1' : j.val / D.labW ≠ 1 := by omega
      simp [h1, h2, h0, h1']

lemma bOutCode_bit (D : FieldData) (b : D.BOutLabel) (f : Fin 5) (i : ℕ) (hi : i < D.labW) :
    D.bOutCode b ⟨f.val * D.labW + i, by
      calc f.val * D.labW + i < f.val * D.labW + D.labW := Nat.add_lt_add_left hi _
        _ = (f.val + 1) * D.labW := by ring
        _ ≤ 5 * D.labW := Nat.mul_le_mul_right _ f.isLt⟩ =
      (match b with
       | ⟨.inl (α, β), _, _⟩ => (![0, α.val, β.val, 0, 0] f).testBit i
       | ⟨.inr γ, P, R⟩ => (![1, γ.val, 0, (show D.Lab from P).val, (show D.Lab from R).val] f).testBit i) := by
  have hL : 0 < D.labW := Nat.clog_pos (by norm_num) (by have hq := D.one_lt_q; have := Nat.mul_le_mul hq hq; rw [sq]; omega)
  have hdiv : (f.val * D.labW + i) / D.labW = f.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hi, zero_add]
  have hmod : (f.val * D.labW + i) % D.labW = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rcases b with ⟨⟨α, β⟩ | γ, P, R⟩ <;> dsimp only [FieldData.bOutCode] <;> rw [packNat_eval] <;>
    simp [hdiv, hmod]

lemma postOpsF_eval_mackeyMid (D : FieldData) {N : ℕ} (hN : 12 * D.labW ≤ N)
    (s : D.BOutLabel ⊕ (Option D.Lab × D.BOutLabel)) :
    ofInf (evalOps (postOpsF (List.range N) ((D.r + 1) * D.labW) (D.q - 1)
      (2 ^ D.labW - (D.q - 1)) D.labW)
      (toInf (padTo (postW ((D.r + 1) * D.labW) D.labW) (sumCode (cx0 D) (cy1 D) s)))) =
      padTo (postW ((D.r + 1) * D.labW) D.labW) (mackeyMidCode D (postPerm D s)) := by
  let L := D.labW
  let T := (D.r + 1) * L
  let M := D.q - 1
  let K := 2 ^ L - M
  let W := postW T L
  have hq : 2 ≤ D.q := D.one_lt_q
  have hM1 : 1 ≤ M := by omega
  have hML : 2 * M < 2 ^ L := by
    have hp : D.q ^ 2 ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) _
    have hq_eq : D.q = M + 1 := by dsimp [M]; omega
    have h2m : 2 * M < D.q ^ 2 := by
      rw [hq_eq, sq]
      have : 1 ≤ M := hM1
      have : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by ring
      omega
    omega
  have hL1 : 1 ≤ L := by
    have : 4 ≤ D.q ^ 2 := by
      have := Nat.mul_le_mul hq hq; simpa [sq] using this
    exact Nat.clog_pos (by norm_num) (by omega)
  have hT : 2 * L ≤ T := by
    have hr : 1 ≤ D.r := D.hr
    dsimp [T]
    exact Nat.mul_le_mul_right L (by omega)
  have : NeZero (D.q - 1) := ⟨by omega⟩
  let b : D.BOutLabel := match s with | .inl b => b | .inr (_, b) => b
  let ω : Bool := match s with | .inl _ => false | .inr _ => true
  let isSome : Bool := match s with | .inr (some _, _) => true | _ => false
  let vEta : ℕ := match s with | .inr (some η, _) => η.val | _ => 0
  let isInr : Bool := match b.1 with | .inl _ => false | .inr _ => true
  let v1 : ℕ := match b.1 with | .inl (α, _) => α.val | .inr γ => γ.val
  let v2 : ℕ := match b.1 with | .inl (_, β) => β.val | .inr _ => 0
  let v3 : ℕ := match b with | ⟨.inl _, _, _⟩ => 0 | ⟨.inr _, P, _⟩ => (show D.Lab from P).val
  let v4 : ℕ := match b with | ⟨.inl _, _, _⟩ => 0 | ⟨.inr _, _, R⟩ => (show D.Lab from R).val
  have hb_props : v1 < M ∧ v2 < M ∧ v3 < M ∧ (isInr = false → v3 = 0 ∧ v4 = 0) := by
    rcases b with ⟨⟨α, β⟩ | γ, P, R⟩ <;> dsimp [isInr, v1, v2, v3, v4]
    · exact ⟨ZMod.val_lt _, ZMod.val_lt _, hM1, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨ZMod.val_lt _, hM1, ZMod.val_lt _, fun h => absurd h (by decide)⟩
  have hvEta : vEta < M := by
    rcases s with b0 | ⟨_ | η, b0⟩ <;> dsimp [vEta]
    · exact hM1
    · exact hM1
    · exact ZMod.val_lt _
  have hdom : (ω = false → isSome = false) ∧ (isSome = false → vEta = 0) ∧
      (isInr = false → v3 = 0 ∧ v4 = 0) := by
    refine ⟨?_, ?_, hb_props.2.2.2⟩
    · rcases s with b0 | ⟨_ | η, b0⟩ <;> simp [ω, isSome]
    · rcases s with b0 | ⟨_ | η, b0⟩ <;> simp [isSome, vEta]
  let sin := toInf (padTo W (sumCode (cx0 D) (cy1 D) s))
  have h_le_W : 1 + T + 5 * L ≤ W := by
    dsimp only [W, postW, postScrStart, postOutStart]
    have := le_max_left (1 + T + 5 * L) (12 * L)
    omega
  have hsin_0 : sin 0 = ω := by
    have hkw : 0 < W := lt_of_lt_of_le (by omega) h_le_W
    have hks : 0 < 1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW) := by
      dsimp only [T, L] at *; omega
    have h0L : (⟨0, hks⟩ : Fin (1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW))) =
        Fin.castAdd _ ⟨0, by omega⟩ := rfl
    rcases s with b0 | ⟨_ | η, b0⟩ <;>
      simp [sin, toInf, padTo, dif_pos hkw, sumCode, h0L, Fin.append_left, ω]
  have hsin_hi : ∀ k, postInW T L ≤ k → sin k = false := by
    intro k hk
    have hpi : postInW T L = 1 + T + 5 * L := rfl
    by_cases hkw : k < W
    · have hnot : ¬ k < 1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW) := by
        dsimp only [T, L] at *; omega
      simp only [sin, toInf, padTo, dif_pos hkw, dif_neg hnot]
    · simp only [sin, toInf, padTo, dif_neg hkw]
  have hsin_tag : ∀ k, 1 ≤ k → k < 1 + T →
      sin k = if isSome then (if k - 1 < L then decide (k - 1 = 0)
        else if k - 1 < 2 * L then vEta.testBit (k - 1 - L) else false) else false := by
    intro k hk1 hk2
    have hkw : k < W := lt_of_lt_of_le (by omega) h_le_W
    have hTL_eq : (D.r + 1) * D.labW + 5 * D.labW = T + 5 * L := rfl
    have hks' : k < 1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW) := by omega
    have hlt' : k - 1 < (D.r + 1) * D.labW + 5 * D.labW := by omega
    have h1R' : (⟨k, hks'⟩ : Fin (1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW))) =
        Fin.natAdd 1 ⟨k - 1, by omega⟩ := by ext; simp [hk1]
    have hL : (⟨k - 1, hlt'⟩ : Fin ((D.r + 1) * D.labW + 5 * D.labW)) =
        Fin.castAdd (5 * D.labW) ⟨k - 1, by dsimp [T, L] at *; omega⟩ := rfl
    rcases s with b0 | ⟨_ | η, b0⟩
    · simp only [sin, toInf, padTo, dif_pos hkw, dif_pos hks', sumCode]
      rw [h1R', Fin.append_right, padTo, dif_pos hlt']
      dsimp only [cx0, appendCode]
      rw [hL, Fin.append_left, tagCode_zero_bit]
      simp [isSome]
    · simp only [sin, toInf, padTo, dif_pos hkw, dif_pos hks', sumCode]
      rw [h1R', Fin.append_right, padTo, dif_pos hlt']
      dsimp only [cy1, appendCode, FieldData.xEmb]
      rw [hL, Fin.append_left, tagCode_zero_bit]
      simp [isSome]
    · simp only [sin, toInf, padTo, dif_pos hkw, dif_pos hks', sumCode]
      rw [h1R', Fin.append_right, padTo, dif_pos hlt']
      dsimp only [cy1, appendCode, FieldData.xEmb]
      rw [hL, Fin.append_left, tagCode_inr_bit]
      rfl
  have hsin_b : ∀ k (_hk1 : 1 + T ≤ k) (hk2 : k < 1 + T + 5 * L),
      sin k = D.bOutCode b ⟨k - (1 + T), by dsimp only [L] at hk2; omega⟩ := by
    intro k hk1 hk2
    have hTL_eq : (D.r + 1) * D.labW + 5 * D.labW = T + 5 * L := rfl
    have hL_eq : D.labW = L := rfl
    have hT_eq : (D.r + 1) * D.labW = T := rfl
    have hkw : k < W := lt_of_lt_of_le hk2 h_le_W
    have hks' : k < 1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW) := by omega
    have hlt' : k - 1 < (D.r + 1) * D.labW + 5 * D.labW := by omega
    have h1R' : (⟨k, hks'⟩ : Fin (1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW))) =
        Fin.natAdd 1 ⟨k - 1, by omega⟩ := by ext; simp [(by omega : 1 ≤ k)]
    have hR : (⟨k - 1, hlt'⟩ : Fin ((D.r + 1) * D.labW + 5 * D.labW)) =
        Fin.natAdd ((D.r + 1) * D.labW) ⟨k - (1 + T), by omega⟩ := by
      ext; dsimp; omega
    rcases s with b0 | ⟨c0, b0⟩
    · simp only [sin, toInf, padTo, dif_pos hkw, dif_pos hks', sumCode]
      rw [h1R', Fin.append_right, padTo, dif_pos hlt']
      dsimp only [cx0, appendCode]
      rw [hR, Fin.append_right]
    · simp only [sin, toInf, padTo, dif_pos hkw, dif_pos hks', sumCode]
      rw [h1R', Fin.append_right, padTo, dif_pos hlt']
      dsimp only [cy1, appendCode]
      rw [hR, Fin.append_right]
  have hsin_1 : sin 1 = isSome := by
    rw [hsin_tag 1 le_rfl (by omega)]
    cases isSome <;> simp [show (0 : ℕ) < L by omega]
  have hsin_pad1 : ∀ k, 2 ≤ k → k < 1 + L → sin k = false := by
    intro k hk1 hk2
    rw [hsin_tag k (by omega) (by omega)]
    cases isSome <;> simp [show k - 1 < L by omega, show k - 1 ≠ 0 by omega]
  have hsin_eta : ∀ i < L, sin (1 + L + i) = vEta.testBit i := by
    intro i hi
    rw [hsin_tag (1 + L + i) (by omega) (by omega)]
    cases hss : isSome
    · simp [hdom.2.1 hss]
    · simp [show ¬ 1 + L + i - 1 < L by omega, show 1 + L + i - 1 < 2 * L by omega,
        show 1 + L + i - 1 - L = i by omega]
  have hsin_pad2 : ∀ k, 1 + 2 * L ≤ k → k < 1 + T → sin k = false := by
    intro k hk1 hk2
    rw [hsin_tag k (by omega) hk2]
    cases isSome <;> simp [show ¬ k - 1 < L by omega, show ¬ k - 1 < 2 * L by omega]
  have hsin_b_field : ∀ f : Fin 5, ∀ i < L,
      sin (1 + T + f.val * L + i) =
        (match f with
         | ⟨0, _⟩ => if isInr then 1 else 0
         | ⟨1, _⟩ => v1
         | ⟨2, _⟩ => v2
         | ⟨3, _⟩ => v3
         | ⟨4, _⟩ => v4).testBit i := by
    intro f i hi
    have hlt_b : f.val * L + i < 5 * L := by
      calc f.val * L + i < f.val * L + L := Nat.add_lt_add_left hi _
        _ = (f.val + 1) * L := by ring
        _ ≤ 5 * L := Nat.mul_le_mul_right _ f.isLt
    rw [hsin_b _ (by omega) (by omega)]
    have hidx : 1 + T + f.val * L + i - (1 + T) = f.val * L + i := by omega
    simp_rw [hidx]
    rw [bOutCode_bit D b f i hi]
    rcases b with ⟨⟨α, β⟩ | γ, P, R⟩ <;> dsimp [isInr, v1, v2, v3, v4] <;> fin_cases f <;> simp
  have hev := postOpsF_eval hN hL1 hT hM1 hML rfl ω isSome isInr v1 v2 v3 v4 vEta
    hb_props.1 hb_props.2.1 hb_props.2.2.1 hvEta hdom sin hsin_0 hsin_1 hsin_pad1 hsin_eta
    hsin_pad2 (fun i hi => by simpa using hsin_b_field ⟨0, by decide⟩ i hi)
    (fun i hi => by simpa using hsin_b_field ⟨1, by decide⟩ i hi)
    (fun i hi => by simpa using hsin_b_field ⟨2, by decide⟩ i hi)
    (fun i hi => by simpa using hsin_b_field ⟨3, by decide⟩ i hi)
    (fun i hi => by simpa using hsin_b_field ⟨4, by decide⟩ i hi) hsin_hi
  ext ⟨k, hk⟩
  simp only [ofInf, padTo]
  dsimp only [W, L, T, M, K] at hev ⊢
  rw [hev k]
  by_cases h12 : k < 12 * D.labW
  · have h12' : k < 2 * D.labW + 10 * D.labW := by omega
    rw [dif_pos h12, dif_pos h12', mackeyMidCode_bit D (postPerm D s) k h12]
    congr 1
    have hf : ∀ f : Fin 12,
        postOutVals (D.q - 1) ω isSome isInr v1 v2 v3 v4 vEta f =
          (![(bbasLab D (postPerm D s).1.1.2.2.2 (postPerm D s).2.1).val,
            (bbasLab D (postPerm D s).1.1.1 (postPerm D s).2.2).val,
            birrFields D (postPerm D s).1.1.1 0, birrFields D (postPerm D s).1.1.1 1,
            birrFields D (postPerm D s).1.1.1 2, birrFields D (postPerm D s).1.1.2.1 0,
            birrFields D (postPerm D s).1.1.2.1 1, birrFields D (postPerm D s).1.1.2.1 2,
            if (postPerm D s).1.1.2.2.1 then 1 else 0,
            birrFields D (postPerm D s).1.1.2.2.2 0, birrFields D (postPerm D s).1.1.2.2.2 1,
            birrFields D (postPerm D s).1.1.2.2.2 2] : Fin 12 → ℕ) f := by
      intro f
      fin_cases f
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, ω, isSome, vEta, isInr, v1, v2, v3]
        · exact (ZMod.val_add β η).symm
        · let PL : D.Lab := P
          exact (by rw [ZMod.val_add, zmod_sub_val, Nat.mod_add_mod] :
            (D.q - 1 + γ.val - PL.val + η.val) % (D.q - 1) = ((γ - PL) + η).val)
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, v4]
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, isInr]
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, v1]
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, v2]
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, ω, isInr]
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, ω, isInr, v1, v2, v3]
        · exact (zmod_sub_val γ (P : D.Lab)).symm
        · exact (zmod_sub_val γ (P : D.Lab)).symm
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, ω, isInr, v1, v2, v3]
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, ω]
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, ω, isSome]
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, ω, isInr, isSome, v1, v2, v3]
        · exact (zmod_sub_val γ (P : D.Lab)).symm
        · exact (ZMod.val_add β α).symm
        · let PL : D.Lab := P
          exact (by
            have hP : PL.val < D.q - 1 := ZMod.val_lt _
            have hγ : γ.val < D.q - 1 := ZMod.val_lt _
            rw [sub_add_cancel, show D.q - 1 + γ.val - PL.val + PL.val = D.q - 1 + γ.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hγ] :
            (D.q - 1 + γ.val - PL.val + PL.val) % (D.q - 1) = (γ - PL + PL).val)
      · rcases s with ⟨⟨⟨α, β⟩ | γ, P, R⟩⟩ | ⟨_ | η, ⟨⟨α, β⟩ | γ, P, R⟩⟩ <;>
          simp [postOutVals, postPerm, ab0, birrFields, bbasLab, b, ω, isInr, isSome, v1, v2, v3]
    exact hf ⟨k / D.labW, Nat.div_lt_of_lt_mul (by omega)⟩
  · have h12' : ¬ k < 2 * D.labW + 10 * D.labW := by omega
    rw [dif_neg h12, dif_neg h12']

/-! ### Section 4: `Automatic.Poly` builders and combinator assembly -/

section PolyTimeBuilders

open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma bits_length_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [natBits_length_le_iff]
  exact lt_of_le_of_lt h (natBits_length_le_iff.mp le_rfl)

lemma poly_natAdd_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x + b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair ha hb)

lemma poly_natSub_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x - b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair ha hb)

lemma poly_natMul_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x * b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair ha hb)

lemma poly_boolAnd_comp {α : Type} [Automatic.Coding α] {a b : α → Bool}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x && b x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair ha hb)

lemma poly_boolNot_comp {α : Type} [Automatic.Coding α] {a : α → Bool}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => !a x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not ha

lemma poly_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x ++ b x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair ha hb)

lemma poly_cons_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    {a : α → β} {b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x :: b x) :=
  Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair ha hb)

lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

lemma poly_natBodd : Automatic.Poly Nat.bodd := ⟨PolyProgram.natOdd⟩

lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

lemma poly_natDiv : Automatic.Poly (fun p : ℕ × ℕ => p.1 / p.2) := ⟨PolyProgram.natDiv⟩

lemma poly_natDiv_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x / b x) := by
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩
  exact ⟨((Pa.fanout Pb).comp PolyProgram.natDiv).congr _ (fun _ => rfl)⟩

lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

def decodeBits (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) :=
    poly_natAdd_comp
      (poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst)
      (Automatic.Poly.ite Automatic.Poly.snd (Automatic.Poly.const 1) (Automatic.Poly.const 0))
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  rcases poly_listReverse (α := Bool) with ⟨Prev⟩
  rcases (Automatic.Poly.const (0 : ℕ) : Automatic.Poly fun _ : List Bool => (0 : ℕ)) with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool}
    (hbs : Automatic.Poly bs) : Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit, decodeBits]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      simp only [decodeBits, Nat.bits_append_bit n b hne, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change 2 * decodeBits n.bits + (if b then 1 else 0) = Nat.bit b n
      rw [ih]; cases b <;> simp [Nat.bit]

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

lemma poly_prodList : Automatic.Poly prodList := by
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases (Automatic.Poly.nat_mul : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2)) with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  rcases (Automatic.Poly.identity : Automatic.Poly (fun as : List ℕ => as)) with ⟨Pid⟩
  rcases (Automatic.Poly.const (1 : ℕ) : Automatic.Poly (fun _ : List ℕ => (1 : ℕ))) with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ}
    (has : Automatic.Poly as) : Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ acc, (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

lemma poly_binEndAfter_pair :
    Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  have hp1 : Automatic.Poly (fun p : List Bool × ℕ => p.1) := Automatic.Poly.fst
  have hp2 : Automatic.Poly (fun p : List Bool × ℕ => p.2) := Automatic.Poly.snd
  have hidx : Automatic.Poly (fun p : List Bool × ℕ => List.range p.1.length) :=
    poly_list_indices_comp hp1
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && !Nat.bodd x.2 && !x.1.1[x.2]?.getD false) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd)))
      (poly_boolNot_comp
        (Automatic.Poly.list_getD_comp false
          (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
  exact Automatic.Poly.list_head_comp 0 (Automatic.Poly.list_filter hpred hidx)

lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

lemma poly_parseBinFrom_pair :
    Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  have hp1 : Automatic.Poly (fun p : List Bool × ℕ => p.1) := Automatic.Poly.fst
  have hp2 : Automatic.Poly (fun p : List Bool × ℕ => p.2) := Automatic.Poly.snd
  have hidx : Automatic.Poly (fun p : List Bool × ℕ => List.range p.1.length) :=
    poly_list_indices_comp hp1
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && decide (x.2 < binEndAfter x.1.1 x.1.2) && Nat.bodd x.2) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (Automatic.Poly.nat_lt_comp Automatic.Poly.snd
          (poly_binEndAfter_comp
            (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst)
            (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))))
      (poly_natBodd_comp Automatic.Poly.snd)
  have hget : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ => x.1.1[x.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false
      (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd
  exact poly_decodeBits_comp (Automatic.Poly.list_map hget (Automatic.Poly.list_filter hpred hidx))

lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have him : i - pre.length < 2 * m.bits.length := by omega
      have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0
def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0
def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)
def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))
def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

lemma poly_pRaw : Automatic.Poly pRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity (Automatic.Poly.const 0)
lemma poly_pEndRaw : Automatic.Poly pEndRaw :=
  poly_binEndAfter_comp Automatic.Poly.identity (Automatic.Poly.const 0)
lemma poly_rRaw : Automatic.Poly rRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity
    (poly_natAdd_comp poly_pEndRaw (Automatic.Poly.const 2))
lemma poly_qRaw : Automatic.Poly qRaw := by
  unfold qRaw
  have hfilt : Automatic.Poly (fun xs : List Bool =>
      (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  exact poly_prodList_comp (Automatic.Poly.list_map (Automatic.Poly.comp poly_pRaw Automatic.Poly.fst) hfilt)
lemma poly_labWRaw : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma encData_length_ge_p_bits (D : FieldData) : D.p.bits.length ≤ D.encData.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  rw [hsuf, List.length_append, List.length_append, encBin_length]
  omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) : pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw; rw [qRaw_encData]
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q * D.q := Nat.mul_le_mul hq hq
  have hle : D.labW ≤ (D.q * D.q - 1).bits.length := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide), sq]
    have hlt := natBits_length_le_iff.mp (le_refl (D.q * D.q - 1).bits.length)
    omega
  have hge : (D.q * D.q - 1).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
    change D.q ^ 2 ≤ 2 ^ D.labW at hp
    rw [sq] at hp
    omega
  omega

def fuelVec (xs : List Bool) : List ℕ :=
  (true :: true :: xs).flatMap (fun _ =>
    (true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ =>
        (true :: true :: xs).flatMap (fun _ =>
          (List.range 64).flatMap (fun _ => List.range 64)))))

def fuelIdx (xs : List Bool) : List ℕ :=
  List.range (fuelVec xs).length

def fuelTake (fuel : List ℕ) (n : ℕ) : List ℕ :=
  fuel.filter (fun i => decide (i < n))

def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool :=
  ((fuelTake fuel n).map (fun _ => true)) ++ [false]

def pow2Fuel (fuel : List ℕ) (n : ℕ) : ℕ :=
  ((fuelTake fuel n).map (fun _ => false)).foldl (fun acc _ => 2 * acc) 1

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then
    encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else
    encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

lemma poly_comp_fst {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    {f : α → γ} (hf : Automatic.Poly f) : Automatic.Poly (fun x : α × β => f x.1) :=
  Automatic.Poly.comp hf Automatic.Poly.fst

lemma poly_fuelIdx : Automatic.Poly fuelIdx := by
  unfold fuelIdx fuelVec
  have hxs : Automatic.Poly (fun xs : List Bool => true :: true :: xs) :=
    poly_cons_comp (Automatic.Poly.const true)
      (poly_cons_comp (Automatic.Poly.const true) Automatic.Poly.identity)
  have h64 : Automatic.Poly (fun _ : List Bool => List.range 64) := Automatic.Poly.const (List.range 64)
  have h1 : Automatic.Poly (fun _ : List Bool => (List.range 64).flatMap (fun _ => List.range 64)) :=
    Automatic.Poly.list_flatMap (poly_comp_fst h64) h64
  have h2 : Automatic.Poly (fun xs : List Bool => (true :: true :: xs).flatMap (fun _ =>
      (List.range 64).flatMap (fun _ => List.range 64))) :=
    Automatic.Poly.list_flatMap (poly_comp_fst h1) hxs
  have h3 : Automatic.Poly (fun xs : List Bool => (true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ => (List.range 64).flatMap (fun _ => List.range 64)))) :=
    Automatic.Poly.list_flatMap (poly_comp_fst h2) hxs
  have h4 : Automatic.Poly (fun xs : List Bool => (true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ => (true :: true :: xs).flatMap (fun _ =>
        (List.range 64).flatMap (fun _ => List.range 64))))) :=
    Automatic.Poly.list_flatMap (poly_comp_fst h3) hxs
  have h5 : Automatic.Poly (fun xs : List Bool => (true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ => (true :: true :: xs).flatMap (fun _ =>
        (true :: true :: xs).flatMap (fun _ => (List.range 64).flatMap (fun _ => List.range 64)))))) :=
    Automatic.Poly.list_flatMap (poly_comp_fst h4) hxs
  exact poly_list_indices_comp h5

lemma poly_fuelTake : Automatic.Poly (fun p : List ℕ × ℕ => fuelTake p.1 p.2) := by
  unfold fuelTake
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
    Automatic.Poly.fst

lemma poly_fuelTake_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => fuelTake (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_fuelTake with ⟨Pr⟩
  exact ⟨((Pf.fanout Pn).comp Pr).congr _ (fun _ => rfl)⟩

lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel
  exact poly_append_comp
    (Automatic.Poly.list_map (Automatic.Poly.const true) poly_fuelTake)
    (Automatic.Poly.const [false])

lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_encNatFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pn).comp Pe).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel : Automatic.Poly (fun p : List ℕ × ℕ => pow2Fuel p.1 p.2) := by
  have hop : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1) :=
    poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst
  have hfold : Automatic.Poly (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) := by
    rcases hop with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop false 1 fun acc a => ?_⟩
    have hle : (2 * acc).bits.length ≤ acc.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have h := natBits_length_le_iff.mp (le_refl acc.bits.length)
      omega
    exact hle.trans (by change _ ≤ acc.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  have hf1 : Automatic.Poly (fun p : List ℕ × ℕ => (fuelTake p.1 p.2).map (fun _ => false)) :=
    Automatic.Poly.list_map (Automatic.Poly.const false) poly_fuelTake
  have h1 : Automatic.Poly (fun _ : List ℕ × ℕ => (1 : ℕ)) := Automatic.Poly.const 1
  rcases hf1 with ⟨Pf⟩; rcases h1 with ⟨P1⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Pf.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => pow2Fuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_pow2Fuel with ⟨Pp⟩
  exact ⟨((Pf.fanout Pn).comp Pp).congr _ (fun _ => rfl)⟩

lemma poly_encRawInstrFuel :
    Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel
  have hF : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hg1 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have he1 := poly_encNatFuel_comp hF hg1
  have he21 := poly_encNatFuel_comp hF hg21
  have he22 := poly_encNatFuel_comp hF hg22
  have h12 := poly_append_comp he1 he21
  exact Automatic.Poly.ite_prop
    (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (poly_append_comp h12 he22) h12

lemma poly_encRawLayerFuel :
    Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel
  have hF : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hgs : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2) := Automatic.Poly.snd
  have hlen : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.length) :=
    Automatic.Poly.comp Automatic.Poly.list_length hgs
  have hmap : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.flatMap (encRawInstrFuel p.1)) :=
    Automatic.Poly.list_flatMap
      (Automatic.Poly.comp poly_encRawInstrFuel
        (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
      hgs
  exact poly_append_comp (poly_encNatFuel_comp hF hlen) hmap

lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ}
    {gs : α → List (ℕ × ℕ × ℕ)} (hf : Automatic.Poly fuel) (hgs : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) := by
  rcases hf with ⟨Pf⟩; rcases hgs with ⟨Pgs⟩; rcases poly_encRawLayerFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pgs).comp Pe).congr _ (fun _ => rfl)⟩

lemma flatMap_const_length {α β : Type} (xs : List α) (c : List β) :
    (xs.flatMap (fun _ => c)).length = xs.length * c.length := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma fuelVec_length (xs : List Bool) :
    (fuelVec xs).length = 4096 * (xs.length + 2) ^ 4 := by
  unfold fuelVec
  simp only [flatMap_const_length, List.length_range, List.length_cons]
  ring

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) :
    encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel fuelTake encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by
    apply List.ext_getElem <;> simp
  rw [hrep]

lemma pow2Fuel_eq {F n : ℕ} (hn : n ≤ F) :
    pow2Fuel (List.range F) n = 2 ^ n := by
  unfold pow2Fuel fuelTake
  rw [filter_range_lt_eq hn]
  have h : ∀ acc, ((List.range n).map (fun _ => false)).foldl (fun a _ => 2 * a) acc = acc * 2 ^ n := by
    intro acc
    induction n generalizing acc with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih (by omega), pow_succ]
      ring
  simpa using h 1

def toRawInstr {n : ℕ} : Instr n → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F)]
  | s i =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F)]
  | t i =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F)]
  | x i =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq h4,
      encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]
  rw [encNatFuel_eq hc, List.flatMap_map]
  congr 1
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g,
      ih (by simp at hc; omega)]

def rawCcx3 : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0), (2, 2, 0),
   (4, 0, 2), (2, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0),
   (2, 2, 0), (4, 0, 2), (2, 2, 0), (0, 2, 0), (2, 1, 0), (4, 0, 1),
   (2, 0, 0), (1, 1, 0), (1, 1, 0), (1, 1, 0), (2, 1, 0), (4, 0, 1)]

def rawCcx (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  rawCcx3.map (fun g =>
    (g.1,
     if g.2.1 = 0 then a else if g.2.1 = 1 then b else c,
     if g.1 = 4 then (if g.2.2 = 0 then a else if g.2.2 = 1 then b else c) else 0))

lemma poly_rawCcx_pair :
    Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawCcx p.1 p.2.1 p.2.2) := by
  unfold rawCcx
  have ha : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst
  have hb : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hc : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hg1 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hs1 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 0)) ha
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 1)) hb hc)
  have hs2 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 0)) ha
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 1)) hb hc))
    (Automatic.Poly.const 0)
  exact Automatic.Poly.list_map
    (Automatic.Poly.pair hg1 (Automatic.Poly.pair hs1 hs2))
    (Automatic.Poly.const rawCcx3)

lemma poly_rawCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => rawCcx (a x) (b x) (c x)) := by
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩
  rcases poly_rawCcx_pair with ⟨Pr⟩
  exact ⟨((Pa.fanout (Pb.fanout Pc)).comp Pr).congr _ (fun _ => rfl)⟩

def rawExpandOp (op : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  if op.1 = 0 then [(3, op.2.1, 0)]
  else if op.1 = 1 then [(4, op.2.1, op.2.2.1)]
  else if op.1 = 2 then rawCcx op.2.1 op.2.2.1 op.2.2.2
  else []

def rawCompileOps (ops : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  ops.flatMap rawExpandOp

lemma poly_rawExpandOp :
    Automatic.Poly rawExpandOp := by
  unfold rawExpandOp
  have h0 : Automatic.Poly (fun op : ℕ × ℕ × ℕ × ℕ => op.1) := Automatic.Poly.fst
  have h1 : Automatic.Poly (fun op : ℕ × ℕ × ℕ × ℕ => op.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have h2 : Automatic.Poly (fun op : ℕ × ℕ × ℕ × ℕ => op.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h3 : Automatic.Poly (fun op : ℕ × ℕ × ℕ × ℕ => op.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hb0 := poly_cons_comp
    (Automatic.Poly.pair (Automatic.Poly.const 3) (Automatic.Poly.pair h1 (Automatic.Poly.const 0)))
    (Automatic.Poly.const [])
  have hb1 := poly_cons_comp
    (Automatic.Poly.pair (Automatic.Poly.const 4) (Automatic.Poly.pair h1 h2))
    (Automatic.Poly.const [])
  have hb2 := poly_rawCcx_comp h1 h2 h3
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 0)) hb0
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 1)) hb1
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 2)) hb2
        (Automatic.Poly.const [])))

lemma poly_rawCompileOps :
    Automatic.Poly rawCompileOps := by
  unfold rawCompileOps
  exact Automatic.Poly.list_flatMap
    (Automatic.Poly.comp poly_rawExpandOp Automatic.Poly.snd)
    Automatic.Poly.identity

lemma poly_rawCompileOps_comp {α : Type} [Automatic.Coding α]
    {ops : α → List (ℕ × ℕ × ℕ × ℕ)} (hops : Automatic.Poly ops) :
    Automatic.Poly (fun x => rawCompileOps (ops x)) := by
  rcases hops with ⟨Po⟩; rcases poly_rawCompileOps with ⟨Pc⟩
  exact ⟨(Po.comp Pc).congr _ (fun _ => rfl)⟩

lemma expandOp_toRawInstr {W : ℕ} (op : Op) (hv : ValidOp W op) :
    (expandOp W op).map toRawInstr = rawExpandOp op := by
  by_cases h0 : op.1 = 0
  · have hlt : op.2.1 < W := by simpa [ValidOp, h0] using hv
    rw [expandOp, if_pos h0, dif_pos hlt, rawExpandOp, if_pos h0]
    simp [toRawInstr]
  · by_cases h1 : op.1 = 1
    · have hct : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1 := by simpa [ValidOp, h0, h1] using hv
      rw [expandOp, if_neg h0, if_pos h1, dif_pos hct, rawExpandOp, if_neg h0, if_pos h1]
      simp [toRawInstr]
    · by_cases h2 : op.1 = 2
      · have habc : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
            op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2 := by
          simpa [ValidOp, h0, h1, h2] using hv
        rw [expandOp, if_neg h0, if_neg h1, if_pos h2, dif_pos habc,
          rawExpandOp, if_neg h0, if_neg h1, if_pos h2]
        simp [mapCirc, ccx3, ccx3Mid, tdg, mapInstr, toRawInstr, wire3, rawCcx, rawCcx3]
        repeat' first | exact rfl | constructor
      · simp [expandOp, h0, h1, h2, rawExpandOp]

lemma compileOps_toRawInstr {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    (compileOps W ops).map toRawInstr = rawCompileOps ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    change (expandOp W op ++ compileOps W ops).map toRawInstr =
      rawExpandOp op ++ rawCompileOps ops
    rw [List.map_append, expandOp_toRawInstr op (hv op (by simp)),
      ih fun x hx => hv x (by simp [hx])]

lemma poly_comp2 {α A B R : Type}
    [Automatic.Coding α] [Automatic.Coding A] [Automatic.Coding B] [Automatic.Coding R]
    {f : A → B → R} (hf : Automatic.Poly fun p : A × B => f p.1 p.2)
    {a : α → A} {b : α → B} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => f (a x) (b x)) := by
  rcases hf with ⟨Pf⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩
  exact ⟨((Pa.fanout Pb).comp Pf).congr _ (fun _ => rfl)⟩

lemma poly_comp3 {α A B C R : Type}
    [Automatic.Coding α] [Automatic.Coding A] [Automatic.Coding B] [Automatic.Coding C] [Automatic.Coding R]
    {f : A → B → C → R} (hf : Automatic.Poly fun p : A × B × C => f p.1 p.2.1 p.2.2)
    {a : α → A} {b : α → B} {c : α → C}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => f (a x) (b x) (c x)) := by
  rcases hf with ⟨Pf⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩
  exact ⟨((Pa.fanout (Pb.fanout Pc)).comp Pf).congr _ (fun _ => rfl)⟩

lemma poly_comp4 {α A B C D R : Type}
    [Automatic.Coding α] [Automatic.Coding A] [Automatic.Coding B]
    [Automatic.Coding C] [Automatic.Coding D] [Automatic.Coding R]
    {f : A → B → C → D → R} (hf : Automatic.Poly fun p : A × B × C × D => f p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a : α → A} {b : α → B} {c : α → C} {d : α → D}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) (hd : Automatic.Poly d) :
    Automatic.Poly (fun x => f (a x) (b x) (c x) (d x)) := by
  rcases hf with ⟨Pf⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩; rcases hd with ⟨Pd⟩
  exact ⟨((Pa.fanout (Pb.fanout (Pc.fanout Pd))).comp Pf).congr _ (fun _ => rfl)⟩

lemma poly_comp5 {α A B C D E R : Type}
    [Automatic.Coding α] [Automatic.Coding A] [Automatic.Coding B]
    [Automatic.Coding C] [Automatic.Coding D] [Automatic.Coding E] [Automatic.Coding R]
    {f : A → B → C → D → E → R}
    (hf : Automatic.Poly fun p : A × B × C × D × E => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a : α → A} {b : α → B} {c : α → C} {d : α → D} {e : α → E}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c)
    (hd : Automatic.Poly d) (he : Automatic.Poly e) :
    Automatic.Poly (fun x => f (a x) (b x) (c x) (d x) (e x)) := by
  rcases hf with ⟨Pf⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩
  rcases hd with ⟨Pd⟩; rcases he with ⟨Pe⟩
  exact ⟨((Pa.fanout (Pb.fanout (Pc.fanout (Pd.fanout Pe)))).comp Pf).congr _ (fun _ => rfl)⟩

lemma poly_comp6 {α A B C D E F R : Type}
    [Automatic.Coding α] [Automatic.Coding A] [Automatic.Coding B] [Automatic.Coding C]
    [Automatic.Coding D] [Automatic.Coding E] [Automatic.Coding F] [Automatic.Coding R]
    {fn : A → B → C → D → E → F → R}
    (hf : Automatic.Poly fun p : A × B × C × D × E × F => fn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    {a : α → A} {b : α → B} {c : α → C} {d : α → D} {e : α → E} {f : α → F}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c)
    (hd : Automatic.Poly d) (he : Automatic.Poly e) (hf' : Automatic.Poly f) :
    Automatic.Poly (fun x => fn (a x) (b x) (c x) (d x) (e x) (f x)) := by
  rcases hf with ⟨Pf⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩
  rcases hd with ⟨Pd⟩; rcases he with ⟨Pe⟩; rcases hf' with ⟨Pff⟩
  exact ⟨((Pa.fanout (Pb.fanout (Pc.fanout (Pd.fanout (Pe.fanout Pff))))).comp Pf).congr _ (fun _ => rfl)⟩

lemma poly_comp7 {α A B C D E F G R : Type}
    [Automatic.Coding α] [Automatic.Coding A] [Automatic.Coding B] [Automatic.Coding C]
    [Automatic.Coding D] [Automatic.Coding E] [Automatic.Coding F] [Automatic.Coding G] [Automatic.Coding R]
    {fn : A → B → C → D → E → F → G → R}
    (hf : Automatic.Poly fun p : A × B × C × D × E × F × G =>
      fn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
    {a : α → A} {b : α → B} {c : α → C} {d : α → D} {e : α → E} {f : α → F} {g : α → G}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c)
    (hd : Automatic.Poly d) (he : Automatic.Poly e) (hf' : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => fn (a x) (b x) (c x) (d x) (e x) (f x) (g x)) := by
  rcases hf with ⟨Pf⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩
  rcases hd with ⟨Pd⟩; rcases he with ⟨Pe⟩; rcases hf' with ⟨Pff⟩; rcases hg with ⟨Pg⟩
  exact ⟨((Pa.fanout (Pb.fanout (Pc.fanout (Pd.fanout (Pe.fanout (Pff.fanout Pg)))))).comp Pf).congr _ (fun _ => rfl)⟩

lemma poly_comp8 {α A B C D E F G H R : Type}
    [Automatic.Coding α] [Automatic.Coding A] [Automatic.Coding B] [Automatic.Coding C]
    [Automatic.Coding D] [Automatic.Coding E] [Automatic.Coding F] [Automatic.Coding G]
    [Automatic.Coding H] [Automatic.Coding R]
    {fn : A → B → C → D → E → F → G → H → R}
    (hf : Automatic.Poly fun p : A × B × C × D × E × F × G × H =>
      fn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
    {a : α → A} {b : α → B} {c : α → C} {d : α → D}
    {e : α → E} {f : α → F} {g : α → G} {h : α → H}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) (hd : Automatic.Poly d)
    (he : Automatic.Poly e) (hf' : Automatic.Poly f) (hg : Automatic.Poly g) (hh : Automatic.Poly h) :
    Automatic.Poly (fun x => fn (a x) (b x) (c x) (d x) (e x) (f x) (g x) (h x)) := by
  rcases hf with ⟨Pf⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩
  rcases hd with ⟨Pd⟩; rcases he with ⟨Pe⟩; rcases hf' with ⟨Pff⟩; rcases hg with ⟨Pg⟩; rcases hh with ⟨Ph⟩
  exact ⟨((Pa.fanout (Pb.fanout (Pc.fanout (Pd.fanout (Pe.fanout (Pff.fanout (Pg.fanout Ph))))))).comp Pf).congr _ (fun _ => rfl)⟩

lemma poly_natMax_pair : Automatic.Poly (fun p : ℕ × ℕ => max p.1 p.2) := by
  have h : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext p; exact @Nat.max_def p.1 p.2
  rw [h]
  exact Automatic.Poly.ite_prop
    (Automatic.Poly.nat_le_comp Automatic.Poly.fst Automatic.Poly.snd)
    Automatic.Poly.snd Automatic.Poly.fst

lemma poly_natMax_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => max (a x) (b x)) := poly_comp2 poly_natMax_pair ha hb

lemma poly_rangeFuel_pair : Automatic.Poly (fun p : List ℕ × ℕ => rangeFuel p.1 p.2) :=
  poly_fuelTake

lemma poly_rangeFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => rangeFuel (fuel x) (n x)) := poly_comp2 poly_rangeFuel_pair hf hn

lemma poly_opX_comp {α : Type} [Automatic.Coding α] {a : α → ℕ}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => opX (a x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 0)
    (Automatic.Poly.pair ha (Automatic.Poly.pair (Automatic.Poly.const 0) (Automatic.Poly.const 0)))

lemma poly_opCnot_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => opCnot (a x) (b x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 1)
    (Automatic.Poly.pair ha (Automatic.Poly.pair hb (Automatic.Poly.const 0)))

lemma poly_opCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => opCcx (a x) (b x) (c x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 2) (Automatic.Poly.pair ha (Automatic.Poly.pair hb hc))

lemma poly_postOutStart_pair :
    Automatic.Poly (fun p : ℕ × ℕ => postOutStart p.1 p.2) :=
  poly_natMax_comp
    (poly_natAdd_comp (poly_natAdd_comp (Automatic.Poly.const 1) Automatic.Poly.fst)
      (poly_natMul_comp (Automatic.Poly.const 5) Automatic.Poly.snd))
    (poly_natMul_comp (Automatic.Poly.const 12) Automatic.Poly.snd)

lemma poly_postOutStart_comp {α : Type} [Automatic.Coding α] {T L : α → ℕ}
    (hT : Automatic.Poly T) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => postOutStart (T x) (L x)) := poly_comp2 poly_postOutStart_pair hT hL

lemma poly_postScrStart_pair :
    Automatic.Poly (fun p : ℕ × ℕ => postScrStart p.1 p.2) :=
  poly_natAdd_comp poly_postOutStart_pair (poly_natMul_comp (Automatic.Poly.const 12) Automatic.Poly.snd)

lemma poly_postScrStart_comp {α : Type} [Automatic.Coding α] {T L : α → ℕ}
    (hT : Automatic.Poly T) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => postScrStart (T x) (L x)) := poly_comp2 poly_postScrStart_pair hT hL

lemma poly_postW_pair :
    Automatic.Poly (fun p : ℕ × ℕ => postW p.1 p.2) :=
  poly_natAdd_comp
    (poly_natAdd_comp poly_postScrStart_pair (poly_natMul_comp (Automatic.Poly.const 14) Automatic.Poly.snd))
    (Automatic.Poly.const 4)

lemma poly_postW_comp {α : Type} [Automatic.Coding α] {T L : α → ℕ}
    (hT : Automatic.Poly T) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => postW (T x) (L x)) := poly_comp2 poly_postW_pair hT hL

lemma poly_cnotCopyOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => cnotCopyOps p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold cnotCopyOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hs : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  exact Automatic.Poly.list_map
    (poly_opCnot_comp
      (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_cnotCopyOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hs : Automatic.Poly src)
    (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => cnotCopyOps (fuel x) (src x) (dst x) (len x)) :=
  poly_comp4 poly_cnotCopyOps_pair hf hs hd hl

lemma poly_ctrlCopyOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      ctrlCopyOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold ctrlCopyOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hc : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hs : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  exact Automatic.Poly.list_map
    (poly_opCcx_comp
      (poly_comp_fst hc)
      (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_ctrlCopyOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl)
    (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  poly_comp5 poly_ctrlCopyOps_pair hf hc hs hd hl

lemma poly_ctrlCopyInvOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => ctrlCopyInvOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold ctrlCopyInvOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hc : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hs : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hx := poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const [])
  exact poly_append_comp (poly_append_comp hx (poly_ctrlCopyOps_comp hf hc hs hd hl)) hx

lemma poly_ctrlCopyInvOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl)
    (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyInvOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  poly_comp5 poly_ctrlCopyInvOps_pair hf hc hs hd hl

lemma poly_andFlagOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      andFlagOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold andFlagOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have h1 : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have h2 : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hfl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hs : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))))
  have hl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))))
  have hccx := poly_cons_comp (poly_opCcx_comp h1 h2 hfl) (Automatic.Poly.const [])
  exact poly_append_comp (poly_append_comp hccx (poly_ctrlCopyOps_comp hf hfl hs hd hl)) hccx

lemma poly_andFlagOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {c1 c2 flag src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (h1 : Automatic.Poly c1) (h2 : Automatic.Poly c2)
    (hfl : Automatic.Poly flag) (hs : Automatic.Poly src)
    (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => andFlagOps (fuel x) (c1 x) (c2 x) (flag x) (src x) (dst x) (len x)) :=
  poly_comp7 poly_andFlagOps_pair hf h1 h2 hfl hs hd hl

lemma poly_andNotFlagOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      andNotFlagOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold andNotFlagOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have h1 : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have h2 : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hfl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hs : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))))
  have hl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))))
  have hx := poly_opX_comp h2
  have htri := poly_cons_comp hx (poly_cons_comp (poly_opCcx_comp h1 h2 hfl) (poly_cons_comp hx (Automatic.Poly.const [])))
  exact poly_append_comp (poly_append_comp htri (poly_ctrlCopyOps_comp hf hfl hs hd hl)) htri

lemma poly_andNotFlagOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {c1 c2 flag src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (h1 : Automatic.Poly c1) (h2 : Automatic.Poly c2)
    (hfl : Automatic.Poly flag) (hs : Automatic.Poly src)
    (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => andNotFlagOps (fuel x) (c1 x) (c2 x) (flag x) (src x) (dst x) (len x)) :=
  poly_comp7 poly_andNotFlagOps_pair hf h1 h2 hfl hs hd hl

lemma poly_swapRangeOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => swapRangeOps p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold swapRangeOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have ha : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hb : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hai := poly_natAdd_comp (Automatic.Poly.comp ha Automatic.Poly.fst) Automatic.Poly.snd
  have hbi := poly_natAdd_comp (Automatic.Poly.comp hb Automatic.Poly.fst) Automatic.Poly.snd
  have hc1 := poly_opCnot_comp hai hbi
  have hc2 := poly_opCnot_comp hbi hai
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp hc1 (poly_cons_comp hc2 (poly_cons_comp hc1 (Automatic.Poly.const []))))
    (poly_rangeFuel_comp hf hl)

lemma poly_swapRangeOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {a b len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a)
    (hb : Automatic.Poly b) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => swapRangeOps (fuel x) (a x) (b x) (len x)) :=
  poly_comp4 poly_swapRangeOps_pair hf ha hb hl

lemma poly_initConstOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => initConstOps p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold initConstOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hv : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hfilt : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ =>
      (rangeFuel p.1 p.2.2.2).filter (fun i => p.2.2.1.bits[i]?.getD false)) :=
    Automatic.Poly.list_filter
      (Automatic.Poly.list_getD_comp false
        (poly_natBits_comp (poly_comp_fst hv)) Automatic.Poly.snd)
      (poly_rangeFuel_comp hf hl)
  exact Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    hfilt

lemma poly_initConstOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {dst val len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst)
    (hv : Automatic.Poly val) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => initConstOps (fuel x) (dst x) (val x) (len x)) :=
  poly_comp4 poly_initConstOps_pair hf hd hv hl

lemma poly_flipRangeOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ => flipRangeOps p.1 p.2.1 p.2.2) := by
  unfold flipRangeOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ => p.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd
  exact Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_flipRangeOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => flipRangeOps (fuel x) (dst x) (len x)) :=
  poly_comp3 poly_flipRangeOps_pair hf hd hl

lemma poly_rippleAddOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      rippleAddOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold rippleAddOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have ha : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hb : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hc : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hl : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hai := poly_natAdd_comp (Automatic.Poly.comp ha Automatic.Poly.fst) Automatic.Poly.snd
  have hbi := poly_natAdd_comp (Automatic.Poly.comp hb Automatic.Poly.fst) Automatic.Poly.snd
  have hdi := poly_natAdd_comp (Automatic.Poly.comp hd Automatic.Poly.fst) Automatic.Poly.snd
  have hci := poly_natAdd_comp (Automatic.Poly.comp hc Automatic.Poly.fst) Automatic.Poly.snd
  have hci1 := poly_natAdd_comp hci (Automatic.Poly.const 1)
  have hbody := poly_cons_comp (poly_opCnot_comp hai hdi)
    (poly_cons_comp (poly_opCnot_comp hbi hdi)
      (poly_cons_comp (poly_opCcx_comp hai hbi hci1)
        (poly_cons_comp (poly_opCcx_comp hdi hci hci1)
          (poly_cons_comp (poly_opCnot_comp hci hdi) (Automatic.Poly.const [])))))
  exact Automatic.Poly.list_flatMap hbody (poly_rangeFuel_comp hf hl)

lemma poly_rippleAddOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {a b d c len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b)
    (hd : Automatic.Poly d) (hc : Automatic.Poly c) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => rippleAddOps (fuel x) (a x) (b x) (d x) (c x) (len x)) :=
  poly_comp6 poly_rippleAddOps_pair hf ha hb hd hc hl

lemma poly_modReduceComp_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      modReduceComp p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold modReduceComp
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hs : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hscr : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hK : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  exact poly_append_comp
    (poly_initConstOps_comp hf hscr hK hL)
    (poly_rippleAddOps_comp hf hs hscr
      (poly_natAdd_comp hscr hL)
      (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL))
      hL)

lemma poly_modReduceComp_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {sOff scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hs : Automatic.Poly sOff) (hscr : Automatic.Poly scr)
    (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modReduceComp (fuel x) (sOff x) (scr x) (K x) (L x)) :=
  poly_comp5 poly_modReduceComp_pair hf hs hscr hK hL

lemma poly_modReduceCopy_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      modReduceCopy p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold modReduceCopy
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hx : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hs : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hscr : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hctrl := poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)
  exact poly_append_comp
    (poly_ctrlCopyOps_comp hf hctrl (poly_natAdd_comp hscr hL) hx hL)
    (poly_ctrlCopyInvOps_comp hf hctrl hs hx hL)

lemma poly_modReduceCopy_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {xDst sOff scr L : α → ℕ}
    (hf : Automatic.Poly fuel) (hx : Automatic.Poly xDst) (hs : Automatic.Poly sOff)
    (hscr : Automatic.Poly scr) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modReduceCopy (fuel x) (xDst x) (sOff x) (scr x) (L x)) :=
  poly_comp5 poly_modReduceCopy_pair hf hx hs hscr hL

lemma poly_modReduceOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      modReduceOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold modReduceOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hx : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hs : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hscr : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hK : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hc := poly_modReduceComp_comp hf hs hscr hK hL
  exact poly_append_comp (poly_append_comp hc (poly_modReduceCopy_comp hf hx hs hscr hL))
    (poly_listReverse_comp hc)

lemma poly_modReduceOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {xDst sOff scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hx : Automatic.Poly xDst) (hs : Automatic.Poly sOff)
    (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modReduceOps (fuel x) (xDst x) (sOff x) (scr x) (K x) (L x)) :=
  poly_comp6 poly_modReduceOps_pair hf hx hs hscr hK hL

lemma poly_modAddOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      modAddOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold modAddOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have ha : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hb : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hscr : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hK : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))))
  have hc := poly_rippleAddOps_comp hf ha hb hscr (poly_natAdd_comp hscr hL) hL
  have hr := poly_modReduceOps_comp hf hd hscr
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) (Automatic.Poly.const 1))
    hK hL
  exact poly_append_comp (poly_append_comp hc hr) (poly_listReverse_comp hc)

lemma poly_modAddOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr)
    (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modAddOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) :=
  poly_comp7 poly_modAddOps_pair hf ha hb hd hscr hK hL

lemma poly_modSubComp_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      modSubComp p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold modSubComp
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have ha : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hb : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hscr : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hM : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hs1 := poly_natAdd_comp hscr hL
  have hs2 := poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)
  have hs31 := poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) (Automatic.Poly.const 1)
  have hs41 := poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1)
  have hs51 := poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 5) hL)) (Automatic.Poly.const 1)
  exact poly_append_comp
    (poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp (poly_initConstOps_comp hf hscr hM hL)
            (poly_rippleAddOps_comp hf hscr ha hs1 hs2 hL))
          (poly_cnotCopyOps_comp hf hb hs31 hL))
        (poly_flipRangeOps_comp hf hs31 hL))
      (poly_cons_comp (poly_opX_comp hs51) (Automatic.Poly.const [])))
    (poly_rippleAddOps_comp hf hs1 hs31 hs41 hs51 hL)

lemma poly_modSubComp_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {aOff bOff scr M L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hscr : Automatic.Poly scr) (hM : Automatic.Poly M) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modSubComp (fuel x) (aOff x) (bOff x) (scr x) (M x) (L x)) :=
  poly_comp6 poly_modSubComp_pair hf ha hb hscr hM hL

lemma poly_modSubOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      modSubOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  unfold modSubOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have ha : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hb : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hd : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hscr : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))
  have hM : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))))
  have hK : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
          (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd
          (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)))))
  have hc := poly_modSubComp_comp hf ha hb hscr hM hL
  have hs41 := poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1)
  have hs62 := poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 6) hL)) (Automatic.Poly.const 2)
  exact poly_append_comp (poly_append_comp hc (poly_modReduceOps_comp hf hd hs41 hs62 hK hL))
    (poly_listReverse_comp hc)

lemma poly_modSubOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {aOff bOff dst scr M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr)
    (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modSubOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (M x) (K x) (L x)) :=
  poly_comp8 poly_modSubOps_pair hf ha hb hd hscr hM hK hL

lemma poly_postAb0Ops_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      postAb0Ops p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold postAb0Ops
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hT : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hM : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hK : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hinB := poly_natAdd_comp (Automatic.Poly.const 1) hT
  have hscr := poly_postScrStart_comp hT hL
  have hm := poly_modSubOps_comp hf
    (poly_natAdd_comp hinB hL)
    (poly_natAdd_comp hinB (poly_natMul_comp (Automatic.Poly.const 3) hL))
    (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL))
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 5) hL)) (Automatic.Poly.const 1))
    hM hK hL
  exact poly_append_comp
    (poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp hm
            (poly_ctrlCopyOps_comp hf hinB (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) hscr hL))
          (poly_ctrlCopyInvOps_comp hf hinB (poly_natAdd_comp hinB (poly_natMul_comp (Automatic.Poly.const 2) hL)) hscr hL))
        (poly_listReverse_comp hm))
      (poly_ctrlCopyOps_comp hf hinB (poly_natAdd_comp hinB (poly_natMul_comp (Automatic.Poly.const 3) hL))
        (poly_natAdd_comp hscr hL) hL))
    (poly_ctrlCopyInvOps_comp hf hinB (poly_natAdd_comp hinB hL) (poly_natAdd_comp hscr hL) hL)

lemma poly_postAb0Ops_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {T M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hT : Automatic.Poly T) (hM : Automatic.Poly M)
    (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => postAb0Ops (fuel x) (T x) (M x) (K x) (L x)) :=
  poly_comp5 poly_postAb0Ops_pair hf hT hM hK hL

lemma poly_postScratchOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      postScratchOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold postScratchOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hT : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hM : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hK : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hscr := poly_postScrStart_comp hT hL
  have hs51 := poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 5) hL)) (Automatic.Poly.const 1)
  exact poly_append_comp
    (poly_append_comp
      (poly_postAb0Ops_comp hf hT hM hK hL)
      (poly_modAddOps_comp hf hscr (poly_natAdd_comp hscr hL)
        (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) hs51 hK hL))
    (poly_modAddOps_comp hf hscr (poly_natAdd_comp (Automatic.Poly.const 1) hL)
      (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) hs51 hK hL)

lemma poly_postScratchOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {T M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hT : Automatic.Poly T) (hM : Automatic.Poly M)
    (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => postScratchOps (fuel x) (T x) (M x) (K x) (L x)) :=
  poly_comp5 poly_postScratchOps_pair hf hT hM hK hL

lemma poly_postPopOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ => postPopOps p.1 p.2.1 p.2.2) := by
  unfold postPopOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hT : Automatic.Poly (fun p : List ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ => p.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd
  have hinB := poly_natAdd_comp (Automatic.Poly.const 1) hT
  have hout := poly_postOutStart_comp hT hL
  have hscr := poly_postScrStart_comp hT hL
  have h0 : Automatic.Poly (fun _ : List ℕ × ℕ × ℕ => (0 : ℕ)) := Automatic.Poly.const 0
  have h1 : Automatic.Poly (fun _ : List ℕ × ℕ × ℕ => (1 : ℕ)) := Automatic.Poly.const 1
  have hmL (k : ℕ) {b : List ℕ × ℕ × ℕ → ℕ} (hb : Automatic.Poly b) :=
    poly_natAdd_comp hb (poly_natMul_comp (Automatic.Poly.const k) hL)
  have h3L := poly_natMul_comp (Automatic.Poly.const 3) hL
  have hs5 := hmL 5 hscr
  have hc1 := poly_cnotCopyOps_comp hf (hmL 4 hinB) (poly_natAdd_comp hout hL) hL
  have hc2 := poly_cnotCopyOps_comp hf hinB (hmL 2 hout) h3L
  have hc3 := poly_cons_comp (poly_opCnot_comp h0 (hmL 8 hout)) (Automatic.Poly.const [])
  have hc4 := poly_ctrlCopyInvOps_comp hf h0 hinB (hmL 5 hout) h3L
  have hc5 := poly_ctrlCopyOps_comp hf h0 hscr (hmL 6 hout) hL
  have hc6 := poly_ctrlCopyOps_comp hf h0 (poly_natAdd_comp hscr hL) (hmL 7 hout) hL
  have hc7 := poly_ctrlCopyInvOps_comp hf h0 (hmL 3 hinB) hout hL
  have hc8 := poly_ctrlCopyInvOps_comp hf h0 hinB (hmL 9 hout) h3L
  have hc9 := poly_andNotFlagOps_comp hf h0 h1 hs5 hscr (hmL 10 hout) hL
  have hc10 := poly_andNotFlagOps_comp hf h0 h1 hs5 (poly_natAdd_comp hscr hL) (hmL 11 hout) hL
  have hc11 := poly_andFlagOps_comp hf h0 h1 hs5 (hmL 3 hscr) hout hL
  have hc12 := poly_cons_comp (poly_opCcx_comp h0 h1 (hmL 9 hout)) (Automatic.Poly.const [])
  have hc13 := poly_andFlagOps_comp hf h0 h1 hs5 (hmL 2 hscr) (hmL 10 hout) hL
  exact poly_append_comp
    (poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp
            (poly_append_comp
              (poly_append_comp
                (poly_append_comp
                  (poly_append_comp
                    (poly_append_comp
                      (poly_append_comp (poly_append_comp hc1 hc2) hc3) hc4)
                    hc5)
                  hc6)
                hc7)
              hc8)
            hc9)
          hc10)
        hc11)
      hc12)
    hc13

lemma poly_postPopOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {T L : α → ℕ}
    (hf : Automatic.Poly fuel) (hT : Automatic.Poly T) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => postPopOps (fuel x) (T x) (L x)) :=
  poly_comp3 poly_postPopOps_pair hf hT hL

lemma poly_postPhaseAOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      postPhaseAOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold postPhaseAOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hT : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hM : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hK : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hs := poly_postScratchOps_comp hf hT hM hK hL
  exact poly_append_comp (poly_append_comp hs (poly_postPopOps_comp hf hT hL))
    (poly_listReverse_comp hs)

lemma poly_postPhaseAOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {T M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hT : Automatic.Poly T) (hM : Automatic.Poly M)
    (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => postPhaseAOps (fuel x) (T x) (M x) (K x) (L x)) :=
  poly_comp5 poly_postPhaseAOps_pair hf hT hM hK hL

lemma poly_postUncompOps_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      postUncompOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold postUncompOps
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hT : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hM : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hK : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hinB := poly_natAdd_comp (Automatic.Poly.const 1) hT
  have hout := poly_postOutStart_comp hT hL
  have hscr := poly_postScrStart_comp hT hL
  have h1 : Automatic.Poly (fun _ : List ℕ × ℕ × ℕ × ℕ × ℕ => (1 : ℕ)) := Automatic.Poly.const 1
  have h0 : Automatic.Poly (fun _ : List ℕ × ℕ × ℕ × ℕ × ℕ => (0 : ℕ)) := Automatic.Poly.const 0
  have hmL (k : ℕ) {b : List ℕ × ℕ × ℕ × ℕ × ℕ → ℕ} (hb : Automatic.Poly b) :=
    poly_natAdd_comp hb (poly_natMul_comp (Automatic.Poly.const k) hL)
  have h3L := poly_natMul_comp (Automatic.Poly.const 3) hL
  have hs4 := hmL 4 hscr
  have hs5 := hmL 5 hscr
  have hs51 := poly_natAdd_comp hs5 h1
  have hm := poly_modSubOps_comp hf hout (hmL 6 hout) hs4 hs51 hM hK hL
  have u2 := poly_ctrlCopyOps_comp hf h1 hs4 (poly_natAdd_comp h1 hL) hL
  have u4 := poly_cons_comp (poly_opCcx_comp (hmL 8 hout) (hmL 9 hout) h1) (Automatic.Poly.const [])
  have u5 := poly_cnotCopyOps_comp hf (hmL 2 hout) hinB h3L
  have u6 := poly_cnotCopyOps_comp hf (poly_natAdd_comp hout hL) (hmL 4 hinB) hL
  have u7 := poly_andNotFlagOps_comp hf (hmL 2 hout) (hmL 8 hout) hs5 hout (hmL 3 hinB) hL
  have u8 := poly_andFlagOps_comp hf (hmL 2 hout) (hmL 8 hout) hs5 (hmL 7 hout) (hmL 3 hinB) hL
  have u9 := poly_cons_comp (poly_opCnot_comp (hmL 8 hout) h0) (Automatic.Poly.const [])
  exact poly_append_comp
    (poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp
            (poly_append_comp
              (poly_append_comp (poly_append_comp hm u2) (poly_listReverse_comp hm)) u4)
            u5)
          u6)
        u7)
      u8)
    u9

lemma poly_postUncompOps_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {T M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hT : Automatic.Poly T) (hM : Automatic.Poly M)
    (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => postUncompOps (fuel x) (T x) (M x) (K x) (L x)) :=
  poly_comp5 poly_postUncompOps_pair hf hT hM hK hL

lemma poly_postOpsF_pair :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      postOpsF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold postOpsF
  have hf : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Automatic.Poly.fst
  have hT : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hM : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hK : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  have hL : Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd))
  exact poly_append_comp
    (poly_append_comp (poly_postPhaseAOps_comp hf hT hM hK hL) (poly_postUncompOps_comp hf hT hM hK hL))
    (poly_swapRangeOps_comp hf (Automatic.Poly.const 0) (poly_postOutStart_comp hT hL)
      (poly_natMul_comp (Automatic.Poly.const 12) hL))

lemma poly_postOpsF_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {T M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hT : Automatic.Poly T) (hM : Automatic.Poly M)
    (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => postOpsF (fuel x) (T x) (M x) (K x) (L x)) :=
  poly_comp5 poly_postOpsF_pair hf hT hM hK hL

def preBuilder (xs : List Bool) : List Bool :=
  let F := fuelIdx xs
  let W := (1 + (rRaw xs + 1) * labWRaw xs) + 5 * labWRaw xs
  encNatFuel F W ++ encRawLayerFuel F []

def branch0Builder (xs : List Bool) : List Bool :=
  let F := fuelIdx xs
  let W := (rRaw xs + 1) * labWRaw xs + 5 * labWRaw xs
  encNatFuel F W ++ encRawLayerFuel F []

def postBuilder (xs : List Bool) : List Bool :=
  let F := fuelIdx xs
  let L := labWRaw xs
  let T := (rRaw xs + 1) * L
  let M := qRaw xs - 1
  let K := pow2Fuel F L - M
  let W := postW T L
  encNatFuel F W ++
    encRawLayerFuel F (rawCompileOps (postOpsF (rangeFuel F (12 * L)) T M K L))

lemma poly_preBuilder : Automatic.Poly preBuilder := by
  unfold preBuilder
  have hF : Automatic.Poly fuelIdx := poly_fuelIdx
  have hL : Automatic.Poly labWRaw := poly_labWRaw
  have hT := poly_natMul_comp (poly_natAdd_comp poly_rRaw (Automatic.Poly.const 1)) hL
  have hW := poly_natAdd_comp (poly_natAdd_comp (Automatic.Poly.const 1) hT)
    (poly_natMul_comp (Automatic.Poly.const 5) hL)
  exact poly_append_comp (poly_encNatFuel_comp hF hW)
    (poly_encRawLayerFuel_comp hF (Automatic.Poly.const []))

lemma poly_branch0Builder : Automatic.Poly branch0Builder := by
  unfold branch0Builder
  have hF : Automatic.Poly fuelIdx := poly_fuelIdx
  have hL : Automatic.Poly labWRaw := poly_labWRaw
  have hT := poly_natMul_comp (poly_natAdd_comp poly_rRaw (Automatic.Poly.const 1)) hL
  have hW := poly_natAdd_comp hT (poly_natMul_comp (Automatic.Poly.const 5) hL)
  exact poly_append_comp (poly_encNatFuel_comp hF hW)
    (poly_encRawLayerFuel_comp hF (Automatic.Poly.const []))

lemma poly_postBuilder : Automatic.Poly postBuilder := by
  unfold postBuilder; dsimp only
  have hF : Automatic.Poly fuelIdx := poly_fuelIdx
  have hL : Automatic.Poly labWRaw := poly_labWRaw
  have hT : Automatic.Poly (fun xs => (rRaw xs + 1) * labWRaw xs) :=
    poly_natMul_comp (poly_natAdd_comp poly_rRaw (Automatic.Poly.const 1)) hL
  have hM : Automatic.Poly (fun xs => qRaw xs - 1) :=
    poly_natSub_comp poly_qRaw (Automatic.Poly.const 1)
  have hK : Automatic.Poly (fun xs => pow2Fuel (fuelIdx xs) (labWRaw xs) - (qRaw xs - 1)) :=
    poly_natSub_comp (poly_pow2Fuel_comp hF hL) hM
  have hW : Automatic.Poly (fun xs => postW ((rRaw xs + 1) * labWRaw xs) (labWRaw xs)) :=
    poly_postW_comp hT hL
  have hRange : Automatic.Poly (fun xs => rangeFuel (fuelIdx xs) (12 * labWRaw xs)) :=
    poly_rangeFuel_comp hF (poly_natMul_comp (Automatic.Poly.const 12) hL)
  have hOps := poly_postOpsF_comp hRange hT hM hK hL
  have hRaw := poly_rawCompileOps_comp hOps
  have hLayer := poly_encRawLayerFuel_comp hF hRaw
  have hEncW := poly_encNatFuel_comp hF hW
  exact poly_append_comp hEncW hLayer

lemma r_le_log2_q (D : FieldData) : D.r ≤ Nat.log 2 D.q := by
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hpow : 2 ^ D.r ≤ D.q := Nat.pow_le_pow_left hp2 D.r
  have hq0 : D.q ≠ 0 := by have := D.one_lt_q; omega
  rw [← Nat.log2_eq_log_two, Nat.le_log2 hq0]
  exact hpow

lemma labW_le_two_log2_q_add_two (D : FieldData) : D.labW ≤ 2 * Nat.log 2 D.q + 2 := by
  unfold FieldData.labW
  rw [Nat.clog_le_iff_le_pow (by decide)]
  have hq : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
  have hq2 : D.q ^ 2 < 2 ^ (2 * Nat.log 2 D.q + 2) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (Nat.log 2 D.q + 1) * 2 ^ (Nat.log 2 D.q + 1) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * Nat.log 2 D.q + 2) := by rw [← Nat.pow_add]; ring_nf
  exact le_of_lt hq2

lemma labW_le_two_encData_sq (D : FieldData) : D.labW ≤ 2 * D.encData.length ^ 2 := by
  have hp : D.p < 2 ^ D.p.bits.length := natBits_length_le_iff.mp le_rfl
  have hq : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < 2 ^ (D.p.bits.length * D.r)
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left hp (by have := D.hr; omega)
  have hq2 : D.q ^ 2 < 2 ^ (2 * D.p.bits.length * D.r) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (D.p.bits.length * D.r) * 2 ^ (D.p.bits.length * D.r) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * D.p.bits.length * D.r) := by rw [← Nat.pow_add]; ring_nf
  have hclog : D.labW ≤ 2 * D.p.bits.length * D.r := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact le_of_lt hq2
  have hp_len := encData_length_ge_p_bits D
  have hr_len := encData_length_ge_r D
  have hmul_len : D.p.bits.length * D.r ≤ D.encData.length * D.encData.length :=
    Nat.mul_le_mul hp_len hr_len
  calc D.labW ≤ 2 * D.p.bits.length * D.r := hclog
    _ = 2 * (D.p.bits.length * D.r) := Nat.mul_assoc 2 _ _
    _ ≤ 2 * (D.encData.length * D.encData.length) := Nat.mul_le_mul_left 2 hmul_len
    _ = 2 * D.encData.length ^ 2 := by rw [sq]

lemma mackey_fuel_sufficient (D : FieldData) (k : ℕ) :
    let F := (fuelVec (D.encData ++ encNat k)).length
    let L := D.labW
    let T := (D.r + 1) * L
    4 ≤ F ∧ postW T L ≤ F ∧
      (compileOps (postW T L) (postOpsF (List.range (12 * L)) T (D.q - 1) (2 ^ L - (D.q - 1)) L)).length ≤ F := by
  intro F L T
  have hF : F = 4096 * ((D.encData ++ encNat k).length + 2) ^ 4 := fuelVec_length _
  set N := (D.encData ++ encNat k).length
  have hN_ge : D.encData.length ≤ N := by simp [N]
  have hN4 : 4 ≤ N := by
    obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
    have h4 : 4 ≤ D.encData.length := by
      rw [hsuf, List.length_append, List.length_append, encBin_length, encBin_length]
      omega
    omega
  have hL : L ≤ 2 * (N + 2) ^ 2 := by
    have h1 := labW_le_two_encData_sq D
    have h2 : D.encData.length ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hr : D.r + 1 ≤ N + 2 := by
    have := encData_length_ge_r D
    omega
  have hT : T ≤ 2 * (N + 2) ^ 3 := by
    calc T = (D.r + 1) * L := rfl
      _ ≤ (N + 2) * (2 * (N + 2) ^ 2) := Nat.mul_le_mul hr hL
      _ = 2 * (N + 2) ^ 3 := by ring
  have hN6 : 6 ≤ N + 2 := by omega
  have hsq : 36 * (N + 2) ^ 2 ≤ (N + 2) ^ 4 := by
    have : 36 ≤ (N + 2) ^ 2 := by
      have := Nat.mul_le_mul hN6 hN6
      simpa [sq] using this
    calc 36 * (N + 2) ^ 2 ≤ (N + 2) ^ 2 * (N + 2) ^ 2 := Nat.mul_le_mul_right _ this
      _ = (N + 2) ^ 4 := by ring
  have hcb : 6 * (N + 2) ^ 3 ≤ (N + 2) ^ 4 := by
    calc 6 * (N + 2) ^ 3 ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ hN6
      _ = (N + 2) ^ 4 := by ring
  have hL_bnd : 31 * L ≤ 62 * (N + 2) ^ 2 := by omega
  have hN4_ge : 1 ≤ (N + 2) ^ 4 := Nat.one_le_pow 4 (N + 2) (by omega)
  have h2_3 : 2 * (N + 2) ^ 3 ≤ (N + 2) ^ 4 := by
    calc 2 * (N + 2) ^ 3 ≤ 6 * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (N + 2) ^ 4 := hcb
  have h76_2 : 76 * (N + 2) ^ 2 ≤ 3 * (N + 2) ^ 4 := by
    calc 76 * (N + 2) ^ 2 ≤ 108 * (N + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (36 * (N + 2) ^ 2) := by ring
      _ ≤ 3 * (N + 2) ^ 4 := Nat.mul_le_mul_left 3 hsq
  have hpostW : postW T L ≤ 4096 * (N + 2) ^ 4 := by
    have h := postW_eq T L
    have ho : postOutStart T L ≤ 1 + T + 12 * L := by
      unfold postOutStart; omega
    have hsc : postScrStart T L = postOutStart T L + 12 * L := rfl
    have h38 : 38 * L ≤ 76 * (N + 2) ^ 2 := by omega
    omega
  have hlen : (compileOps (postW T L)
      (postOpsF (List.range (12 * L)) T (D.q - 1) (2 ^ L - (D.q - 1)) L)).length ≤ 4096 * (N + 2) ^ 4 := by
    have hc := compileOps_length_le (postW T L)
      (postOpsF (List.range (12 * L)) T (D.q - 1) (2 ^ L - (D.q - 1)) L)
    have hp := postOpsF_length_le (N := 12 * L) (T := T) (M := D.q - 1) (K := 2 ^ L - (D.q - 1)) (L := L) le_rfl
    have h9720 : (compileOps (postW T L)
        (postOpsF (List.range (12 * L)) T (D.q - 1) (2 ^ L - (D.q - 1)) L)).length ≤ 9720 * L + 1776 := by
      omega
    have h9720_2 : 9720 * L ≤ 19440 * (N + 2) ^ 2 := by omega
    have h19440 : 19440 * (N + 2) ^ 2 ≤ 540 * (N + 2) ^ 4 := by
      calc 19440 * (N + 2) ^ 2 = 540 * (36 * (N + 2) ^ 2) := by ring
        _ ≤ 540 * (N + 2) ^ 4 := Nat.mul_le_mul_left 540 hsq
    omega
  rw [hF]
  refine ⟨by omega, hpostW, hlen⟩

lemma preBuilder_eq (D : FieldData) (k : ℕ) :
    preBuilder (D.encData ++ encNat k) =
      encNat ((1 + (D.r + 1) * D.labW) + 5 * D.labW) ++ encLayer ([] : List (Instr ((1 + (D.r + 1) * D.labW) + 5 * D.labW))) := by
  obtain ⟨h4, hW, _⟩ := mackey_fuel_sufficient D k
  have hle : (1 + (D.r + 1) * D.labW) + 5 * D.labW ≤ (fuelVec (D.encData ++ encNat k)).length := by
    have ho1 := postOut_ge_inW ((D.r + 1) * D.labW) D.labW
    have hsc : postScrStart ((D.r + 1) * D.labW) D.labW = postOutStart ((D.r + 1) * D.labW) D.labW + 12 * D.labW := rfl
    have hw := postW_eq ((D.r + 1) * D.labW) D.labW
    have hpi : postInW ((D.r + 1) * D.labW) D.labW = 1 + (D.r + 1) * D.labW + 5 * D.labW := rfl
    omega
  unfold preBuilder
  dsimp only
  rw [rRaw_encData, labWRaw_encData]
  rw [show fuelIdx (D.encData ++ encNat k) = List.range (fuelVec (D.encData ++ encNat k)).length from rfl]
  rw [encNatFuel_eq hle]
  have hnil : ([] : List (ℕ × ℕ × ℕ)) = ([] : List (Instr ((1 + (D.r + 1) * D.labW) + 5 * D.labW))).map toRawInstr := rfl
  rw [hnil, encRawLayerFuel_eq h4 hle _ (by simp)]

lemma branch0Builder_eq (D : FieldData) (k : ℕ) :
    branch0Builder (D.encData ++ encNat k) =
      encNat ((D.r + 1) * D.labW + 5 * D.labW) ++ encLayer ([] : List (Instr ((D.r + 1) * D.labW + 5 * D.labW))) := by
  obtain ⟨h4, hW, _⟩ := mackey_fuel_sufficient D k
  have hle : (D.r + 1) * D.labW + 5 * D.labW ≤ (fuelVec (D.encData ++ encNat k)).length := by
    have ho1 := postOut_ge_inW ((D.r + 1) * D.labW) D.labW
    have hsc : postScrStart ((D.r + 1) * D.labW) D.labW = postOutStart ((D.r + 1) * D.labW) D.labW + 12 * D.labW := rfl
    have hw := postW_eq ((D.r + 1) * D.labW) D.labW
    have hpi : postInW ((D.r + 1) * D.labW) D.labW = 1 + (D.r + 1) * D.labW + 5 * D.labW := rfl
    omega
  unfold branch0Builder
  dsimp only
  rw [rRaw_encData, labWRaw_encData]
  rw [show fuelIdx (D.encData ++ encNat k) = List.range (fuelVec (D.encData ++ encNat k)).length from rfl]
  rw [encNatFuel_eq hle]
  have hnil : ([] : List (ℕ × ℕ × ℕ)) = ([] : List (Instr ((D.r + 1) * D.labW + 5 * D.labW))).map toRawInstr := rfl
  rw [hnil, encRawLayerFuel_eq h4 hle _ (by simp)]

lemma postBuilder_eq (D : FieldData) (k : ℕ) :
    postBuilder (D.encData ++ encNat k) =
      encNat (postW ((D.r + 1) * D.labW) D.labW) ++
        encLayer (compileOps (postW ((D.r + 1) * D.labW) D.labW)
          (postOpsF (List.range (12 * D.labW)) ((D.r + 1) * D.labW) (D.q - 1) (2 ^ D.labW - (D.q - 1)) D.labW)) := by
  obtain ⟨h4, hW, hc⟩ := mackey_fuel_sufficient D k
  have h12L : 12 * D.labW ≤ (fuelVec (D.encData ++ encNat k)).length := by
    have ho2 := postOut_ge_12L ((D.r + 1) * D.labW) D.labW
    have hsc : postScrStart ((D.r + 1) * D.labW) D.labW = postOutStart ((D.r + 1) * D.labW) D.labW + 12 * D.labW := rfl
    have hw := postW_eq ((D.r + 1) * D.labW) D.labW
    omega
  have hL : D.labW ≤ (fuelVec (D.encData ++ encNat k)).length := by omega
  unfold postBuilder
  dsimp only
  rw [rRaw_encData, labWRaw_encData, qRaw_encData]
  rw [show fuelIdx (D.encData ++ encNat k) = List.range (fuelVec (D.encData ++ encNat k)).length from rfl]
  rw [pow2Fuel_eq hL, encNatFuel_eq hW, rangeFuel_eq_range h12L]
  have hv : ∀ op ∈ postOpsF (List.range (12 * D.labW)) ((D.r + 1) * D.labW) (D.q - 1)
      (2 ^ D.labW - (D.q - 1)) D.labW, ValidOp (postW ((D.r + 1) * D.labW) D.labW) op := by
    have hq : 2 ≤ D.q := D.one_lt_q
    have hL1 : 1 ≤ D.labW := by
      have : 4 ≤ D.q ^ 2 := by
        have := Nat.mul_le_mul hq hq; simpa [sq] using this
      exact Nat.clog_pos (by decide) (by omega)
    have hT : 2 * D.labW ≤ (D.r + 1) * D.labW :=
      Nat.mul_le_mul_right D.labW (by have := D.hr; omega)
    exact postOpsF_valid le_rfl hL1 hT
  rw [← compileOps_toRawInstr _ hv, encRawLayerFuel_eq h4 hW _ hc]

end PolyTimeBuilders

section Assembly

lemma permMat_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) :
    (permMat f).conjTranspose * permMat f = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.sum_eq_single (f a)]
    · simp
    · intro y _ hy; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg hab, Finset.sum_eq_zero]
    intro y _
    by_cases hya : y = f a
    · subst hya
      have hyb : f a ≠ f b := fun h => hab (hf h)
      simp [hyb]
    · simp [hya]

lemma frameMatRight_iso {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype B] [DecidableEq B] (U : Matrix Y X ℂ) (hU : U.conjTranspose * U = 1) :
    (frameMatRight (B := B) U).conjTranspose * frameMatRight (B := B) U = 1 := by
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frameMatRight, Matrix.of_apply, Matrix.one_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    have h1 : (∑ x : Y × B,
        star (if x.2 = b₁ then U x.1 x₁ else 0) * (if x.2 = b₁ then U x.1 x₂ else 0)) =
        ∑ y : Y, star (U y x₁) * U y x₂ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1]
    have hm := congrFun (congrFun hU x₁) x₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hm
  · have hzero : (∑ x : Y × B,
        star (if x.2 = b₁ then U x.1 x₁ else 0) * (if x.2 = b₂ then U x.1 x₂ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x.2 = b₁
      · subst hx; simp [hb]
      · simp [hx]
    rw [hzero, if_neg (fun h => hb (congrArg Prod.snd h))]

lemma sumMat_iso {X₀ Y₀ X₁ Y₁ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Y₀] [DecidableEq Y₀]
    [Fintype X₁] [DecidableEq X₁] [Fintype Y₁] [DecidableEq Y₁]
    (A : Matrix Y₀ X₀ ℂ) (B : Matrix Y₁ X₁ ℂ)
    (hA : A.conjTranspose * A = 1) (hB : B.conjTranspose * B = 1) :
    (sumMat A B).conjTranspose * sumMat A B = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, sumMat, Matrix.of_apply,
    Matrix.one_apply]
  rcases x₁ with x₁ | x₁ <;> rcases x₂ with x₂ | x₂
  · have hm := congrFun (congrFun hA x₁) x₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hm
  · simp
  · simp
  · have hm := congrFun (congrFun hB x₁) x₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hm

lemma coreU_iso (D : FieldData) : (coreU D).conjTranspose * coreU D = 1 := by
  unfold coreU
  have h1 : (phiLog D * phiFplus D).conjTranspose * (phiLog D * phiFplus D) = 1 :=
    isometry_mul (phiFplus_iso D) (phiLog_iso D)
  have h2 : ((phiFmult D).conjTranspose).conjTranspose * (phiFmult D).conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact (phiFmult_unitary D).2
  exact isometry_mul h1 h2

lemma hPre_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (cosetCode D) D.bOutCode)
      (fun D => sumCode (cx0 D) (cx1 D))
      (fun D => permMat (preEquiv D)) := by
  refine ⟨fun D _ => (1 + (D.r + 1) * D.labW) + 5 * D.labW,
    fun D _ => [], preBuilder, 4, polyTime_of_automatic_str poly_preBuilder,
    fun D _ k => preBuilder_eq D k,
    fun D _ k => by simp, fun D _ k => ?_⟩
  have hL : 0 < D.labW := Nat.clog_pos (by decide)
    (by have hq := D.one_lt_q; have := Nat.mul_le_mul hq hq; rw [sq]; omega)
  refine ⟨le_rfl, ?_, ?_⟩
  · dsimp only
    have heq : 1 + max ((D.r + 1) * D.labW + 5 * D.labW) ((D.r + 1) * D.labW + 5 * D.labW) =
        (1 + (D.r + 1) * D.labW) + 5 * D.labW := by omega
    rw [heq]
  · refine implements_of_act_ket_perm _ _ _ _ ((1 / 2 : ℝ) ^ k) (by positivity) fun s => ?_
    rw [circUnitary_nil]
    have h1 : (1 : Matrix (Qubits ((1 + (D.r + 1) * D.labW) + 5 * D.labW))
        (Qubits ((1 + (D.r + 1) * D.labW) + 5 * D.labW)) ℂ) = permMat id := by
      ext a b; simp [permMat, Matrix.one_apply]
    rw [h1, act_permMat, id_eq, padTo_preEquiv_eq]

lemma hBranch0_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => cx0 D)
      (fun D => cx0 D)
      (fun D => (1 : Matrix D.BOutLabel D.BOutLabel ℂ)) := by
  refine ⟨fun D _ => (D.r + 1) * D.labW + 5 * D.labW,
    fun D _ => [], branch0Builder, 4, polyTime_of_automatic_str poly_branch0Builder,
    fun D _ k => branch0Builder_eq D k,
    fun D _ k => by simp, fun D _ k => ?_⟩
  refine ⟨le_rfl, le_rfl, ?_⟩
  have h_id : (1 : Matrix D.BOutLabel D.BOutLabel ℂ) = permMat id := by
    ext a b; simp [permMat, Matrix.one_apply]
  change Implements (circUnitary ([] : List (Instr ((D.r + 1) * D.labW + 5 * D.labW))))
    (fun x => padTo ((D.r + 1) * D.labW + 5 * D.labW) (cx0 D x))
    (fun y => padTo ((D.r + 1) * D.labW + 5 * D.labW) (cx0 D y)) 1 ((1 / 2 : ℝ) ^ k)
  rw [h_id]
  refine implements_of_act_ket_perm _ _ _ _ ((1 / 2 : ℝ) ^ k) (by positivity) fun b => ?_
  rw [circUnitary_nil]
  have h1 : (1 : Matrix (Qubits ((D.r + 1) * D.labW + 5 * D.labW))
      (Qubits ((D.r + 1) * D.labW + 5 * D.labW)) ℂ) = permMat id := by
    ext a b; simp [permMat, Matrix.one_apply]
  rw [h1, act_permMat]; rfl

lemma hPost_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => sumCode (cx0 D) (cy1 D))
      (fun D => mackeyMidCode D)
      (fun D => permMat (postPerm D)) := by
  let W0 : FieldData → ℕ := fun D => postW ((D.r + 1) * D.labW) D.labW
  let ops0 : FieldData → List Op := fun D =>
    postOpsF (List.range (12 * D.labW)) ((D.r + 1) * D.labW) (D.q - 1) (2 ^ D.labW - (D.q - 1)) D.labW
  let C0 : ∀ D : FieldData, List (Instr (W0 D)) := fun D => compileOps (W0 D) (ops0 D)
  refine ⟨fun D _ => W0 D, fun D _ => C0 D,
    postBuilder, 20, polyTime_of_automatic_str poly_postBuilder,
    fun D _ k => postBuilder_eq D k,
    fun D _ k => ?_, fun D _ k => ?_⟩
  · set B := Nat.log 2 D.q + k + 2
    have hB : 2 ≤ B := by omega
    have hL : D.labW ≤ 2 * B := by have := labW_le_two_log2_q_add_two D; omega
    have hpow19 : 2 ^ 19 ≤ B ^ 19 := Nat.pow_le_pow_left hB 19
    have hc : (C0 D).length ≤ 24 * (ops0 D).length := compileOps_length_le _ _
    have hp : (ops0 D).length ≤ 405 * D.labW + 74 :=
      postOpsF_length_le (N := 12 * D.labW) (T := (D.r + 1) * D.labW)
        (M := D.q - 1) (K := 2 ^ D.labW - (D.q - 1)) (L := D.labW) le_rfl
    calc (C0 D).length
        ≤ 24 * (ops0 D).length := hc
      _ ≤ 24 * (405 * D.labW + 74) := Nat.mul_le_mul_left 24 hp
      _ ≤ 21000 * B := by omega
      _ ≤ 20 * B ^ 19 * B := by
        have : 21000 ≤ 20 * B ^ 19 := by norm_num at hpow19; omega
        exact Nat.mul_le_mul_right B this
      _ = 20 * B ^ 20 := by ring
  · have hq : 2 ≤ D.q := D.one_lt_q
    have hL1 : 1 ≤ D.labW := by
      have : 4 ≤ D.q ^ 2 := by
        have := Nat.mul_le_mul hq hq; simpa [sq] using this
      exact Nat.clog_pos (by decide) (by omega)
    have hT : 2 * D.labW ≤ (D.r + 1) * D.labW :=
      Nat.mul_le_mul_right D.labW (by have := D.hr; omega)
    have ho1 := postOut_ge_inW ((D.r + 1) * D.labW) D.labW
    have ho2 := postOut_ge_12L ((D.r + 1) * D.labW) D.labW
    have hw : W0 D = postScrStart ((D.r + 1) * D.labW) D.labW + 14 * D.labW + 4 :=
      postW_eq ((D.r + 1) * D.labW) D.labW
    have hs := postScr_eq ((D.r + 1) * D.labW) D.labW
    have hpi : postInW ((D.r + 1) * D.labW) D.labW = 1 + (D.r + 1) * D.labW + 5 * D.labW := rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [max_self, hw, ← Nat.add_assoc]
      calc postInW ((D.r + 1) * D.labW) D.labW
          ≤ postOutStart ((D.r + 1) * D.labW) D.labW := ho1
        _ ≤ postScrStart ((D.r + 1) * D.labW) D.labW := by rw [hs]; exact Nat.le_add_right _ _
        _ ≤ postScrStart ((D.r + 1) * D.labW) D.labW + 14 * D.labW + 4 :=
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · dsimp only; rw [hw]
      calc 2 * D.labW + 10 * D.labW = 12 * D.labW := by ring
        _ ≤ postOutStart ((D.r + 1) * D.labW) D.labW := ho2
        _ ≤ postScrStart ((D.r + 1) * D.labW) D.labW := by rw [hs]; exact Nat.le_add_right _ _
        _ ≤ postScrStart ((D.r + 1) * D.labW) D.labW + 14 * D.labW + 4 :=
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · refine implements_of_act_ket_perm _ _ _ _ ((1 / 2 : ℝ) ^ k) (by positivity) fun s => ?_
      have hv : ∀ op ∈ ops0 D, ValidOp (W0 D) op :=
        postOpsF_valid (N := 12 * D.labW) (T := (D.r + 1) * D.labW)
          (M := D.q - 1) (K := 2 ^ D.labW - (D.q - 1)) (L := D.labW) le_rfl hL1 hT
      have hcu : circUnitary (C0 D) = permMat (fun q : Qubits (W0 D) => ofInf (evalOps (ops0 D) (toInf q))) :=
        circUnitary_compileOps (ops0 D) hv
      change act (circUnitary (C0 D)) (ket (padTo (W0 D) (sumCode (cx0 D) (cy1 D) s))) =
        ket (padTo (W0 D) (mackeyMidCode D (postPerm D s)))
      rw [hcu, act_permMat, postOpsF_eval_mackeyMid D le_rfl s]

lemma hCoreU_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D a => D.tagCode (.inl a)) (fun D c => D.tagCode (D.xEmb c))
      (fun D => coreU D) := by
  have hFplusLog :
      UniformlyImplementsOn (fun _ => True)
        (fun D x => D.tagCode (.inl x)) (fun D c => D.tagCode (D.xEmb c))
        (fun D => phiLog D * phiFplus D) :=
    uniformlyImplementsOn_seq lemma_6_8_Fplus lemma_6_8_log_g
      fun D _ ψ => norm_mulVec_le_of_iso (phiFplus D) (phiFplus_iso D) ψ
  have hFmultAdj :
      UniformlyImplementsOn (fun _ => True)
        (fun D c => D.tagCode (D.xEmb c)) (fun D c => D.tagCode (D.xEmb c))
        (fun D => (phiFmult D).conjTranspose) :=
    uniformlyImplementsOn_adjoint lemma_6_8_Fmult fun D _ => by convert phiFmult_unitary D
  have hCoreU_seq :
      UniformlyImplementsOn (fun _ => True)
        (fun D a => D.tagCode (.inl a)) (fun D c => D.tagCode (D.xEmb c))
        (fun D => (phiFmult D).conjTranspose * (phiLog D * phiFplus D)) :=
    uniformlyImplementsOn_seq hFplusLog hFmultAdj fun D _ ψ =>
      norm_mulVec_le_of_iso (phiLog D * phiFplus D)
        (isometry_mul (phiFplus_iso D) (phiLog_iso D)) ψ
  exact uniformlyImplementsOn_eq hCoreU_seq fun _ _ => rfl

lemma hMidIso (D : FieldData) :
    (sumMat (1 : Matrix D.BOutLabel D.BOutLabel ℂ) (frameMatRight (coreU D)) *
        permMat (preEquiv D)).conjTranspose *
    (sumMat (1 : Matrix D.BOutLabel D.BOutLabel ℂ) (frameMatRight (coreU D)) *
        permMat (preEquiv D)) =
      (1 : Matrix (CosetT D × D.BOutLabel) (CosetT D × D.BOutLabel) ℂ) :=
  isometry_mul
    (permMat_iso _ (preEquiv D).injective)
    (sumMat_iso (1 : Matrix D.BOutLabel D.BOutLabel ℂ)
      (frameMatRight (coreU D))
      (by simp only [Matrix.conjTranspose_one, one_mul])
      (frameMatRight_iso _ (coreU_iso D)))

end Assembly

end GL2QFT_MackeyNop_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA in
theorem solution :
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (cosetCode D) D.bOutCode)
      (fun D => mackeyMidCode D)
      (fun D => mackeyNopMat D) := by
  have hFrameCoreU :
      UniformlyImplementsOn (fun _ => True)
        (fun D => GL2QFT_MackeyNop_Aux.cx1 D)
        (fun D => GL2QFT_MackeyNop_Aux.cy1 D)
        (fun D => frameMatRight (GL2QFT_MackeyNop_Aux.coreU D)) :=
    uniformlyImplementsOn_frame_right (fun D => D.bOutCode)
      GL2QFT_MackeyNop_Aux.hCoreU_uniform
      (fun D _ => GL2QFT_MackeyNop_Aux.bOutCode_injective D)
      (by
        obtain ⟨fw, hfw, hfeq⟩ := fieldWidths_poly.2.1
        exact ⟨fw, hfw, fun D _ => hfeq D⟩)
      (by
        obtain ⟨fb, hfb, hfeq⟩ := fieldWidths_poly.2.2.2.2.2
        exact ⟨fb, hfb, fun D _ => hfeq D⟩)
  have hSum := uniformlyImplementsOn_sum GL2QFT_MackeyNop_Aux.hBranch0_uniform hFrameCoreU
  have hPreSum := uniformlyImplementsOn_seq GL2QFT_MackeyNop_Aux.hPre_uniform hSum
    fun D _ ψ => GL2QFT_MackeyNop_Aux.norm_mulVec_le_of_iso
      (permMat (GL2QFT_MackeyNop_Aux.preEquiv D))
      (GL2QFT_MackeyNop_Aux.permMat_iso _ (GL2QFT_MackeyNop_Aux.preEquiv D).injective) ψ
  have hFull := uniformlyImplementsOn_seq hPreSum GL2QFT_MackeyNop_Aux.hPost_uniform
    fun D _ ψ => GL2QFT_MackeyNop_Aux.norm_mulVec_le_of_iso
      (sumMat (1 : Matrix D.BOutLabel D.BOutLabel ℂ)
        (frameMatRight (GL2QFT_MackeyNop_Aux.coreU D)) *
          permMat (GL2QFT_MackeyNop_Aux.preEquiv D))
      (GL2QFT_MackeyNop_Aux.hMidIso D) ψ
  exact uniformlyImplementsOn_eq hFull fun D _ =>
    GL2QFT_MackeyNop_Aux.mackeyNopMat_factorization D
