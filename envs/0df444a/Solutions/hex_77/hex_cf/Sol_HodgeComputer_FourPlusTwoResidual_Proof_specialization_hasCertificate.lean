-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.specialization_hasCertificate
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:07:02.557622+00:00
-- url     : https://prove2.me/submissions/6b9da934-67be-42ea-a930-cb12bb76112e

import Definitions.hex_38.hex_52.Def_HodgeComputerFPT_Specialization_Part1
import Theorems.hex_f5.hex_40.Thm_HodgeComputer_FourPlusTwoResidual_Proof_specialization_specialize_cleared
import Theorems.hex_a3.hex_07.Thm_HodgeComputer_FourPlusTwoResidual_Proof_specialization_homogenize

set_option autoImplicit false

noncomputable section

namespace FptSpecialization

open MvPolynomial HoldoutConstruction FptSuspension
open scoped BigOperators

universe u

private theorem specialize_cleared_pde {E : Type u} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (t0 : E → ℂ) (H0 A : FptSuspension.CorePoly)
    (hH0_eq : MvPolynomial.map (MvPolynomial.eval t0) H_param = H0)
    (hH0_ne : H0 ≠ 0)
    (G : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (M : Fin 4 → MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (hG_ne : G ≠ 0)
    (hPDE : 3 * H_param * (G * HodgeTestbed.divergence M - HodgeTestbed.directional G M) -
            5 * G * HodgeTestbed.directional H_param M =
            3 * H_param * G ^ 2 * MvPolynomial.map MvPolynomial.C A) :
    ∃ (G0 : FptSuspension.CorePoly) (M0 : Fin 4 → FptSuspension.CorePoly), G0 ≠ 0 ∧
      3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
        5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A :=
  HodgeComputer.FourPlusTwoResidual.Proof.specialization_specialize_cleared H_param t0 H0 A hH0_eq hH0_ne G M hG_ne hPDE

private theorem homogenize_core_pde {H0 A : FptSuspension.CorePoly}
    (hH0_ne : H0 ≠ 0) (hH0_hom : H0.IsHomogeneous 6) (hA_hom : A.IsHomogeneous 6)
    {G0 : FptSuspension.CorePoly} {M0 : Fin 4 → FptSuspension.CorePoly} (hG0_ne : G0 ≠ 0)
    (hPDE : 3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
            5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A) :
    ∃ (k : ℕ) (G_hom : FptSuspension.CorePoly) (M_hom : Fin 4 → FptSuspension.CorePoly),
      G_hom ≠ 0 ∧ G_hom.IsHomogeneous k ∧ (∀ r, (M_hom r).IsHomogeneous (k + 7)) ∧
      3 * H0 * (G_hom * HodgeTestbed.divergence M_hom - HodgeTestbed.directional G_hom M_hom) -
        5 * G_hom * HodgeTestbed.directional H0 M_hom = 3 * H0 * G_hom ^ 2 * A :=
  HodgeComputer.FourPlusTwoResidual.Proof.specialization_homogenize hH0_ne hH0_hom hA_hom hG0_ne hPDE

/-! ### Part 4: Clearing a generic fraction-field solution over `Frac(ℂ[t_e])(z)` -/

/-- Clear both spatial (`MvPolynomial (Fin 4) K`) and parameter (`MvPolynomial E ℂ`) denominators
from a generic rational solution `W` over `Frac(MvPolynomial (Fin 4) (Frac(MvPolynomial E ℂ)))`,
for any spatial derivations `D` extending `pderiv i` (matching `FptSymbols.spatialPartial`). -/
theorem clear_generic_solution {E : Type*} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (hH_ne : H_param ≠ 0)
    (A : CorePoly)
    {instA : Algebra ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))}
    (D : Fin 4 →
      @Derivation ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
        (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ)))) _ _ _ instA _ _)
    (hD : ∀ (i : Fin 4) (P : MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))),
      D i (algebraMap _ _ P) = algebraMap _ _ (pderiv i P))
    (W : Fin 4 → FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
    (hW :
      let K := FractionRing (MvPolynomial E ℂ)
      let P_K := MvPolynomial (Fin 4) K
      let F_K := FractionRing P_K
      let H_K : P_K := MvPolynomial.map (algebraMap (MvPolynomial E ℂ) K) H_param
      let A_K : P_K := MvPolynomial.map ((algebraMap (MvPolynomial E ℂ) K).comp MvPolynomial.C) A
      (∑ i : Fin 4, D i (W i)) -
        ((5 : F_K) / (3 * algebraMap P_K F_K H_K)) *
          (∑ i : Fin 4, W i * algebraMap P_K F_K (pderiv i H_K)) =
        algebraMap P_K F_K A_K) :
    ∃ (G : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
      (M : Fin 4 → MvPolynomial (Fin 4) (MvPolynomial E ℂ)), G ≠ 0 ∧
      3 * H_param * (G * HodgeTestbed.divergence M - HodgeTestbed.directional G M) -
        5 * G * HodgeTestbed.directional H_param M =
        3 * H_param * G ^ 2 * MvPolynomial.map MvPolynomial.C A := by
  let R := MvPolynomial E ℂ
  let K := FractionRing R
  let P_K := MvPolynomial (Fin 4) K
  let F_K := FractionRing P_K
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  have hmap_inj : Function.Injective (MvPolynomial.map ι : MvPolynomial (Fin 4) R →+* P_K) :=
    MvPolynomial.map_injective ι hι_inj
  let H_K : P_K := MvPolynomial.map ι H_param
  let A_K : P_K := MvPolynomial.map (ι.comp MvPolynomial.C) A
  have hHK_ne : H_K ≠ 0 := fun h => hH_ne (hmap_inj (by simpa [H_K] using h))
  -- Step 1: Clear spatial denominators into P_K.
  have hrep (i : Fin 4) : ∃ a b : P_K, b ≠ 0 ∧
      W i = algebraMap P_K F_K a / algebraMap P_K F_K b := by
    obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective P_K (W i)
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, heq.symm⟩
  choose a b hb hWeq using hrep
  let G_K : P_K := b 0 * b 1 * b 2 * b 3
  have hGK_ne : G_K ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hb 0) (hb 1)) (hb 2)) (hb 3)
  let M_K : Fin 4 → P_K := fun i =>
    match i with
    | 0 => a 0 * (b 1 * b 2 * b 3)
    | 1 => a 1 * (b 0 * b 2 * b 3)
    | 2 => a 2 * (b 0 * b 1 * b 3)
    | 3 => a 3 * (b 0 * b 1 * b 2)
  have hW_common (i : Fin 4) : W i = algebraMap P_K F_K (M_K i) / algebraMap P_K F_K G_K := by
    have hb_map (j : Fin 4) : algebraMap P_K F_K (b j) ≠ 0 := fun h =>
      hb j (IsFractionRing.injective P_K F_K (by simpa using h))
    match i with
    | 0 =>
      rw [hWeq 0]
      change _ = algebraMap P_K F_K (a 0 * (b 1 * b 2 * b 3)) /
        algebraMap P_K F_K (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_0 (algebraMap P_K F_K (a 0))
        (algebraMap P_K F_K (b 0)) (algebraMap P_K F_K (b 1))
        (algebraMap P_K F_K (b 2)) (algebraMap P_K F_K (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 1 =>
      rw [hWeq 1]
      change _ = algebraMap P_K F_K (a 1 * (b 0 * b 2 * b 3)) /
        algebraMap P_K F_K (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_1 (algebraMap P_K F_K (a 1))
        (algebraMap P_K F_K (b 0)) (algebraMap P_K F_K (b 1))
        (algebraMap P_K F_K (b 2)) (algebraMap P_K F_K (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 2 =>
      rw [hWeq 2]
      change _ = algebraMap P_K F_K (a 2 * (b 0 * b 1 * b 3)) /
        algebraMap P_K F_K (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_2 (algebraMap P_K F_K (a 2))
        (algebraMap P_K F_K (b 0)) (algebraMap P_K F_K (b 1))
        (algebraMap P_K F_K (b 2)) (algebraMap P_K F_K (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
    | 3 =>
      rw [hWeq 3]
      change _ = algebraMap P_K F_K (a 3 * (b 0 * b 1 * b 2)) /
        algebraMap P_K F_K (b 0 * b 1 * b 2 * b 3)
      simp only [map_mul]
      exact frac4_3 (algebraMap P_K F_K (a 3))
        (algebraMap P_K F_K (b 0)) (algebraMap P_K F_K (b 1))
        (algebraMap P_K F_K (b 2)) (algebraMap P_K F_K (b 3))
        (hb_map 0) (hb_map 1) (hb_map 2) (hb_map 3)
  have hPDE_K : 3 * H_K * (G_K * HodgeTestbed.divergence M_K - HodgeTestbed.directional G_K M_K) -
      5 * G_K * HodgeTestbed.directional H_K M_K = 3 * H_K * G_K ^ 2 * A_K := by
    apply IsFractionRing.injective P_K F_K
    have hGK_rat : algebraMap P_K F_K G_K ≠ 0 := fun h =>
      hGK_ne (IsFractionRing.injective P_K F_K (by simpa using h))
    have hHK_rat : algebraMap P_K F_K H_K ≠ 0 := fun h =>
      hHK_ne (IsFractionRing.injective P_K F_K (by simpa using h))
    have h3_FK : (3 : F_K) ≠ 0 := by
      have h3R : (3 : R) ≠ 0 := by
        rw [show (3 : R) = MvPolynomial.C (3 : ℂ) from (map_ofNat MvPolynomial.C 3).symm]
        exact MvPolynomial.C_ne_zero.mpr (by norm_num)
      have h3K : (3 : K) ≠ 0 := by
        rw [show (3 : K) = ι 3 from (map_ofNat ι 3).symm]
        exact fun h => h3R (hι_inj (by simpa using h))
      have h3P : (3 : P_K) ≠ 0 := by
        rw [show (3 : P_K) = MvPolynomial.C (3 : K) from (map_ofNat MvPolynomial.C 3).symm]
        exact MvPolynomial.C_ne_zero.mpr h3K
      rw [show (3 : F_K) = algebraMap P_K F_K 3 from (map_ofNat _ 3).symm]
      exact fun h => h3P (IsFractionRing.injective P_K F_K (by simp [h]))
    dsimp only at hW
    have hdiv_i (i : Fin 4) : D i (W i) =
        (algebraMap P_K F_K (pderiv i (M_K i)) * algebraMap P_K F_K G_K -
          algebraMap P_K F_K (M_K i) * algebraMap P_K F_K (pderiv i G_K)) /
          algebraMap P_K F_K G_K ^ 2 := by
      rw [hW_common i, fieldDeriv_div (D i) _ _ hGK_rat, hD i (M_K i), hD i G_K]
    simp only [hdiv_i] at hW
    simp only [hW_common] at hW
    have hsum1 :
        (∑ i : Fin 4, (algebraMap P_K F_K (pderiv i (M_K i)) * algebraMap P_K F_K G_K -
            algebraMap P_K F_K (M_K i) * algebraMap P_K F_K (pderiv i G_K)) /
            algebraMap P_K F_K G_K ^ 2) =
        algebraMap P_K F_K (G_K * HodgeTestbed.divergence M_K - HodgeTestbed.directional G_K M_K) /
          algebraMap P_K F_K G_K ^ 2 := by
      rw [← Finset.sum_div]; congr 1
      simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_sum,
        Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hsum2 :
        (∑ i : Fin 4, algebraMap P_K F_K (M_K i) / algebraMap P_K F_K G_K *
            algebraMap P_K F_K (pderiv i H_K)) =
        algebraMap P_K F_K (HodgeTestbed.directional H_K M_K) / algebraMap P_K F_K G_K := by
      have ht (i : Fin 4) : algebraMap P_K F_K (M_K i) / algebraMap P_K F_K G_K *
          algebraMap P_K F_K (pderiv i H_K) =
          algebraMap P_K F_K (pderiv i H_K * M_K i) / algebraMap P_K F_K G_K := by
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm (M_K i)]
      simp only [ht, ← Finset.sum_div, HodgeTestbed.directional, map_sum]
    rw [hsum1, hsum2] at hW
    have hgoal := clear_generic_twisted_div_field _ _ _ _ _ hHK_rat hGK_rat h3_FK hW
    simpa only [map_sub, map_mul, map_pow, map_ofNat] using hgoal
  -- Step 2: Clear parameter denominators from G_K and M_K 0..3 into MvPolynomial (Fin 4) R.
  have hclear_poly (q : P_K) : ∃ (c : R) (q₀ : MvPolynomial (Fin 4) R),
      c ≠ 0 ∧ MvPolynomial.map ι q₀ = MvPolynomial.C (ι c) * q := by
    have hsupp : ∀ m ∈ q.support, ∃ num den : R, den ≠ 0 ∧ q.coeff m = ι num / ι den := by
      intro m _
      obtain ⟨num, den, hden, heq⟩ := IsFractionRing.div_surjective R (q.coeff m)
      exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, heq.symm⟩
    choose num den hden hcoeff using hsupp
    let c : R := ∏ m ∈ q.support.attach, den m.1 m.2
    have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden m.1 m.2
    let q₀ : MvPolynomial (Fin 4) R :=
      ∑ m ∈ q.support.attach,
        MvPolynomial.monomial m.1 (num m.1 m.2 * ∏ m' ∈ q.support.attach.erase m, den m'.1 m'.2)
    refine ⟨c, q₀, hc_ne, ?_⟩
    apply MvPolynomial.ext; intro d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [q₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ q.support
    · let m₀ : {m // m ∈ q.support} := ⟨d, hd⟩
      rw [Finset.sum_eq_single m₀]
      · simp only [m₀, ↓reduceIte, map_mul, map_prod]
        rw [hcoeff d hd]
        have hprod : ι c = ι (den d hd) * ∏ x ∈ q.support.attach.erase m₀, ι (den x.1 x.2) := by
          simp only [c, map_prod]
          exact (Finset.mul_prod_erase _ (fun x => ι (den x.1 x.2)) (Finset.mem_attach _ m₀)).symm
        have hd_ne : ι (den d hd) ≠ 0 := fun h => hden d hd (hι_inj (by simpa using h))
        rw [hprod]
        exact (mul_prod_div_field _ _ _ hd_ne).symm
      · intro x _ hne
        have : x.1 ≠ d := fun h => hne (Subtype.ext h)
        simp [this]
      · intro hnot
        exact False.elim (hnot (Finset.mem_attach _ m₀))
    · have hq0 : q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      have hsum0 : (∑ x ∈ q.support.attach,
          if x.1 = d then num x.1 x.2 * ∏ m' ∈ q.support.attach.erase x, den m'.1 m'.2 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have : x.1 ≠ d := fun h => hd (h ▸ x.2)
        simp [this]
      rw [hq0, mul_zero, hsum0, map_zero]
  obtain ⟨cG, G₀, hcG, hG₀⟩ := hclear_poly G_K
  have hclear_M (i : Fin 4) : ∃ (c : R) (m₀ : MvPolynomial (Fin 4) R),
      c ≠ 0 ∧ MvPolynomial.map ι m₀ = MvPolynomial.C (ι c) * M_K i := hclear_poly (M_K i)
  choose cM M₀ hcM hM₀ using hclear_M
  let c : R := cG * cM 0 * cM 1 * cM 2 * cM 3
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcG (hcM 0)) (hcM 1)) (hcM 2)) (hcM 3)
  let G : MvPolynomial (Fin 4) R := MvPolynomial.C (cM 0 * cM 1 * cM 2 * cM 3) * G₀
  let M : Fin 4 → MvPolynomial (Fin 4) R := fun i =>
    match i with
    | 0 => MvPolynomial.C (cG * cM 1 * cM 2 * cM 3) * M₀ 0
    | 1 => MvPolynomial.C (cG * cM 0 * cM 2 * cM 3) * M₀ 1
    | 2 => MvPolynomial.C (cG * cM 0 * cM 1 * cM 3) * M₀ 2
    | 3 => MvPolynomial.C (cG * cM 0 * cM 1 * cM 2) * M₀ 3
  have hG_map : MvPolynomial.map ι G = MvPolynomial.C (ι c) * G_K := by
    simp only [G, c, map_mul, MvPolynomial.map_C, hG₀]
    ring
  have hM_map (i : Fin 4) : MvPolynomial.map ι (M i) = MvPolynomial.C (ι c) * M_K i := by
    match i with
    | 0 =>
      change MvPolynomial.map ι (MvPolynomial.C (cG * cM 1 * cM 2 * cM 3) * M₀ 0) = _
      simp only [c, map_mul, MvPolynomial.map_C, hM₀ 0]; ring
    | 1 =>
      change MvPolynomial.map ι (MvPolynomial.C (cG * cM 0 * cM 2 * cM 3) * M₀ 1) = _
      simp only [c, map_mul, MvPolynomial.map_C, hM₀ 1]; ring
    | 2 =>
      change MvPolynomial.map ι (MvPolynomial.C (cG * cM 0 * cM 1 * cM 3) * M₀ 2) = _
      simp only [c, map_mul, MvPolynomial.map_C, hM₀ 2]; ring
    | 3 =>
      change MvPolynomial.map ι (MvPolynomial.C (cG * cM 0 * cM 1 * cM 2) * M₀ 3) = _
      simp only [c, map_mul, MvPolynomial.map_C, hM₀ 3]; ring
  have hG_ne : G ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.map ι) h0
    rw [map_zero, hG_map] at h1
    have hcK : MvPolynomial.C (ι c) ≠ (0 : P_K) :=
      MvPolynomial.C_ne_zero.mpr (fun h => hc_ne (hι_inj (by simpa using h)))
    exact (mul_ne_zero hcK hGK_ne) h1
  refine ⟨G, M, hG_ne, ?_⟩
  apply hmap_inj
  simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_pow,
    map_sum, map_ofNat, ← MvPolynomial.pderiv_map, hG_map, hM_map]
  have hpC (i : Fin 4) (q : P_K) :
      pderiv i (MvPolynomial.C (ι c) * q) = MvPolynomial.C (ι c) * pderiv i q := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C]
    simp
  simp only [hpC]
  have hdiv_eq : (∑ i : Fin 4, MvPolynomial.C (ι c) * pderiv i (M_K i)) =
      MvPolynomial.C (ι c) * HodgeTestbed.divergence M_K := by
    rw [HodgeTestbed.divergence, Finset.mul_sum]
  have hdirG_eq : (∑ i : Fin 4, MvPolynomial.C (ι c) * pderiv i G_K * (MvPolynomial.C (ι c) * M_K i)) =
      MvPolynomial.C (ι c) ^ 2 * HodgeTestbed.directional G_K M_K := by
    rw [HodgeTestbed.directional, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hdirH_eq : (∑ i : Fin 4, pderiv i H_K * (MvPolynomial.C (ι c) * M_K i)) =
      MvPolynomial.C (ι c) * HodgeTestbed.directional H_K M_K := by
    rw [HodgeTestbed.directional, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hA_eq : MvPolynomial.map ι (MvPolynomial.map MvPolynomial.C A) = A_K := by
    rw [MvPolynomial.map_map]
  rw [hdiv_eq, hdirG_eq, hdirH_eq, hA_eq]
  change 3 * H_K * (MvPolynomial.C (ι c) * G_K * (MvPolynomial.C (ι c) * HodgeTestbed.divergence M_K) -
        MvPolynomial.C (ι c) ^ 2 * HodgeTestbed.directional G_K M_K) -
      5 * (MvPolynomial.C (ι c) * G_K) * (MvPolynomial.C (ι c) * HodgeTestbed.directional H_K M_K) =
      3 * H_K * (MvPolynomial.C (ι c) * G_K) ^ 2 * A_K
  linear_combination MvPolynomial.C (ι c) ^ 2 * hPDE_K

/-! ### Part 5: End-to-End Specialization + Homogenization + §2.8 Suspension Theorem -/

/-- Complete endpoint bridge from a generic rational solution of `D_{H_param}(W) = A_fpt`
over `Frac(ℂ[t_e])(z)` directly to `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`. -/
theorem hasCertificate_of_generic_solution {E : Type*} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (t0 : E → ℂ)
    (hH0_eq : MvPolynomial.map (MvPolynomial.eval t0) H_param = H_fpt)
    {instA : Algebra ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))}
    (D : Fin 4 →
      @Derivation ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
        (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ)))) _ _ _ instA _ _)
    (hD : ∀ (i : Fin 4) (P : MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))),
      D i (algebraMap _ _ P) = algebraMap _ _ (pderiv i P))
    (W : Fin 4 → FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
    (hW :
      let K := FractionRing (MvPolynomial E ℂ)
      let P_K := MvPolynomial (Fin 4) K
      let F_K := FractionRing P_K
      let H_K : P_K := MvPolynomial.map (algebraMap (MvPolynomial E ℂ) K) H_param
      let A_K : P_K := MvPolynomial.map ((algebraMap (MvPolynomial E ℂ) K).comp MvPolynomial.C) A_fpt
      (∑ i : Fin 4, D i (W i)) -
        ((5 : F_K) / (3 * algebraMap P_K F_K H_K)) *
          (∑ i : Fin 4, W i * algebraMap P_K F_K (pderiv i H_K)) =
        algebraMap P_K F_K A_K) :
    HodgeComputer.HasCertificate
      (n := HodgeComputer.FourPlusTwoResidual.n)
      HodgeComputer.FourPlusTwoResidual.F
      HodgeComputer.FourPlusTwoResidual.A
      HodgeComputer.FourPlusTwoResidual.d
      HodgeComputer.FourPlusTwoResidual.q := by
  have hH_ne : H_param ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.map (MvPolynomial.eval t0)) h0
    rw [map_zero, hH0_eq] at h1
    exact H_fpt_ne_zero h1
  obtain ⟨G, M, hG_ne, hPDE⟩ := clear_generic_solution H_param hH_ne A_fpt D hD W hW
  obtain ⟨G0, M0, hG0_ne, hPDE0⟩ :=
    specialize_cleared_pde H_param t0 H_fpt A_fpt hH0_eq H_fpt_ne_zero G M hG_ne hPDE
  obtain ⟨k, G_hom, M_hom, hGhom_ne, hGhom_hom, hMhom_hom, hPDE_hom⟩ :=
    homogenize_core_pde H_fpt_ne_zero H_fpt_isHomogeneous A_fpt_isHomogeneous hG0_ne hPDE0
  exact hasCertificate_of_core_certificate hGhom_ne hGhom_hom hMhom_hom hPDE_hom

end FptSpecialization

end

open scoped BigOperators

universe u

theorem solution {E : Type u} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (t0 : E → ℂ)
    (hH0_eq : MvPolynomial.map (MvPolynomial.eval t0) H_param = FptSuspension.H_fpt)
    {instA : Algebra ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))}
    (D : Fin 4 →
      @Derivation ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
        (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ)))) _ _ _ instA _ _)
    (hD : ∀ (i : Fin 4) (P : MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))),
      D i (algebraMap _ _ P) = algebraMap _ _ (MvPolynomial.pderiv i P))
    (W : Fin 4 → FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
    (hW :
      let K := FractionRing (MvPolynomial E ℂ)
      let P_K := MvPolynomial (Fin 4) K
      let F_K := FractionRing P_K
      let H_K : P_K := MvPolynomial.map (algebraMap (MvPolynomial E ℂ) K) H_param
      let A_K : P_K := MvPolynomial.map ((algebraMap (MvPolynomial E ℂ) K).comp MvPolynomial.C) FptSuspension.A_fpt
      (∑ i : Fin 4, D i (W i)) -
        ((5 : F_K) / (3 * algebraMap P_K F_K H_K)) *
          (∑ i : Fin 4, W i * algebraMap P_K F_K (MvPolynomial.pderiv i H_K)) =
        algebraMap P_K F_K A_K) :
    HodgeComputer.HasCertificate
      (n := HodgeComputer.FourPlusTwoResidual.n)
      HodgeComputer.FourPlusTwoResidual.F
      HodgeComputer.FourPlusTwoResidual.A
      HodgeComputer.FourPlusTwoResidual.d
      HodgeComputer.FourPlusTwoResidual.q :=
  FptSpecialization.hasCertificate_of_generic_solution H_param t0 hH0_eq D hD W hW
