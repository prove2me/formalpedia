-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_resP3_a
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:25:31.259704+00:00
-- url     : https://prove2.me/submissions/689d06c0-bffe-41b2-bc04-201fd3af7fc9

import Definitions.hex_f3.hex_16.Def_HodgeComputerFPT_ResidueLaw_P3Trace

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section ResP3AProofs

variable (K : Type u) [Field K] [CharZero K]

lemma p3Away0123EquivLaurent3_mk (n : ℕ) (a : MvPolynomial (Fin 4) K)
    (ha : a ∈ P3Grad K (n • 4)) :
    p3Away0123EquivLaurent3 K (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := by
  let R := MvPolynomial (Fin 3) K
  let f0 : R →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K) :=
    (projAwayMapAlg (p3ZeroEquiv K) (x123Poly_mem K) rfl).comp (p3AwayEquivPoly K 0).symm.toAlgHom
  have hf0_eval : ∀ r : R, p3Away0123EquivLaurent3 K (f0 r) = polyToLaurent3 K r := fun r => by
    let : Algebra R (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) := f0.toRingHom.toAlgebra
    let : Algebra R (Laurent3 K) := (polyToLaurent3 K).toRingHom.toAlgebra
    have hdehom_loc : dehomogPoly K 0 (x123Poly K) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
      simp only [x123Poly, map_mul,
        show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
        show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
        show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
        dehomogPoly_X_succAbove]
    have _ : IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R)
        (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) := by
      rw [← hdehom_loc]
      exact isLocalization_away_p3XiG K 0 (x123Poly K) (x123Poly_mem K)
    have _ : IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R)
        (Laurent3 K) := isLocalization_laurent3 K
    exact (IsLocalization.algEquiv (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R))
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) (Laurent3 K)).commutes r
  have hdehom_x123 : dehomogPoly K 0 (x123Poly K) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    simp only [x123Poly, map_mul,
      show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
      show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
      show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
      dehomogPoly_X_succAbove]
  have hmul : ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha *
      f0 ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ n) =
      f0 (dehomogPoly K 0 a) := by
    rw [map_pow, ← hdehom_x123]
    have hf0_dehom : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P ∈ P3Grad K d),
        f0 (dehomogPoly K 0 P) =
          ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) d (P * x123Poly K ^ d) (by
            have h1 := SetLike.mul_mem_graded hP (SetLike.pow_mem_graded d (x123Poly_mem K))
            rwa [show d + d • 3 = d • 4 by simp only [smul_eq_mul]; ring] at h1) := fun P hP => by
      dsimp only [f0]
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, p3AwayEquivPoly_symm_dehomog K 0 P hP]
      apply HomogeneousLocalization.val_injective
      change (projAwayMapAlg (p3ZeroEquiv K) (x123Poly_mem K) rfl
          (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K 0) _ P _)).val =
        (HomogeneousLocalization.Away.mk (P3Grad K) (x0123Poly_mem K) _ (P * x123Poly K ^ _) _).val
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    rw [hf0_dehom (x123Poly K) (x123Poly_mem K), hf0_dehom a ha]
    apply HomogeneousLocalization.val_injective
    rw [ProjSecAway.val_mul, ProjSecAway.val_pow, ProjSecAway.mk, ProjSecAway.mk, ProjSecAway.mk,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
      mul_pow, smul_eq_mul, ← pow_mul]
    ring
  have hmap := congrArg (p3Away0123EquivLaurent3 K) hmul
  rw [map_mul, hf0_eval, hf0_eval] at hmap
  have hpowL : polyToLaurent3 K ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ n) =
      AddMonoidAlgebra.single (fun _ : Fin 3 => (n : ℤ)) 1 := by
    have hm : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R) ^ n =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => n) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, map_one, one_mul]
      change (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ n =
        MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ n * MvPolynomial.X 2 ^ n
      ring
    rw [hm, polyToLaurent3_monomial]; rfl
  have hcancel : AddMonoidAlgebra.single (fun _ : Fin 3 => (n : ℤ)) (1 : K) *
      AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) (1 : K) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : (fun _ : Fin 3 => (n : ℤ)) + (fun _ : Fin 3 => -(n : ℤ)) = 0 := by
      funext _; simp
    rw [h0]; exact AddMonoidAlgebra.one_def.symm
  have hres := congrArg (· * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) (1 : K)) hmap
  rw [hpowL, mul_assoc, hcancel, mul_one] at hres
  exact hres

lemma p3Open0123EquivLaurent3_apply_mk (n : ℕ) (a : MvPolynomial (Fin 4) K)
    (ha : a ∈ P3Grad K (n • 4)) :
    p3Open0123EquivLaurent3 K
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (projBasicOpenSecEquiv (p3ZeroEquiv K) (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := by
  have h1 : secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K)
      (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
        (p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
      p3BasicEquiv K (x0123Poly_mem K) (by omega)
        (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha) := by
    change (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K).symm)).comp
      (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) _ = _
    rw [secRes_comp, secRes_id]; rfl
  change p3Open0123EquivLaurent3 K
      (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
        (p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) = _
  dsimp only [p3Open0123EquivLaurent3]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1, AlgEquiv.symm_apply_apply]
  exact p3Away0123EquivLaurent3_mk K n a ha

private lemma p3Open0123EquivLaurent3_apply_basic_mk (n : ℕ) (a : MvPolynomial (Fin 4) K)
    (ha : a ∈ P3Grad K (n • 4)) :
    p3Open0123EquivLaurent3 K
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 :=
  p3Open0123EquivLaurent3_apply_mk K n a ha

end ResP3AProofs

end FptResidueLaw

end

universe u

theorem solution : FptResidueLaw.ResidueLawResP3AProp.{u} where
  p3Away0123EquivLaurent3_mk := @FptResidueLaw.p3Away0123EquivLaurent3_mk.{u}
  p3Open0123EquivLaurent3_apply_mk := @FptResidueLaw.p3Open0123EquivLaurent3_apply_mk.{u}
