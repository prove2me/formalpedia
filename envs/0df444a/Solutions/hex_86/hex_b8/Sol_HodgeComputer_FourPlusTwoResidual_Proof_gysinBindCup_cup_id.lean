-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cup_id
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:00:39.398329+00:00
-- url     : https://prove2.me/submissions/835466a0-cca1-4e22-8b78-a946f5f984ae

import Definitions.hex_14.hex_db.Def_HodgeComputerFPT_GysinBindCup_Cov80
import Theorems.hex_24.hex_6a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_cov80_gysin
import Theorems.hex_1e.hex_f2.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_cov80_omega21
import Theorems.hex_7a.hex_19.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_cov80_omega30
import Theorems.hex_81.hex_1f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_beta80

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

private lemma cov80_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov80.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov80.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_gysin.cov80_opensInter_isLocalization α
private lemma totDiff_dtMulOmegaTK4_of_isLocalization_cup (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (g : Sec sU1xTK (rectOpen k))
    (hloc : letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sU1xTK W))
    (c : Sec sU1xTK W) :
    deRhamTotalDiff K (Sec sU1xTK W) (dtMulOmegaTK4 k hW c).1 = 0 :=
  totDiff_dt_mul_smul_omegaTK3_of_isLocalization k hW g hloc c

private lemma refinementMap_apply_80_20 (n p q : ℕ) (h : PLift (p + q = n))
    (c : (cechDeRhamBicomplex sU1xTK cov20).totObj n) (α : Fin (q + 1) → Fin 80) :
    (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat n) c p q h α =
      deRhamSecRes sU1xTK
        (show opensInter cov80.open_ α ≤ opensInter cov20.open_ (ρ80_20 ∘ α) from
          le_iInf fun k => (opensInter_le cov80.open_ α k).trans (hρ80_20 (α k)))
        p (c p q h (ρ80_20 ∘ α)) :=
  refinementMap_apply sU1xTK cov20 cov80 ρ80_20 hρ80_20 n p q h c α

private lemma beta80Scalar_res (k : Fin 4) {W V : U1_x_TK.Opens} (hVW : V ≤ W) (hk : W ≤ rectOpen k)
    (r0 r1 r2 a : Fin 5)
    (h0 : IsUnit ((secRes sU1xTK hk ∘ fRect k) r0.castSucc))
    (h1 : IsUnit ((secRes sU1xTK hk ∘ fRect k) r1.castSucc))
    (h2 : IsUnit ((secRes sU1xTK hk ∘ fRect k) r2.castSucc))
    (uW : IsUnit (secRes sU1xTK hk (GRect k a)))
    (uV : IsUnit (secRes sU1xTK (hVW.trans hk) (GRect k a))) :
    secRes sU1xTK hVW (beta80Scalar k hk r0 r1 r2 a uW) =
      beta80Scalar k (hVW.trans hk) r0 r1 r2 a uV :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_beta80.beta80Scalar_res k hVW hk r0 r1 r2 a h0 h1 h2 uW uV
private lemma beta80Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 a : Fin 5)
    (uk : IsUnit (secRes sU1xTK hk (GRect k a)))
    (uℓ : IsUnit (secRes sU1xTK hℓ (GRect ℓ a))) :
    beta80Scalar ℓ hℓ r0 r1 r2 a uℓ = beta80Scalar k hk r0 r1 r2 a uk :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_beta80.beta80Scalar_chart_change k ℓ hk hℓ r0 r1 r2 a uk uℓ
private lemma beta80_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6)) (hne : ¬ (p = 4 ∧ q = 2)) :
    (beta80 p q hpq : cechObj sU1xTK cov80.open_ p q) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_beta80.beta80_eq_zero_of_ne hpq hne
private lemma beta80_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 4 ∧ q = 2)) (α : Fin (q + 1) → Fin 80) :
    beta80 p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_beta80.beta80_apply_eq_zero_of_ne hpq hne α
private lemma cechCup80_gysin_omega_43 (α : Fin 4 → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    let ua2 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 2).trans (open80_le_preimage_cov16 _))
    let ua3 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 3).trans (open80_le_preimage_cov16 _))
    cechCup sU1xTK cov80 4 3 gysin80 omega80 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0
        (beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
            (idxI (e80.symm (α 2)).2) ua2 -
         beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
            (idxI (e80.symm (α 3)).2) ua3) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_beta80.cechCup80_gysin_omega_43 α
private lemma cechCup80_gysin_omega_52 (α : Fin 3 → Fin 80) :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 5 2 ⟨rfl⟩ α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_beta80.cechCup80_gysin_omega_52 α
private lemma cechCup80_gysin_omega_61 (α : Fin 2 → Fin 80) :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 6 1 ⟨rfl⟩ α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_beta80.cechCup80_gysin_omega_61 α
private lemma cechCup80_gysin_omega_other {p q : ℕ} (hpq : PLift (p + q = 4 + 3))
    (h43 : ¬ (p = 4 ∧ q = 3)) (h52 : ¬ (p = 5 ∧ q = 2)) (h61 : ¬ (p = 6 ∧ q = 1))
    (α : Fin (q + 1) → Fin 80) :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_beta80.cechCup80_gysin_omega_other hpq h43 h52 h61 α

private lemma cechDiff_eq_zero_of_zero {p q : ℕ} {c : cechObj sU1xTK cov80.open_ p q}
    (hc : ∀ β : Fin (q + 1) → Fin 80, c β = 0) (α : Fin (q + 2) → Fin 80) :
    cechDiff sU1xTK cov80.open_ p q c α = 0 := by
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
    deRhamSecRes sU1xTK (opensInter_le_face cov80.open_ α i) p (c (α ∘ i.succAbove)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hc (α ∘ i.succAbove), map_zero, smul_zero]

/-- **Exact Cochain-Level Cup Identity on `cov80`:**
`cechCup gysin80 omega80 + totD 6 beta80 = (refinementMap cov20 cov80).f 7 lambda3Cocycle`. -/
private lemma cechCup_gysin80_omega80_add_totD_beta80_43 :
    (cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80) 4 3 ⟨rfl⟩ =
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle :
        (cechDeRhamBicomplex sU1xTK cov80).totObj 7) 4 3 ⟨rfl⟩ := by
  funext α
  let k0 := idxK (e80.symm (α 0)).2
  let W := opensInter cov80.open_ α
  have hk0 : W ≤ rectOpen k0 := (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
  have ua2 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 2).trans (open80_le_preimage_cov16 _))
  have ua3 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 3).trans (open80_le_preimage_cov16 _))
  have h33 : beta80 3 3 ⟨rfl⟩ α = 0 := beta80_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
  have href := refinementMap_apply_80_20 7 4 3 ⟨rfl⟩ lambda3Cocycle α
  change cechCup sU1xTK cov80 4 3 gysin80 omega80 4 3 ⟨rfl⟩ α +
      (deRhamDiff K (Sec sU1xTK W) 3 (beta80 3 3 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (4 : ℕ) • cechDiff sU1xTK cov80.open_ 4 2 (beta80 4 2 ⟨rfl⟩) α) =
    (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle 4 3 ⟨rfl⟩ α
  rw [cechCup80_gysin_omega_43 α, h33, map_zero, zero_add,
    show (-1 : ℤ) ^ (4 : ℕ) = 1 by decide, one_zsmul, href]
  have hRHS : deRhamSecRes sU1xTK
      (show opensInter cov80.open_ α ≤ opensInter cov20.open_ (ρ80_20 ∘ α) from
        le_iInf fun m => (opensInter_le cov80.open_ α m).trans (hρ80_20 (α m))) 4
      (lambda3Cocycle 4 3 ⟨rfl⟩ (ρ80_20 ∘ α)) =
      dtMulOmegaTK4 k0 hk0 (lambda3Scalar k0 hk0
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 (e80.symm (α 3)).1) := by
    unfold lambda3Cocycle
    rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
    rw [dtMulOmegaTK4_res]
    have he0 : ∀ m : Fin 4, e20.symm (ρ80_20 (α m)) = ((e80.symm (α m)).1, idxK (e80.symm (α m)).2) :=
      fun m => Equiv.symm_apply_apply e20 _
    let W' := opensInter cov20.open_ (ρ80_20 ∘ α)
    let k' := (e20.symm ((ρ80_20 ∘ α) 0)).2
    have hk' : W' ≤ rectOpen k' := (opensInter_le cov20.open_ (ρ80_20 ∘ α) 0).trans (open20_le_rectOpen _)
    have hW_le' : W ≤ W' := le_iInf fun m => (opensInter_le cov80.open_ α m).trans (hρ80_20 (α m))
    have hres_l : secRes sU1xTK hW_le' (lambda3Scalar k' hk'
        (e20.symm ((ρ80_20 ∘ α) 0)).1 (e20.symm ((ρ80_20 ∘ α) 1)).1
        (e20.symm ((ρ80_20 ∘ α) 2)).1 (e20.symm ((ρ80_20 ∘ α) 3)).1) =
        lambda3Scalar k' (hW_le'.trans hk')
          (e20.symm ((ρ80_20 ∘ α) 0)).1 (e20.symm ((ρ80_20 ∘ α) 1)).1
          (e20.symm ((ρ80_20 ∘ α) 2)).1 (e20.symm ((ρ80_20 ∘ α) 3)).1 := by
      dsimp only [lambda3Scalar]
      have huf : ∀ m : Fin 4, IsUnit ((secRes sU1xTK hk' ∘ fRect k') (e20.symm ((ρ80_20 ∘ α) m)).1.castSucc) := fun m => by
        have hu := isUnit_cov6Gen_on_inter hk'
          (by rw [open24_castSucc_eq_open20]; exact opensInter_le cov20.open_ (ρ80_20 ∘ α) m)
        have hgen : cov6Gen (fRect k') (q5Rect k') (e20.symm ((ρ80_20 ∘ α) m)).1.castSucc =
            fRect k' (e20.symm ((ρ80_20 ∘ α) m)).1.castSucc := by
          generalize (e20.symm ((ρ80_20 ∘ α) m)).1 = r; fin_cases r <;> rfl
        change IsUnit (secRes sU1xTK hk' (fRect k' (e20.symm ((ρ80_20 ∘ α) m)).1.castSucc))
        rw [← hgen]; exact hu
      rw [map_mul, lambda3_map (secRes sU1xTK hW_le') _ _ (huf 0) (huf 1) (huf 2) (huf 3)]
      have hcomp : ∀ x, secRes sU1xTK hW_le' (secRes sU1xTK hk' x) = secRes sU1xTK (hW_le'.trans hk') x :=
        fun x => AlgHom.congr_fun (secRes_comp sU1xTK hW_le' hk') x
      have hcf : (secRes sU1xTK hW_le' ∘ (secRes sU1xTK hk' ∘ fRect k')) =
          (secRes sU1xTK (hW_le'.trans hk') ∘ fRect k') := funext fun m => hcomp (fRect k' m)
      have hcft : (secRes sU1xTK hW_le' ∘ (secRes sU1xTK hk' ∘ ftRect k')) =
          (secRes sU1xTK (hW_le'.trans hk') ∘ ftRect k') := funext fun m => hcomp (ftRect k' m)
      rw [hcomp, hcf, hcft]
    rw [hres_l, dtMulOmegaTK4_chart_change k0 k' hk0 (hW_le'.trans hk'),
      lambda3Scalar_chart_change k0 k' hk0 (hW_le'.trans hk')]
    simp only [Function.comp_apply, he0]
  have hface : ∀ i : Fin 4,
      deRhamSecRes sU1xTK (opensInter_le_face cov80.open_ α i) 4
        (beta80 4 2 ⟨rfl⟩ (α ∘ i.succAbove)) =
      dtMulOmegaTK4 k0 hk0
        (beta80Scalar k0 hk0
          (e80.symm (α (i.succAbove 0))).1 (e80.symm (α (i.succAbove 1))).1
          (e80.symm (α (i.succAbove 2))).1 (idxI (e80.symm (α (i.succAbove 2))).2)
          (isUnit_GRect_on_cov80 hk0
            ((opensInter_le cov80.open_ α (i.succAbove 2)).trans (open80_le_preimage_cov16 _)))) := by
    intro i
    unfold beta80
    rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
    rw [dtMulOmegaTK4_res]
    dsimp only [Function.comp_apply]
    let ki := idxK (e80.symm (α (i.succAbove 0))).2
    let Wi := opensInter cov80.open_ (α ∘ i.succAbove)
    have hWi : Wi ≤ rectOpen ki := (opensInter_le cov80.open_ (α ∘ i.succAbove) 0).trans (open80_le_rectOpen _)
    have hki : W ≤ rectOpen ki := (opensInter_le_face cov80.open_ α i).trans hWi
    have uki := isUnit_GRect_on_cov80 hki
      ((opensInter_le cov80.open_ α (i.succAbove 2)).trans (open80_le_preimage_cov16 _))
    have huf : ∀ m : Fin 3, IsUnit ((secRes sU1xTK hWi ∘ fRect ki) (e80.symm (α (i.succAbove m))).1.castSucc) := fun m => by
      have hle := (opensInter_le cov80.open_ (α ∘ i.succAbove) m).trans (open80_le_open20 _)
      have h1 := isUnit_cov6Gen_on_inter hWi (by rw [open24_castSucc_eq_open20]; exact hle)
      have hg : cov6Gen (fRect ki) (q5Rect ki) (e80.symm (α (i.succAbove m))).1.castSucc =
          fRect ki (e80.symm (α (i.succAbove m))).1.castSucc := by
        generalize (e80.symm (α (i.succAbove m))).1 = r; fin_cases r <;> rfl
      change IsUnit (secRes sU1xTK hWi (fRect ki (e80.symm (α (i.succAbove m))).1.castSucc))
      rw [← hg]; exact h1
    rw [beta80Scalar_res ki (opensInter_le_face cov80.open_ α i) hWi _ _ _ _ (huf 0) (huf 1) (huf 2) _ uki,
      dtMulOmegaTK4_chart_change k0 ki hk0 hki,
      beta80Scalar_chart_change k0 ki hk0 hki _ _ _ _ _ uki]
  rw [hRHS]
  change dtMulOmegaTK4 k0 hk0 _ +
      ∑ i : Fin 4, (-1 : ℤ) ^ i.1 • deRhamSecRes sU1xTK (opensInter_le_face cov80.open_ α i) 4
        (beta80 4 2 ⟨rfl⟩ (α ∘ i.succAbove)) = dtMulOmegaTK4 k0 hk0 _
  simp_rw [hface, ← dtMulOmegaTK4_zsmul]
  rw [← dtMulOmegaTK4_sum, ← dtMulOmegaTK4_add]
  congr 1
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
    pow_zero, pow_one, show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
    one_zsmul, neg_one_zsmul]
  have hsucc : ∀ (i : Fin 4) (j : Fin 3),
      i.succAbove j = ![
        ![(1 : Fin 4), 2, 3],
        ![(0 : Fin 4), 2, 3],
        ![(0 : Fin 4), 1, 3],
        ![(0 : Fin 4), 1, 2]] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [hsucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    beta80Scalar, lambda3Scalar]
  have hrel : (secRes sU1xTK hk0 ∘ fRect k0) 2 * (secRes sU1xTK hk0 ∘ fRect k0) 3 +
      (secRes sU1xTK hk0 ∘ fRect k0) 0 * (secRes sU1xTK hk0 ∘ fRect k0) 4 +
      (secRes sU1xTK hk0 ∘ fRect k0) 1 * (secRes sU1xTK hk0 ∘ fRect k0) 5 = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_add, fRect_rel, map_zero]
  have hdt : (secRes sU1xTK hk0 ∘ ftRect k0) 2 * (secRes sU1xTK hk0 ∘ fRect k0) 3 +
      (secRes sU1xTK hk0 ∘ fRect k0) 2 * (secRes sU1xTK hk0 ∘ ftRect k0) 3 +
      (secRes sU1xTK hk0 ∘ ftRect k0) 0 * (secRes sU1xTK hk0 ∘ fRect k0) 4 +
      (secRes sU1xTK hk0 ∘ fRect k0) 0 * (secRes sU1xTK hk0 ∘ ftRect k0) 4 +
      (secRes sU1xTK hk0 ∘ ftRect k0) 1 * (secRes sU1xTK hk0 ∘ fRect k0) 5 +
      (secRes sU1xTK hk0 ∘ fRect k0) 1 * (secRes sU1xTK hk0 ∘ ftRect k0) 5 = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_add, fRect_dt_rel, map_zero]
  have hds : ∀ s : Fin 5,
      (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 2 s * (secRes sU1xTK hk0 ∘ fRect k0) 3 +
      (secRes sU1xTK hk0 ∘ fRect k0) 2 * (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 3 s +
      (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 0 s * (secRes sU1xTK hk0 ∘ fRect k0) 4 +
      (secRes sU1xTK hk0 ∘ fRect k0) 0 * (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 4 s +
      (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 1 s * (secRes sU1xTK hk0 ∘ fRect k0) 5 +
      (secRes sU1xTK hk0 ∘ fRect k0) 1 * (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 5 s =
      (secRes sU1xTK hk0 ∘ GRect k0) s := fun s => by
    simp only [Function.comp_apply, ← map_mul, ← map_add, fRect_ds_rel]
  have hu : ∀ m : Fin 4, IsUnit ((secRes sU1xTK hk0 ∘ fRect k0) (e80.symm (α m)).1.castSucc) := fun m => by
    have hle := (opensInter_le cov80.open_ α m).trans (open80_le_open20 _)
    have h1 := isUnit_cov6Gen_on_inter hk0 (by rw [open24_castSucc_eq_open20]; exact hle)
    have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α m)).1.castSucc =
        fRect k0 (e80.symm (α m)).1.castSucc := by
      generalize (e80.symm (α m)).1 = r; fin_cases r <;> rfl
    change IsUnit (secRes sU1xTK hk0 (fRect k0 (e80.symm (α m)).1.castSucc))
    rw [← hg]; exact h1
  have hcech := cGysinA_cech (K := K) (fz := fun m s => secRes sU1xTK hk0 (fzRect k0 m s))
    (G := secRes sU1xTK hk0 ∘ GRect k0) hrel hdt hds (hu 0) (hu 1) (hu 2) (hu 3)
    (idxI (e80.symm (α 3)).2)
  dsimp only [Function.comp_apply] at hcech
  have hGa3 : ua3.unit⁻¹.1 * secRes sU1xTK hk0 (GRect k0 (idxI (e80.symm (α 3)).2)) = 1 :=
    ua3.val_inv_mul
  linear_combination
    (secRes sU1xTK hk0 (RRect k0) * ua3.unit⁻¹.1) * hcech +
    (lambda3 (K := K) (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0)
      (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 (e80.symm (α 3)).1 *
      secRes sU1xTK hk0 (RRect k0)) * hGa3

private lemma cechCup_gysin80_omega80_add_totD_beta80_52 :
    (cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80) 5 2 ⟨rfl⟩ =
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle :
        (cechDeRhamBicomplex sU1xTK cov80).totObj 7) 5 2 ⟨rfl⟩ := by
  funext α
  have hl : lambda3Cocycle 5 2 ⟨rfl⟩ (ρ80_20 ∘ α) = 0 :=
    lambda3Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) _
  have hbc : cechDiff sU1xTK cov80.open_ 5 1 (beta80 5 1 ⟨rfl⟩) α = 0 :=
    cechDiff_eq_zero_of_zero (beta80_apply_eq_zero_of_ne ⟨rfl⟩ (by decide)) α
  have href := refinementMap_apply_80_20 7 5 2 ⟨rfl⟩ lambda3Cocycle α
  change cechCup sU1xTK cov80 4 3 gysin80 omega80 5 2 ⟨rfl⟩ α +
      (deRhamDiff K (Sec sU1xTK (opensInter cov80.open_ α)) 4 (beta80 4 2 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (5 : ℕ) • cechDiff sU1xTK cov80.open_ 5 1 (beta80 5 1 ⟨rfl⟩) α) =
    (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle 5 2 ⟨rfl⟩ α
  rw [cechCup80_gysin_omega_52 α, hbc, smul_zero, add_zero, zero_add, href, hl, map_zero]
  apply Subtype.ext
  change deRhamTotalDiff K _ _ = 0
  unfold beta80
  rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
  obtain ⟨g, hloc⟩ := cov80_opensInter_isLocalization α
  exact totDiff_dtMulOmegaTK4_of_isLocalization_cup (idxK (e80.symm (α 0)).2) ((opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)) g hloc _

private lemma cechCup_gysin80_omega80_add_totD_beta80_61 :
    (cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80) 6 1 ⟨rfl⟩ =
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle :
        (cechDeRhamBicomplex sU1xTK cov80).totObj 7) 6 1 ⟨rfl⟩ := by
  funext α
  have hl : lambda3Cocycle 6 1 ⟨rfl⟩ (ρ80_20 ∘ α) = 0 :=
    lambda3Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) _
  have hb1 : beta80 5 1 ⟨rfl⟩ α = 0 := beta80_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
  have hb2 : cechDiff sU1xTK cov80.open_ 6 0 (beta80 6 0 ⟨rfl⟩) α = 0 :=
    cechDiff_eq_zero_of_zero (beta80_apply_eq_zero_of_ne ⟨rfl⟩ (by decide)) α
  have href := refinementMap_apply_80_20 7 6 1 ⟨rfl⟩ lambda3Cocycle α
  change cechCup sU1xTK cov80 4 3 gysin80 omega80 6 1 ⟨rfl⟩ α +
      (deRhamDiff K (Sec sU1xTK (opensInter cov80.open_ α)) 5 (beta80 5 1 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (6 : ℕ) • cechDiff sU1xTK cov80.open_ 6 0 (beta80 6 0 ⟨rfl⟩) α) =
    (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle 6 1 ⟨rfl⟩ α
  rw [cechCup80_gysin_omega_61 α, hb1, hb2, map_zero, smul_zero, add_zero, add_zero, href, hl, map_zero]

private lemma cechCup_gysin80_omega80_add_totD_beta80_zero_succ (q' : ℕ)
    (hpq : PLift (0 + (q' + 1) = 7)) :
    (cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80) 0 (q' + 1) hpq =
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle :
        (cechDeRhamBicomplex sU1xTK cov80).totObj 7) 0 (q' + 1) hpq := by
  have hpq' : 0 + (q' + 1) = 7 := hpq.down
  funext α
  have hc0 := cechCup80_gysin_omega_other hpq (by omega) (by omega) (by omega) α
  have hl : lambda3Cocycle 0 (q' + 1) hpq (ρ80_20 ∘ α) = 0 :=
    lambda3Cocycle_apply_eq_zero_of_ne hpq (by omega) _
  have hbc : cechDiff sU1xTK cov80.open_ 0 q' (beta80 0 q' ⟨by omega⟩) α = 0 :=
    cechDiff_eq_zero_of_zero (beta80_apply_eq_zero_of_ne ⟨by omega⟩ (by omega)) α
  have href := refinementMap_apply_80_20 7 0 (q' + 1) hpq lambda3Cocycle α
  change cechCup sU1xTK cov80 4 3 gysin80 omega80 0 (q' + 1) hpq α +
      ((0 : deRhamModule K (Sec sU1xTK (opensInter cov80.open_ α)) 0) +
        (-1 : ℤ) ^ (0 : ℕ) • cechDiff sU1xTK cov80.open_ 0 q' (beta80 0 q' ⟨by omega⟩) α) =
    (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle 0 (q' + 1) hpq α
  rw [hc0, hbc, smul_zero, add_zero, add_zero, href, hl, map_zero]

private lemma cechCup_gysin80_omega80_add_totD_beta80_succ_zero (p' : ℕ)
    (hpq : PLift (p' + 1 + 0 = 7)) :
    (cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80) (p' + 1) 0 hpq =
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle :
        (cechDeRhamBicomplex sU1xTK cov80).totObj 7) (p' + 1) 0 hpq := by
  have hpq' : p' + 1 + 0 = 7 := hpq.down
  funext α
  have hc0 := cechCup80_gysin_omega_other hpq (by omega) (by omega) (by omega) α
  have hl : lambda3Cocycle (p' + 1) 0 hpq (ρ80_20 ∘ α) = 0 :=
    lambda3Cocycle_apply_eq_zero_of_ne hpq (by omega) _
  have hb : beta80 p' 0 ⟨by omega⟩ α = 0 :=
    beta80_apply_eq_zero_of_ne ⟨by omega⟩ (by omega) α
  have href := refinementMap_apply_80_20 7 (p' + 1) 0 hpq lambda3Cocycle α
  change cechCup sU1xTK cov80 4 3 gysin80 omega80 (p' + 1) 0 hpq α +
      (deRhamDiff K (Sec sU1xTK (opensInter cov80.open_ α)) p' (beta80 p' 0 ⟨by omega⟩ α) + 0) =
    (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle (p' + 1) 0 hpq α
  rw [hc0, hb, map_zero, add_zero, add_zero, href, hl, map_zero]

private lemma cechCup_gysin80_omega80_add_totD_beta80_succ_succ (p' q' : ℕ)
    (hpq : PLift (p' + 1 + (q' + 1) = 7))
    (h43 : ¬ (p' + 1 = 4 ∧ q' + 1 = 3)) (h52 : ¬ (p' + 1 = 5 ∧ q' + 1 = 2))
    (h61 : ¬ (p' + 1 = 6 ∧ q' + 1 = 1)) :
    (cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80) (p' + 1) (q' + 1) hpq =
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle :
        (cechDeRhamBicomplex sU1xTK cov80).totObj 7) (p' + 1) (q' + 1) hpq := by
  have hpq' : p' + 1 + (q' + 1) = 7 := hpq.down
  funext α
  have hc0 := cechCup80_gysin_omega_other hpq h43 h52 h61 α
  have hl : lambda3Cocycle (p' + 1) (q' + 1) hpq (ρ80_20 ∘ α) = 0 :=
    lambda3Cocycle_apply_eq_zero_of_ne hpq h43 _
  have h1 : ¬ (p' = 4 ∧ q' + 1 = 2) := fun h => h52 ⟨by omega, h.2⟩
  have h2 : ¬ (p' + 1 = 4 ∧ q' = 2) := fun h => h43 ⟨h.1, by omega⟩
  have hb1 : beta80 p' (q' + 1) ⟨by omega⟩ α = 0 := beta80_apply_eq_zero_of_ne ⟨by omega⟩ h1 α
  have hb2c : cechDiff sU1xTK cov80.open_ (p' + 1) q' (beta80 (p' + 1) q' ⟨by omega⟩) α = 0 :=
    cechDiff_eq_zero_of_zero (beta80_apply_eq_zero_of_ne ⟨by omega⟩ h2) α
  have href := refinementMap_apply_80_20 7 (p' + 1) (q' + 1) hpq lambda3Cocycle α
  change cechCup sU1xTK cov80 4 3 gysin80 omega80 (p' + 1) (q' + 1) hpq α +
      (deRhamDiff K (Sec sU1xTK (opensInter cov80.open_ α)) p' (beta80 p' (q' + 1) ⟨by omega⟩ α) +
        (-1 : ℤ) ^ (p' + 1) • cechDiff sU1xTK cov80.open_ (p' + 1) q' (beta80 (p' + 1) q' ⟨by omega⟩) α) =
    (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle (p' + 1) (q' + 1) hpq α
  rw [hc0, hb1, hb2c, map_zero, smul_zero, add_zero, add_zero, href, hl, map_zero]

theorem cechCup_gysin80_omega80_add_totD_beta80 :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80 =
      (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle := by
  funext p q hpq
  have hpq' : p + q = 7 := hpq.down
  by_cases h43 : p = 4 ∧ q = 3
  · rcases h43 with ⟨rfl, rfl⟩
    exact cechCup_gysin80_omega80_add_totD_beta80_43
  · by_cases h52 : p = 5 ∧ q = 2
    · rcases h52 with ⟨rfl, rfl⟩
      exact cechCup_gysin80_omega80_add_totD_beta80_52
    · by_cases h61 : p = 6 ∧ q = 1
      · rcases h61 with ⟨rfl, rfl⟩
        exact cechCup_gysin80_omega80_add_totD_beta80_61
      · cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' => exact cechCup_gysin80_omega80_add_totD_beta80_zero_succ q' hpq
        | succ p' =>
          cases q with
          | zero => exact cechCup_gysin80_omega80_add_totD_beta80_succ_zero p' hpq
          | succ q' => exact cechCup_gysin80_omega80_add_totD_beta80_succ_succ p' q' hpq h43 h52 h61

end FptGysinBindCup

end

theorem solution : FptGysinBindCup.GysinBindCupIdBundle where
  cechCup_gysin80_omega80_add_totD_beta80 := FptGysinBindCup.cechCup_gysin80_omega80_add_totD_beta80
