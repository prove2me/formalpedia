-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_main
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:00:08.872948+00:00
-- url     : https://prove2.me/submissions/94ec4e3c-2c4e-46a6-b4c1-98ab25d62bd4

import Definitions.hex_86.hex_7e.Def_HodgeComputerFPT_PurityThreefold_Core
import Definitions.hex_d3.hex_d4.Def_HodgeComputerFPT_PurityThreefold_Ramified
import Theorems.hex_aa.hex_48.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_ramSmooth
import Theorems.hex_b8.hex_ad.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_dehom

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open FptNormContactMap
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section GlobalMainProof

variable {K : Type u} [Field K]

private theorem specSupportVanishes_cyclicAffine3_of_smooth [CharZero K]
    {h f g : MvPolynomial (Fin 3) K} (hfg : IsRelPrime f g) (hhg : IsRelPrime h g)
    (hsmooth : (1 : CyclicAffine3 K (mvPoly3Equiv K h)) ∈
      Ideal.span (Set.range
        ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K h),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 h)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 h)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 h))])) :
    let h3 := mvPoly3Equiv K h
    SpecSupportVanishes K (CyclicAffine3 K h3)
      ![CyclicAffine3.ofBase (mvPoly3Equiv K (h * f)),
        CyclicAffine3.ofBase (mvPoly3Equiv K g)] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramSmooth.{u}).specSupportVanishes_cyclicAffine3_of_smooth hfg hhg hsmooth

private theorem isRelPrime_dehomog {F G : MvPolynomial (Fin 4) K} {dF dG : ℕ}
    (hF : F.IsHomogeneous dF) (hG : G.IsHomogeneous dG) (hFG : IsRelPrime F G) (k : Fin 4) :
    IsRelPrime (dehomog k F) (dehomog k G) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_dehom.{u}).isRelPrime_dehomog hF hG hFG k

private lemma smooth_dehomog_cyclicAffine3 {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) (k : Fin 4) :
    let Hk := dehomog k H
    (1 : CyclicAffine3 K (mvPoly3Equiv K Hk)) ∈
      Ideal.span (Set.range
        ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K Hk),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 Hk)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 Hk)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 Hk))]) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_dehom.{u}).smooth_dehomog_cyclicAffine3 hH hSmooth k

section ChartEquiv

variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (k : Fin 4)

private lemma ofBase_homog_mem_grade {d : ℕ} {P : MvPolynomial (Fin 4) K} (hP : P.IsHomogeneous d) :
    CyclicGradRing.ofBase (H := H) P ∈ CyclicGradRing.grade K H d := by
  refine ⟨hP, ?_, ?_⟩
  · change (if 2 ≤ d then (0 : MvPolynomial (Fin 4) K).IsHomogeneous (d - 2) else (0 : MvPolynomial (Fin 4) K) = 0)
    split_ifs
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · rfl
  · change (if 4 ≤ d then (0 : MvPolynomial (Fin 4) K).IsHomogeneous (d - 4) else (0 : MvPolynomial (Fin 4) K) = 0)
    split_ifs
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · rfl

private lemma uGen_mem_grade2 :
    (CyclicGradRing.uGen (K := K) (H := H)) ∈ CyclicGradRing.grade K H 2 := by
  refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · change (if 2 ≤ 2 then (1 : MvPolynomial (Fin 4) K).IsHomogeneous (2 - 2) else _)
    simp only [le_refl, ↓reduceIte, tsub_self]
    simpa using MvPolynomial.isHomogeneous_C (Fin 4) (1 : K)
  · change (if 4 ≤ 2 then _ else (0 : MvPolynomial (Fin 4) K) = 0)
    simp

private lemma mk_mul_algebraMap_pow {A : Type u} [CommRing A] (f : A) (n : ℕ) (z : A)
    (hmem : f ^ n ∈ Submonoid.powers f) :
    Localization.mk z (⟨f ^ n, hmem⟩ : Submonoid.powers f) *
      algebraMap A (Localization.Away f) (f ^ n) =
      algebraMap A (Localization.Away f) z := by
  change Localization.mk z ⟨f ^ n, hmem⟩ * Localization.mk (f ^ n) 1 = Localization.mk z 1
  rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by change 1 * (1 * (z * f ^ n)) = 1 * (f ^ n * z); ring⟩

/-- `K`-algebra structure on `HomogeneousLocalization.Away (CyclicGradRing.grade K H) x_k` matching
`sTH` via `cyclicZeroEquiv K hH`. -/
@[instance_reducible]
def awayChartAlgebra :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  ((HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H) _).comp
    (cyclicZeroEquiv K hH).toRingHom).toAlgebra

private def homLocValHom {ι A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [AddCommMonoid ι] [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜] (x : Submonoid A) :
    HomogeneousLocalization 𝒜 x →+* Localization x where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

private def chartYHom :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    MvPolynomial (Fin 3) K →ₐ[K]
      HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  MvPolynomial.aeval fun j : Fin 3 =>
    HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
      (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k)) 1
      (CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)))
      (by simpa using ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K (k.succAbove j)))

private lemma chartYHom_dehomog {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    chartYHom hH k (dehomog k P) =
      HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
        (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k)) d
        (CyclicGradRing.ofBase P)
        (by simpa using ofBase_homog_mem_grade (H := H) hP) := by
  classical
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let _ : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  let 𝒜 := CyclicGradRing.grade K H
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have hxk : xk ∈ 𝒜 1 := ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
  let A_loc := HomogeneousLocalization.Away 𝒜 xk
  let yj : Fin 3 → A_loc := fun j =>
    HomogeneousLocalization.Away.mk 𝒜 hxk 1
      (CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)))
      (by simpa using ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K (k.succAbove j)))
  have hval_C : ∀ c : K, (algebraMap K A_loc c).val =
      Localization.mk (CyclicGradRing.ofBase (MvPolynomial.C c)) (1 : Submonoid.powers xk) := fun _ => rfl
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk]
  have hmul_eq : ∀ z : Localization.Away xk,
      z * algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ d) =
        algebraMap (CyclicGradRing K H) (Localization.Away xk) (CyclicGradRing.ofBase P) →
      z = Localization.mk (CyclicGradRing.ofBase P) (⟨xk ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers xk) := fun z hz => by
    have hu : IsUnit (algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ d)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit xk).pow d
    exact hu.mul_right_cancel (hz.trans (mk_mul_algebraMap_pow xk d _ _).symm)
  apply hmul_eq
  change (homLocValHom 𝒜 (Submonoid.powers xk)) (chartYHom hH k (dehomog k P)) *
      algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ d) = _
  conv_lhs => rw [P.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  have hsplit : m k + ∑ j : Fin 3, m (k.succAbove j) = d := by
    rw [← Fin.sum_univ_succAbove _ k]; exact hdeg
  have hde_m : dehomog k (MvPolynomial.monomial m (P.coeff m)) =
      MvPolynomial.C (P.coeff m) * ∏ j : Fin 3, MvPolynomial.X j ^ m (k.succAbove j) := by
    rw [dehomog, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succAbove _ k]
    simp [MvPolynomial.C_eq_smul_one]
  rw [hde_m, map_mul, map_prod, map_mul, map_prod]
  have hyC : (homLocValHom 𝒜 (Submonoid.powers xk)) (chartYHom hH k (MvPolynomial.C (P.coeff m))) =
      algebraMap (CyclicGradRing K H) (Localization.Away xk)
        (CyclicGradRing.ofBase (MvPolynomial.C (P.coeff m))) := by
    change (chartYHom hH k (MvPolynomial.C (P.coeff m))).val = _
    dsimp only [chartYHom]
    rw [MvPolynomial.aeval_C]
    exact (hval_C _).trans (Localization.mk_one_eq_algebraMap _)
  have hyPow : ∀ j : Fin 3,
      (homLocValHom 𝒜 (Submonoid.powers xk)) (chartYHom hH k (MvPolynomial.X j ^ m (k.succAbove j))) =
      Localization.mk (CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)) ^ m (k.succAbove j))
        (⟨xk ^ m (k.succAbove j), (CyclicAffine3.powEl xk (m (k.succAbove j))).2⟩ :
          Submonoid.powers xk) := fun j => by
    change (chartYHom hH k (MvPolynomial.X j ^ m (k.succAbove j))).val = _
    rw [map_pow, HomogeneousLocalization.val_pow]
    dsimp only [chartYHom]
    rw [MvPolynomial.aeval_X]
    change (yj j).val ^ _ = _
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_pow]
    exact congrArg (Localization.mk _)
      (Subtype.ext (by change (xk ^ 1) ^ _ = _; rw [pow_one]))
  rw [hyC]
  simp_rw [hyPow]
  rw [← hsplit, pow_add, map_mul, ← Finset.prod_pow_eq_pow_sum, map_prod]
  rw [mul_assoc, mul_left_comm (∏ j : Fin 3, _), ← Finset.prod_mul_distrib]
  have hcancel : ∀ j : Fin 3,
      Localization.mk (CyclicGradRing.ofBase (H := H) (MvPolynomial.X (k.succAbove j)) ^ m (k.succAbove j))
        (⟨xk ^ m (k.succAbove j), (CyclicAffine3.powEl xk (m (k.succAbove j))).2⟩ :
          Submonoid.powers xk) *
        algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ m (k.succAbove j)) =
      algebraMap (CyclicGradRing K H) (Localization.Away xk)
        (CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)) ^ m (k.succAbove j)) := fun j =>
    mk_mul_algebraMap_pow xk (m (k.succAbove j)) _ _
  simp_rw [hcancel]
  rw [← map_prod, ← map_mul, ← map_mul]
  refine congrArg (algebraMap (CyclicGradRing K H) (Localization.Away xk)) ?_
  rw [mul_comm (xk ^ m k), ← mul_assoc]
  have hmon_eq : CyclicGradRing.ofBase (H := H) (MvPolynomial.C (P.coeff m)) *
      (∏ j : Fin 3, CyclicGradRing.ofBase (MvPolynomial.X (k.succAbove j)) ^ m (k.succAbove j)) *
      xk ^ m k = CyclicGradRing.ofBase (MvPolynomial.monomial m (P.coeff m)) := by
    simp only [xk, ← map_pow, ← map_prod, ← map_mul]
    refine congrArg CyclicGradRing.ofBase ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succAbove _ k]
    ring
  rw [hmon_eq]

private def chartEvalRingHom :
    CyclicGradRing K H →+* CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) where
  toFun z :=
    ⟨mvPoly3Equiv K (dehomog k z.p0), mvPoly3Equiv K (dehomog k z.p1),
     mvPoly3Equiv K (dehomog k z.p2)⟩
  map_one' := by apply CyclicAffine3.ext <;> simp
  map_zero' := by apply CyclicAffine3.ext <;> simp
  map_add' a b := by apply CyclicAffine3.ext <;> simp
  map_mul' a b := by
    apply CyclicAffine3.ext <;>
      simp [CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2,
        CyclicAffine3.mul_p0, CyclicAffine3.mul_p1, CyclicAffine3.mul_p2,
        map_sub, map_add, map_mul]

private lemma cyclic_alg_mul_eq {S : Type*} [CommRing S] (x0 x1 x2 y0 y1 y2 h u : S)
    (hu : u ^ 3 = -h) :
    (x0 * y0 - h * (x1 * y2 + x2 * y1)) +
      (x0 * y1 + x1 * y0 - h * (x2 * y2)) * u +
      (x0 * y2 + x1 * y1 + x2 * y0) * u ^ 2 =
    (x0 + x1 * u + x2 * u ^ 2) * (y0 + y1 * u + y2 * u ^ 2) := by
  linear_combination (-(x1 * y2 + x2 * y1) - x2 * y2 * u) * hu

private lemma chartEvalRingHom_xk_eq_one :
    chartEvalRingHom (H := H) k (CyclicGradRing.ofBase (MvPolynomial.X k)) = 1 := by
  apply CyclicAffine3.ext <;> simp [chartEvalRingHom, CyclicGradRing.ofBase]

private def chartInvFun :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) →+*
      CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  let heval_xk : IsUnit (chartEvalRingHom (H := H) k xk) :=
    chartEvalRingHom_xk_eq_one (H := H) k ▸ isUnit_one
  (IsLocalization.Away.lift xk heval_xk).comp
    (homLocValHom (CyclicGradRing.grade K H) (Submonoid.powers xk))

private lemma chartInvFun_mk (n : ℕ) (z : CyclicGradRing K H)
    (hz : z ∈ CyclicGradRing.grade K H (n • 1)) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    chartInvFun hH k (HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
        (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k)) n z hz) =
      chartEvalRingHom (H := H) k z := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have heval_xk1 : chartEvalRingHom (H := H) k xk = 1 := chartEvalRingHom_xk_eq_one (H := H) k
  have heval_xk : IsUnit (chartEvalRingHom (H := H) k xk) := heval_xk1 ▸ isUnit_one
  let liftLoc : Localization.Away xk →+* CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) :=
    IsLocalization.Away.lift xk heval_xk
  change liftLoc (Localization.mk z (⟨xk ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xk)) =
    chartEvalRingHom (H := H) k z
  have hxk1 : liftLoc (algebraMap (CyclicGradRing K H) (Localization.Away xk) (xk ^ n)) = 1 := by
    rw [IsLocalization.Away.lift_eq xk heval_xk, map_pow, heval_xk1, one_pow]
  have hmul := mk_mul_algebraMap_pow xk n z ⟨n, rfl⟩
  have h0 := congrArg liftLoc hmul
  rw [map_mul, hxk1, mul_one, IsLocalization.Away.lift_eq xk heval_xk] at h0
  exact h0

private lemma chartInvFun_chartYHom (p : MvPolynomial (Fin 3) K) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    chartInvFun hH k (chartYHom hH k p) = CyclicAffine3.ofBase (mvPoly3Equiv K p) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let _ : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  let 𝒜 := CyclicGradRing.grade K H
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have hxk : xk ∈ 𝒜 1 := ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
  let A_loc := HomogeneousLocalization.Away 𝒜 xk
  induction p using MvPolynomial.induction_on with
  | C c =>
    dsimp only [chartYHom]
    rw [MvPolynomial.aeval_C]
    have hC : algebraMap K A_loc c =
        HomogeneousLocalization.Away.mk 𝒜 hxk 0 (CyclicGradRing.ofBase (MvPolynomial.C c))
          (by simpa using ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_C (Fin 4) c)) := rfl
    rw [hC, chartInvFun_mk]
    apply CyclicAffine3.ext <;> simp [chartEvalRingHom, CyclicGradRing.ofBase]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]
    refine congrArg (CyclicAffine3.ofBase (mvPoly3Equiv K a) * ·) ?_
    dsimp only [chartYHom]
    rw [MvPolynomial.aeval_X, chartInvFun_mk]
    apply CyclicAffine3.ext <;> simp [chartEvalRingHom, CyclicGradRing.ofBase]

private lemma chartRightInv :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    let uk : HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) :=
      HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
        (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k)) 2 CyclicGradRing.uGen
        (by simpa using uGen_mem_grade2 (K := K) (H := H))
    ∀ w : HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)),
      let x := chartInvFun hH k w
      chartYHom hH k ((mvPoly3Equiv K).symm x.p0) +
        chartYHom hH k ((mvPoly3Equiv K).symm x.p1) * uk +
        chartYHom hH k ((mvPoly3Equiv K).symm x.p2) * uk ^ 2 = w := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let _ : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  let 𝒜 := CyclicGradRing.grade K H
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have hxk : xk ∈ 𝒜 1 := ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
  let A_loc := HomogeneousLocalization.Away 𝒜 xk
  let uk : A_loc :=
    HomogeneousLocalization.Away.mk 𝒜 hxk 2 CyclicGradRing.uGen
      (by simpa using uGen_mem_grade2 (K := K) (H := H))
  dsimp only
  intro w
  obtain ⟨n, z, hz, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hxk w
  rw [chartInvFun_mk]
  change chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k z.p0))) +
      chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k z.p1))) * uk +
      chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k z.p2))) * uk ^ 2 =
    HomogeneousLocalization.Away.mk 𝒜 hxk n z hz
  simp only [(mvPoly3Equiv K).symm_apply_apply]
  have hz_mem : z ∈ 𝒜 n := by simpa using hz
  have hp0 : chartYHom hH k (dehomog k z.p0) =
      HomogeneousLocalization.Away.mk 𝒜 hxk n (CyclicGradRing.ofBase z.p0)
        (by simpa using ofBase_homog_mem_grade hz_mem.1) :=
    chartYHom_dehomog hH k z.p0 hz_mem.1
  have hp1 : (chartYHom hH k (dehomog k z.p1) * uk).val =
      Localization.mk (CyclicGradRing.ofBase z.p1 * CyclicGradRing.uGen)
        (⟨xk ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xk) := by
    by_cases h2 : 2 ≤ n
    · have h1m : z.p1.IsHomogeneous (n - 2) := by simpa [h2] using hz_mem.2.1
      rw [HomogeneousLocalization.val_mul, chartYHom_dehomog hH k z.p1 h1m,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul]
      exact congrArg (Localization.mk _)
        (Subtype.ext (by
          change xk ^ (n - 2) * xk ^ 2 = xk ^ n
          rw [← pow_add, show n - 2 + 2 = n by omega]))
    · have h1z : z.p1 = 0 := by simpa [h2] using hz_mem.2.1
      rw [h1z, map_zero, map_zero, zero_mul, HomogeneousLocalization.val_zero,
        map_zero, zero_mul]
      exact (Localization.mk_zero _).symm
  have hp2 : (chartYHom hH k (dehomog k z.p2) * uk ^ 2).val =
      Localization.mk (CyclicGradRing.ofBase z.p2 * CyclicGradRing.uGen ^ 2)
        (⟨xk ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xk) := by
    by_cases h4 : 4 ≤ n
    · have h2m : z.p2.IsHomogeneous (n - 4) := by simpa [h4] using hz_mem.2.2
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
        chartYHom_dehomog hH k z.p2 h2m, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul]
      exact congrArg (Localization.mk _)
        (Subtype.ext (by
          change xk ^ (n - 4) * (xk ^ 2) ^ 2 = xk ^ n
          rw [← pow_mul, ← pow_add, show n - 4 + 2 * 2 = n by omega]))
    · have h2z : z.p2 = 0 := by simpa [h4] using hz_mem.2.2
      rw [h2z, map_zero, map_zero, zero_mul, HomogeneousLocalization.val_zero,
        map_zero, zero_mul]
      exact (Localization.mk_zero _).symm
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_add, hp0,
    HomogeneousLocalization.Away.val_mk, hp1, hp2, Localization.add_mk_self,
    Localization.add_mk_self, HomogeneousLocalization.Away.val_mk]
  refine congrArg (fun a => Localization.mk a (⟨xk ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xk)) ?_
  apply CyclicGradRing.ext <;>
    simp [CyclicGradRing.ofBase, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]

/-- Explicit `K`-algebra equivalence between `CyclicAffine3 K (mvPoly3Equiv K (dehomog k H))` and
the degree-0 homogeneous localization `(CyclicGradRing.grade K H)_{(ofBase (X k))}`. -/
def chartEquiv :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) ≃ₐ[K]
      HomogeneousLocalization.Away (CyclicGradRing.grade K H)
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) := by
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  let 𝒜 := CyclicGradRing.grade K H
  let xk : CyclicGradRing K H := CyclicGradRing.ofBase (MvPolynomial.X k)
  have hxk : xk ∈ 𝒜 1 := ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
  let A_loc := HomogeneousLocalization.Away 𝒜 xk
  let uk : A_loc :=
    HomogeneousLocalization.Away.mk 𝒜 hxk 2 CyclicGradRing.uGen
      (by simpa using uGen_mem_grade2 (K := K) (H := H))
  let yHom : MvPolynomial (Fin 3) K →ₐ[K] A_loc := chartYHom hH k
  let bHom : Poly3 K →ₐ[K] A_loc := yHom.comp (mvPoly3Equiv K).symm.toAlgHom
  have huk_cube : uk ^ 3 = -(bHom (mvPoly3Equiv K (dehomog k H))) := by
    have hH_eq : bHom (mvPoly3Equiv K (dehomog k H)) =
        HomogeneousLocalization.Away.mk 𝒜 hxk 6 (CyclicGradRing.ofBase H)
          (by simpa using ofBase_homog_mem_grade hH) := by
      change yHom ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k H))) = _
      rw [(mvPoly3Equiv K).symm_apply_apply]
      exact chartYHom_dehomog hH k H hH
    rw [hH_eq]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.val_neg,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_pow, Localization.neg_mk, CyclicGradRing.uGen_cube]
    exact congrArg (Localization.mk _)
      (Subtype.ext (by change (xk ^ 2) ^ 3 = xk ^ 6; ring))
  let toFun : CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)) → A_loc := fun x =>
    bHom x.p0 + bHom x.p1 * uk + bHom x.p2 * uk ^ 2
  have hinv_bHom : ∀ q : Poly3 K, chartInvFun hH k (bHom q) = CyclicAffine3.ofBase q := fun q => by
    obtain ⟨p, rfl⟩ := (mvPoly3Equiv K).surjective q
    change chartInvFun hH k (chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K p))) = _
    rw [(mvPoly3Equiv K).symm_apply_apply]
    exact chartInvFun_chartYHom hH k p
  have hinv_uk : chartInvFun hH k uk = CyclicAffine3.uGen := by
    rw [chartInvFun_mk]
    apply CyclicAffine3.ext <;> simp [chartEvalRingHom, CyclicGradRing.uGen]
  have hleft : ∀ x : CyclicAffine3 K (mvPoly3Equiv K (dehomog k H)),
      chartInvFun hH k (toFun x) = x := fun x => by
    dsimp only [toFun]
    rw [map_add, map_add, map_mul, map_mul, map_pow, hinv_bHom, hinv_bHom, hinv_bHom, hinv_uk,
      ← x.eq_decomp]
  exact
    { toFun := toFun
      invFun := chartInvFun hH k
      left_inv := hleft
      right_inv := chartRightInv hH k
      map_add' := fun x y => by dsimp only [toFun]; simp only [CyclicAffine3.add_p0,
        CyclicAffine3.add_p1, CyclicAffine3.add_p2, map_add]; ring
      map_mul' := fun x y => by
        dsimp only [toFun]
        have hbsub : ∀ p q : Poly3 K, bHom (p - q) = bHom p - bHom q := fun p q => by
          have hpq : p - q = p + -q := sub_eq_add_neg p q
          have hnq : bHom (-q) + bHom q = 0 := by
            rw [← map_add, show -q + q = 0 by ring, map_zero]
          rw [hpq, map_add, eq_neg_of_add_eq_zero_left hnq, ← sub_eq_add_neg]
        simp only [CyclicAffine3.mul_p0, CyclicAffine3.mul_p1, CyclicAffine3.mul_p2,
          hbsub, map_add, map_mul]
        exact cyclic_alg_mul_eq _ _ _ _ _ _ _ _ huk_cube
      commutes' := fun c => by
        dsimp only [toFun]
        have h0 : bHom (algebraMap K (Poly3 K) c) = algebraMap K A_loc c := bHom.commutes c
        change bHom (algebraMap K (Poly3 K) c) + bHom 0 * uk + bHom 0 * uk ^ 2 = _
        rw [h0, map_zero, zero_mul, zero_mul, add_zero, add_zero] }

lemma chartEquiv_dehomog_homog {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    letI : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    chartEquiv hH k (CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k P))) =
      HomogeneousLocalization.Away.isLocalizationElem
        (ofBase_homog_mem_grade (H := H) (MvPolynomial.isHomogeneous_X K k))
        (ofBase_homog_mem_grade (H := H) hP) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let _ : Algebra K (HomogeneousLocalization.Away (CyclicGradRing.grade K H)
    (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
  have hto : chartEquiv hH k (CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k P))) =
      chartYHom hH k (dehomog k P) := by
    change chartYHom hH k ((mvPoly3Equiv K).symm (mvPoly3Equiv K (dehomog k P))) +
        chartYHom hH k ((mvPoly3Equiv K).symm 0) * _ +
        chartYHom hH k ((mvPoly3Equiv K).symm 0) * _ ^ 2 = _
    rw [(mvPoly3Equiv K).symm_apply_apply, map_zero, map_zero, zero_mul, zero_mul, add_zero, add_zero]
  rw [hto, chartYHom_dehomog hH k P hP]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, pow_one]

end ChartEquiv

/-! ### 4-Open Affine Cover of `T_H` & Global Assembly Theorem -/

private lemma ofBase_homog_mem_of_X_mem_gen {H : MvPolynomial (Fin 4) K}
    (I : Ideal (CyclicGradRing K H))
    (hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X i) ∈ I)
    {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    CyclicGradRing.ofBase (H := H) p ∈ I := by
  classical
  rw [p.as_sum, map_sum]
  refine Ideal.sum_mem I fun m hm => ?_
  have hm_deg := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hm_deg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm_deg
  have hne : m ≠ 0 := fun h0 => by rw [h0] at hm_deg; simp at hm_deg; omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, m i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; omega
    · simp [hij]
  have hm_split : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hadd]
  rw [hm_split, map_mul]
  exact Ideal.mul_mem_left I _ (hX i)

private lemma iSup_cyclicOpen4_eq_top {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    ⨆ k : Fin 4, Proj.basicOpen (CyclicGradRing.grade K H)
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) = ⊤ := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  classical
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := H) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i
    have h := hnot i
    simp only [Proj.mem_basicOpen, not_not] at h
    exact h
  have hH_mem : CyclicGradRing.ofBase (H := H) H ∈ x.asHomogeneousIdeal.toIdeal :=
    ofBase_homog_mem_of_X_mem_gen x.asHomogeneousIdeal.toIdeal hX (by omega) H hH
  have hu3 : (CyclicGradRing.uGen (K := K) (H := H)) ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
    rw [CyclicGradRing.uGen_cube]; exact neg_mem hH_mem
  have hu : (CyclicGradRing.uGen (K := K) (H := H)) ∈ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.mem_of_pow_mem 3 hu3
  refine x.not_irrelevant_le fun z hz => ?_
  have h0 : (DirectSum.decompose (CyclicGradRing.grade K H) z 0 : CyclicGradRing K H) = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff (CyclicGradRing.grade K H) z).mp hz
    simpa [GradedRing.proj_apply] using this
  have hz_sum : z = ∑ d ∈ (DirectSum.decompose (CyclicGradRing.grade K H) z).support,
      (DirectSum.decompose (CyclicGradRing.grade K H) z d : CyclicGradRing K H) :=
    (DirectSum.sum_support_decompose (CyclicGradRing.grade K H) z).symm
  rw [hz_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hd_pos : 0 < d := by
    by_contra h0'; have hd0 : d = 0 := by omega
    subst hd0
    exact (DFinsupp.mem_support_iff.mp hd) (Subtype.ext h0)
  let y : CyclicGradRing K H := (DirectSum.decompose (CyclicGradRing.grade K H) z d : CyclicGradRing K H)
  have hy_mem : y ∈ CyclicGradRing.grade K H d := (DirectSum.decompose (CyclicGradRing.grade K H) z d).2
  have hy_decomp : y = CyclicGradRing.ofBase y.p0 +
      CyclicGradRing.ofBase y.p1 * CyclicGradRing.uGen +
      CyclicGradRing.ofBase y.p2 * CyclicGradRing.uGen ^ 2 := by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
  change y ∈ x.asHomogeneousIdeal.toIdeal
  rw [hy_decomp]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
  · exact ofBase_homog_mem_of_X_mem_gen x.asHomogeneousIdeal.toIdeal hX hd_pos y.p0 hy_mem.1
  · exact Ideal.mul_mem_left _ _ hu
  · rw [pow_two, ← mul_assoc]; exact Ideal.mul_mem_left _ _ hu

private lemma specOpen_fin2 {R : Type u} [CommRing R] (f : Fin 2 → R) :
    specOpen f = PrimeSpectrum.basicOpen (f 0) ⊔ PrimeSpectrum.basicOpen (f 1) := by
  refine le_antisymm (iSup_le fun i => ?_)
    (sup_le (le_iSup (fun i : Fin 2 => PrimeSpectrum.basicOpen (f i)) 0)
            (le_iSup (fun i : Fin 2 => PrimeSpectrum.basicOpen (f i)) 1))
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

/-- **Main Theorem (Codimension-2 Algebraic de Rham Purity on Smooth Cyclic Triple Covers):**
For ANY smooth homogeneous sextic `H ∈ K[X₀, X₁, X₂, X₃]₆` over a char-0 field `K` and ANY
positive-degree homogeneous `F, G` with `IsRelPrime F G` and `IsRelPrime H G`, the supported
algebraic de Rham cohomology `H^q_{T_H \ U_{F,G}}(T_H)` vanishes for all `q < 4`, where
`T_H = Proj (CyclicGradRing.grade K H)` and `U_{F,G} = D_+(H * F) ∪ D_+(G)`. -/
theorem H_dR_support_vanish_cyclicThreefold [CharZero K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    {F G : MvPolynomial (Fin 4) K} {dF dG : ℕ}
    (hF : F.IsHomogeneous dF) (hG : G.IsHomogeneous dG)
    (_hdF : 0 < dF) (hdG : 0 < dG)
    (hFG : IsRelPrime F G) (hHG : IsRelPrime H G) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    let U_FG : (Proj (CyclicGradRing.grade K H)).Opens :=
      Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase (H := H) (H * F)) ⊔
      Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase (H := H) G)
    ∀ (hTH : Nonempty (FinAffineCover (Proj (CyclicGradRing.grade K H))))
      (hUFG : Nonempty (FinAffineCover U_FG.toScheme)) (q : ℤ), q < 4 →
      Subsingleton (H_dR_support (j := U_FG.ι) (sX := sTH hH) rfl hTH hUFG q) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  dsimp only
  intro hTH hUFG q hq
  let 𝒜 := CyclicGradRing.grade K H
  let U_FG : (Proj 𝒜).Opens :=
    Proj.basicOpen 𝒜 (CyclicGradRing.ofBase (H := H) (H * F)) ⊔
    Proj.basicOpen 𝒜 (CyclicGradRing.ofBase (H := H) G)
  have hloc : SupportVanishesLocally (sTH hH) U_FG 4 := by
    let V : Fin 4 → (Proj 𝒜).Opens := fun k =>
      Proj.basicOpen 𝒜 (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))
    have hVaff : ∀ k : Fin 4, IsAffineOpen (V k) := fun k =>
      Proj.isAffineOpen_basicOpen 𝒜 _
        (ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)) Nat.zero_lt_one
    have hVcov : U_FG ⊔ ⨆ k : Fin 4, V k = ⊤ := by
      rw [iSup_cyclicOpen4_eq_top hH, sup_top_eq]
    refine SupportVanishesLocally.of_affine_cover V hVaff hVcov fun k => ?_
    let _ : Algebra K (HomogeneousLocalization.Away 𝒜
      (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) := awayChartAlgebra hH k
    have hxk : CyclicGradRing.ofBase (H := H) (MvPolynomial.X k) ∈ 𝒜 1 :=
      ofBase_homog_mem_grade (MvPolynomial.isHomogeneous_X K k)
    let isoV : (V k).toScheme ≅ Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)))) :=
      Proj.basicOpenIsoSpec 𝒜 (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k)) hxk Nat.zero_lt_one
    have hiso_s : isoV.hom ≫ specHom K (HomogeneousLocalization.Away 𝒜
        (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) = (V k).ι ≫ sTH hH := by
      rw [← Iso.eq_inv_comp]
      change specHom K (HomogeneousLocalization.Away 𝒜
          (CyclicGradRing.ofBase (H := H) (MvPolynomial.X k))) =
        Proj.awayι 𝒜 _ hxk Nat.zero_lt_one ≫ sTH hH
      symm
      unfold sTH
      rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
      rfl
    -- Affine purity on `CyclicAffine3 K (mvPoly3Equiv K (dehomog k H))`, transported via `chartEquiv`.
    have hAff := specSupportVanishes_cyclicAffine3_of_smooth
      (isRelPrime_dehomog hF hG hFG k) (isRelPrime_dehomog hH hG hHG k)
      (smooth_dehomog_cyclicAffine3 hH hSmooth k)
    have hAway := SpecSupportVanishes.algEquiv (chartEquiv hH k) hAff
    have hpre : isoV.hom ⁻¹ᵁ specOpen (⇑(chartEquiv hH k) ∘
        ![CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k G))]) = (V k).ι ⁻¹ᵁ U_FG := by
      have hinv : isoV.inv ≫ (V k).ι = Proj.awayι 𝒜 _ hxk Nat.zero_lt_one := rfl
      have hspec_eq : specOpen (⇑(chartEquiv hH k) ∘
          ![CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F)),
            CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k G))]) =
          Proj.awayι 𝒜 _ hxk Nat.zero_lt_one ⁻¹ᵁ U_FG := by
        have hHF_deg : CyclicGradRing.ofBase (H := H) (H * F) ∈ 𝒜 (6 + dF) :=
          ofBase_homog_mem_grade (hH.mul hF)
        have hG_deg : CyclicGradRing.ofBase (H := H) G ∈ 𝒜 dG :=
          ofBase_homog_mem_grade hG
        have hpreU : Proj.awayι 𝒜 _ hxk Nat.zero_lt_one ⁻¹ᵁ U_FG =
            PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hxk hHF_deg) ⊔
            PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hxk hG_deg) := by
          change Proj.awayι 𝒜 _ hxk Nat.zero_lt_one ⁻¹ᵁ
            (Proj.basicOpen 𝒜 _ ⊔ Proj.basicOpen 𝒜 _) = _
          rw [Scheme.Hom.preimage_sup,
            Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hxk Nat.zero_lt_one hHF_deg (by omega),
            Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hxk Nat.zero_lt_one hG_deg hdG]
          rfl
        rw [hpreU]
        have h0 : (⇑(chartEquiv hH k) ∘
            ![CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F)),
              CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k G))]) 0 =
            HomogeneousLocalization.Away.isLocalizationElem hxk hHF_deg := by
          change chartEquiv hH k (CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F))) = _
          rw [← map_mul (dehomog k)]
          exact chartEquiv_dehomog_homog hH k (H * F) (hH.mul hF)
        have h1 : (⇑(chartEquiv hH k) ∘
            ![CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k H * dehomog k F)),
              CyclicAffine3.ofBase (mvPoly3Equiv K (dehomog k G))]) 1 =
            HomogeneousLocalization.Away.isLocalizationElem hxk hG_deg :=
          chartEquiv_dehomog_homog hH k G hG
        rw [specOpen_fin2, h0, h1]
      rw [hspec_eq, ← hinv, Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        Iso.hom_inv_id, Scheme.Hom.id_preimage]
    exact SupportVanishesLocally.congr hpre (SupportVanishesLocally.of_iso isoV hiso_s hAway)
  exact hloc.global hTH hUFG q hq

end GlobalMainProof

end FptCech

end

universe u

theorem solution : FptCech.PurityThreefoldMainBundle.{u} where
  H_dR_support_vanish_cyclicThreefold := FptCech.H_dR_support_vanish_cyclicThreefold
