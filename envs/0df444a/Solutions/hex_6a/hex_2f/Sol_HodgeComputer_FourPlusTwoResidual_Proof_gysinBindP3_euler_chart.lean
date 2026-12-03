-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_chart
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:47:47.403898+00:00
-- url     : https://prove2.me/submissions/b5ffb810-e8d6-4d03-b1f4-8242fc60065f

import Definitions.hex_c5.hex_01.Def_HodgeComputerFPT_GysinBindP3_Geom
import Theorems.hex_70.hex_45.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_part1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma secRes_secPullback_apply {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {V W : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) (hWV : W ≤ V) (a : Sec sY U) :
    secRes sX hWV (secPullback hf hVU a) = secPullback hf (hWV.trans hVU) a := by
  change (f.appLE U V hVU ≫ X.presheaf.map (homOfLE hWV).op).hom a = _
  rw [Scheme.Hom.appLE_map]; rfl

private lemma secPullback_secRes_apply {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : Y.Opens} {W : X.Opens} (hU : U' ≤ U) (hWU' : W ≤ f ⁻¹ᵁ U') (a : Sec sY U) :
    secPullback hf hWU' (secRes sY hU a) = secPullback hf (hWU'.trans (f.preimage_mono hU)) a := by
  change (Y.presheaf.map (homOfLE hU).op ≫ f.appLE U' W hWU').hom a = _
  rw [Scheme.Hom.map_appLE]; rfl

private lemma secPullback_comp_apply {X Y Z : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {sZ : Z ⟶ SpecK}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (hVW : W ≤ f ⁻¹ᵁ V) (hWU : V ≤ g ⁻¹ᵁ U) (a : Sec sZ U) :
    secPullback hf hVW (secPullback hg hWU a) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hVW.trans (f.preimage_mono hWU)) a :=
  KunnethPullbackAux.appLE_appLE_apply f g U V W hWU hVW a

private lemma specMap_appLE_top {R S : CommRingCat.{0}} (f : R ⟶ S) :
    (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
  Scheme.Hom.appLE_eq_app (Spec.map f)

private lemma p3Chart_overlap (k ℓ : Fin 4) :
    let W := p3Open k ⊓ p3Open ℓ
    let hk : W ≤ p3Open k := inf_le_left
    let hℓ : W ≤ p3Open ℓ := inf_le_right
    let resk := secRes sP3 hk
    let resℓ := secRes sP3 hℓ
    let L := resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k))
    let Linv := resk (p3ChartSecEquiv k (p3CoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) =
      L * resk (p3ChartSecEquiv k (p3CoordAlg k j))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.p3Chart_overlap k ℓ
private lemma fromR1P3_eq_on_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : R1) :
    secRes sU1xP3 hℓ (fromR1P3 ℓ a) = secRes sU1xP3 hk (fromR1P3 k a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.fromR1P3_eq_on_overlap k ℓ hk hℓ a
private lemma coordP3_self (k : Fin 4) : coordP3 k k = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.coordP3_self k
private lemma dehomP3_X (k j : Fin 4) : dehomP3 k (MvPolynomial.X j) = coordP3 k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_X k j
private lemma dehomP3_X_self (k : Fin 4) : dehomP3 k (MvPolynomial.X k) = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_X_self k
private lemma dehomP3_C (k : Fin 4) (a : R1) : dehomP3 k (MvPolynomial.C a) = fromR1P3 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_C k a
private lemma coordP3_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    let L := secRes sU1xP3 hℓ (coordP3 ℓ k)
    let Linv := secRes sU1xP3 hk (coordP3 k ℓ)
    L * Linv = 1 ∧
    (∀ j : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ j) = L * secRes sU1xP3 hk (coordP3 k j)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.coordP3_overlap k ℓ hk hℓ
private lemma dehomP3_homog_trans (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ)
    {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    secRes sU1xP3 hℓ (dehomP3 ℓ P) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k)) ^ d * secRes sU1xP3 hk (dehomP3 k P) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_homog_trans k ℓ hk hℓ hP
private lemma piTK_preimage_p3Open (k : Fin 4) : piTK ⁻¹ᵁ p3Open k = tkOpen4 k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.piTK_preimage_p3Open k
private lemma idPiU1_preimage_rectP3 (k : Fin 4) : idPiU1 ⁻¹ᵁ rectP3 k = rectOpen k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.idPiU1_preimage_rectP3 k
private lemma secPullback_idPiU1_fromR1P3 (k : Fin 4) (a : R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (fromR1P3 k a) = fromR1 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.secPullback_idPiU1_fromR1P3 k a
private lemma secPullback_idPiU1_coordP3 (k j : Fin 4) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (coordP3 k j) = coordRect k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.secPullback_idPiU1_coordP3 k j
private lemma secPullback_idPiU1_dehomP3 (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (dehomP3 k P) = dehom k P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.secPullback_idPiU1_dehomP3 k P

lemma omegaP3Rect_val (k : Fin 4) :
    (omegaP3Rect k).1 =
      ((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 0))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 1))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 2)))) := by
  change deRhamAlgMap (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)))
      (((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 0)))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 1)))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2)))))) = _
  rw [map_smul, map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
    kaehlerMap_D, kaehlerMap_D, kaehlerMap_D]
  rfl

/-- Universal homogeneous 4-variable Euler 3-form `∑_i (-1)^i x_i dx_{i₀} ∧ dx_{i₁} ∧ dx_{i₂}`. -/
private def euler3Form {A : Type*} [CommRing A] [Algebra K A] (x : Fin 4 → A) :
    ExteriorAlgebra A (KaehlerDifferential K A) :=
  ∑ i : Fin 4, ((-1 : ℤ) ^ i.1) • (x i •
    (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 0))) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 1))) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 2)))))

private lemma euler3Form_of_eq_one {A : Type*} [CommRing A] [Algebra K A]
    (x : Fin 4 → A) (k : Fin 4) (hxk : x k = 1) :
    euler3Form x =
      ((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 0))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 1))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 2)))) := by
  dsimp only [euler3Form]
  rw [Finset.sum_eq_single k]
  · rw [hxk, one_smul]
    fin_cases k
    · simp
    · simp
    · norm_num
    · norm_num
  · intro i _ hik
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hik.symm
    fin_cases r
    · have hdk : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 0))) = 0 := by
        rw [show i.succAbove 0 = k from hr, hxk, Derivation.map_one_eq_zero, map_zero]
      simp [hdk]
    · have hdk : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 1))) = 0 := by
        rw [show i.succAbove 1 = k from hr, hxk, Derivation.map_one_eq_zero, map_zero]
      simp [hdk]
    · have hdk : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (i.succAbove 2))) = 0 := by
        rw [show i.succAbove 2 = k from hr, hxk, Derivation.map_one_eq_zero, map_zero]
      simp [hdk]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma euler3Form_scale {A : Type*} [CommRing A] [Algebra K A]
    (x : Fin 4 → A) (L : A) :
    euler3Form (fun j => L * x j) = L ^ 4 • euler3Form x := by
  let e : Fin 4 → ExteriorAlgebra A (KaehlerDifferential K A) :=
    fun j => ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x j))
  let dL : ExteriorAlgebra A (KaehlerDifferential K A) :=
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A L)
  have hdL_sq : dL * dL = 0 := ExteriorAlgebra.ι_sq_zero _
  have hanti : ∀ (u v : KaehlerDifferential K A),
      ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v = -(ExteriorAlgebra.ι A v * ExteriorAlgebra.ι A u) :=
    fun u v => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)
  have hdy : ∀ j : Fin 4,
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L * x j)) = L • e j + x j • dL := fun j => by
    rw [Derivation.leibniz, map_add, map_smul, map_smul]
  have hexp : ∀ a b c : Fin 4,
      (L • e a + x a • dL) * (L • e b + x b • dL) * (L • e c + x c • dL) =
        L ^ 3 • (e a * e b * e c) +
          L ^ 2 • (dL * (x a • (e b * e c) - x b • (e a * e c) + x c • (e a * e b))) := by
    intro a b c
    have hd_ba : e a * dL = -(dL * e a) := hanti _ _
    have hd_bb : e b * dL = -(dL * e b) := hanti _ _
    have hkill1 : dL * (e b * dL) = 0 := by rw [hd_bb, mul_neg, ← mul_assoc, hdL_sq, zero_mul, neg_zero]
    have h2 : e a * (dL * e c) = -(dL * (e a * e c)) := by rw [← mul_assoc, hd_ba, neg_mul, mul_assoc]
    have h3 : e a * (e b * dL) = dL * (e a * e b) := by
      rw [hd_bb, mul_neg, ← mul_assoc, hd_ba, neg_mul, neg_neg, mul_assoc]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, hdL_sq, hkill1,
      mul_zero, smul_zero, add_zero]
    rw [h2, h3]
    simp only [sub_eq_add_neg, mul_add, smul_add, mul_neg, smul_neg, mul_smul_comm, smul_smul]
    have hL3 : L * (L * L) = L ^ 3 := by ring
    have hL2a : L * (L * x a) = L ^ 2 * x a := by ring
    have hL2b : L * (x b * L) = L ^ 2 * x b := by ring
    have hL2c : x c * (L * L) = L ^ 2 * x c := by ring
    rw [hL3, hL2a, hL2b, hL2c]
    abel
  dsimp only [euler3Form]
  have hstep : ∀ i : Fin 4,
      (-1 : ℤ) ^ i.1 • (L * x i) •
          (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L * x (i.succAbove 0))) *
            ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L * x (i.succAbove 1))) *
            ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L * x (i.succAbove 2)))) =
        (-1 : ℤ) ^ i.1 • (L * x i) • L ^ 3 •
            (e (i.succAbove 0) * e (i.succAbove 1) * e (i.succAbove 2)) +
          (-1 : ℤ) ^ i.1 • (L * x i) • L ^ 2 •
            (dL * (x (i.succAbove 0) • (e (i.succAbove 1) * e (i.succAbove 2)) -
              x (i.succAbove 1) • (e (i.succAbove 0) * e (i.succAbove 2)) +
              x (i.succAbove 2) • (e (i.succAbove 0) * e (i.succAbove 1)))) := fun i => by
    rw [hdy, hdy, hdy, hexp, smul_add, zsmul_add]
  rw [Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_add_distrib]
  have hmain : (∑ i : Fin 4, (-1 : ℤ) ^ i.1 • (L * x i) • L ^ 3 •
        (e (i.succAbove 0) * e (i.succAbove 1) * e (i.succAbove 2))) =
      L ^ 4 • ∑ i : Fin 4, (-1 : ℤ) ^ i.1 • x i •
        (e (i.succAbove 0) * e (i.succAbove 1) * e (i.succAbove 2)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← smul_comm ((-1 : ℤ) ^ i.1) (L ^ 4), smul_smul]
    congr 2; ring
  have hrem : (∑ i : Fin 4, (-1 : ℤ) ^ i.1 • (L * x i) • L ^ 2 •
        (dL * (x (i.succAbove 0) • (e (i.succAbove 1) * e (i.succAbove 2)) -
          x (i.succAbove 1) • (e (i.succAbove 0) * e (i.succAbove 2)) +
          x (i.succAbove 2) • (e (i.succAbove 0) * e (i.succAbove 1))))) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
      pow_zero, pow_one, show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
      one_zsmul, neg_one_zsmul,
      show (0 : Fin 4).succAbove 0 = 1 by decide, show (0 : Fin 4).succAbove 1 = 2 by decide,
      show (0 : Fin 4).succAbove 2 = 3 by decide, show (1 : Fin 4).succAbove 0 = 0 by decide,
      show (1 : Fin 4).succAbove 1 = 2 by decide, show (1 : Fin 4).succAbove 2 = 3 by decide,
      show (2 : Fin 4).succAbove 0 = 0 by decide, show (2 : Fin 4).succAbove 1 = 1 by decide,
      show (2 : Fin 4).succAbove 2 = 3 by decide, show (3 : Fin 4).succAbove 0 = 0 by decide,
      show (3 : Fin 4).succAbove 1 = 1 by decide, show (3 : Fin 4).succAbove 2 = 2 by decide]
    simp only [mul_add, mul_sub, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_add, neg_sub]
    have hcomm : ∀ (a b : A), L * a * (L ^ 2 * b) = L * b * (L ^ 2 * a) := fun a b => by ring
    rw [hcomm (x 1) (x 0), hcomm (x 2) (x 0), hcomm (x 3) (x 0),
      hcomm (x 2) (x 1), hcomm (x 3) (x 1), hcomm (x 3) (x 2)]
    abel
  rw [hmain, hrem, add_zero]

/-- Pure-algebraic Euler 3-form chart change:
if `y_j = L * x_j` with `x_k = 1`, `y_ℓ = 1`, then
`(-1)^ℓ • dy_{ℓ₀} ∧ dy_{ℓ₁} ∧ dy_{ℓ₂} = L ^ 4 • ((-1)^k • dx_{k₀} ∧ dx_{k₁} ∧ dx_{k₂})`! -/
lemma euler3_chart_change {A : Type*} [CommRing A] [Algebra K A]
    (k ℓ : Fin 4) (x y : Fin 4 → A) (L : A)
    (hxk : x k = 1) (hyℓ : y ℓ = 1) (hxy : ∀ j : Fin 4, y j = L * x j) :
    ((-1 : K) ^ ℓ.1) •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (y (ℓ.succAbove 0))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (y (ℓ.succAbove 1))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (y (ℓ.succAbove 2)))) =
      (L ^ 4) • (((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 0))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 1))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 2))))) := by
  have hy_eq : y = fun j => L * x j := funext hxy
  rw [← euler3Form_of_eq_one y ℓ hyℓ, ← euler3Form_of_eq_one x k hxk, hy_eq, euler3Form_scale]

lemma omegaP3_P3_chart_change (k ℓ : Fin 4) {W : P3_K.Opens}
    (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ) :
    deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)) ^ 4) •
        deRhamSecRes sP3 hk 3 (omegaP3_P3 k) := by
  obtain ⟨_, hcoord⟩ := p3Chart_overlap k ℓ
  have hW : W ≤ p3Open k ⊓ p3Open ℓ := le_inf hk hℓ
  have hres_k : ∀ a, secRes sP3 hk a = secRes sP3 hW (secRes sP3 inf_le_left a) := fun a =>
    (AlgHom.congr_fun (secRes_comp sP3 hW inf_le_left) a).symm
  have hres_ℓ : ∀ a, secRes sP3 hℓ a = secRes sP3 hW (secRes sP3 inf_le_right a) := fun a =>
    (AlgHom.congr_fun (secRes_comp sP3 hW inf_le_right) a).symm
  apply Subtype.ext
  change deRhamAlgMap (secRes sP3 hℓ) (omegaP3_P3 ℓ).1 =
    (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)) ^ 4) • deRhamAlgMap (secRes sP3 hk) (omegaP3_P3 k).1
  have hv : ∀ i : Fin 4, (omegaP3_P3 i).1 =
      ((-1 : K) ^ i.1) •
        (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv i (p3CoordAlg i (i.succAbove 0)))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv i (p3CoordAlg i (i.succAbove 1)))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv i (p3CoordAlg i (i.succAbove 2))))) :=
    fun _ => rfl
  rw [hv ℓ, hv k]
  simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D]
  exact euler3_chart_change k ℓ
    (fun j => secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k j)))
    (fun j => secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)))
    (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)))
    (by rw [p3CoordAlg_self, map_one, map_one])
    (by rw [p3CoordAlg_self, map_one, map_one])
    (fun j => by rw [hres_ℓ, hres_ℓ, hres_k, ← map_mul, hcoord j])

lemma omegaP3Rect_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k) := by
  obtain ⟨_, hcoord⟩ := coordP3_overlap k ℓ hk hℓ
  apply Subtype.ext
  change deRhamAlgMap (secRes sU1xP3 hℓ) (omegaP3Rect ℓ).1 =
    (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamAlgMap (secRes sU1xP3 hk) (omegaP3Rect k).1
  rw [omegaP3Rect_val ℓ, omegaP3Rect_val k]
  simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D]
  exact euler3_chart_change k ℓ
    (fun j => secRes sU1xP3 hk (coordP3 k j))
    (fun j => secRes sU1xP3 hℓ (coordP3 ℓ j))
    (secRes sU1xP3 hℓ (coordP3 ℓ k))
    (by rw [coordP3_self, map_one])
    (by rw [coordP3_self, map_one])
    hcoord

private lemma fin5_succAbove_lt (k : Fin 4) :
    (k.succAbove 0).castSucc < (k.succAbove 1).castSucc ∧
      (k.succAbove 1).castSucc < (k.succAbove 2).castSucc := by
  fin_cases k <;> decide

private lemma eps5_k_4_succAbove (k : Fin 4) :
    eps5 ![k.castSucc, 4, (k.succAbove 0).castSucc, (k.succAbove 1).castSucc, (k.succAbove 2).castSucc] =
      -((-1 : ℤ) ^ k.1) := by
  fin_cases k <;> decide

private lemma eps5_m_4_succAbove_eq_zero (k : Fin 4) (m : Fin 5) (hm : m ≠ k.castSucc) :
    eps5 ![m, 4, (k.succAbove 0).castSucc, (k.succAbove 1).castSucc, (k.succAbove 2).castSucc] = 0 := by
  fin_cases k <;> fin_cases m <;> first | exact absurd rfl hm | decide

private lemma fin5_triple_mem_of_ne_succAbove (k : Fin 4) (p q r : Fin 5)
    (hlt : p < q ∧ q < r) (hp4 : p ≠ 4) (hq4 : q ≠ 4) (hr4 : r ≠ 4)
    (hmatch : ¬ (p = (k.succAbove 0).castSucc ∧ q = (k.succAbove 1).castSucc ∧ r = (k.succAbove 2).castSucc)) :
    p = k.castSucc ∨ q = k.castSucc ∨ r = k.castSucc := by
  have hp : p.1 < 4 := by have := p.2; have : p.1 ≠ 4 := fun h => hp4 (Fin.ext h); omega
  have hq : q.1 < 4 := by have := q.2; have : q.1 ≠ 4 := fun h => hq4 (Fin.ext h); omega
  have hr : r.1 < 4 := by have := r.2; have : r.1 ≠ 4 := fun h => hr4 (Fin.ext h); omega
  have hpq : p.1 < q.1 := hlt.1
  have hqr : q.1 < r.1 := hlt.2
  by_contra h
  push Not at h
  fin_cases k
  · have h1 : p.1 ≠ 0 := fun e => h.1 (Fin.ext e)
    have h2 : q.1 ≠ 0 := fun e => h.2.1 (Fin.ext e)
    have h3 : r.1 ≠ 0 := fun e => h.2.2 (Fin.ext e)
    exact hmatch ⟨Fin.ext (by change p.1 = 1; omega), Fin.ext (by change q.1 = 2; omega),
      Fin.ext (by change r.1 = 3; omega)⟩
  · have h1 : p.1 ≠ 1 := fun e => h.1 (Fin.ext e)
    have h2 : q.1 ≠ 1 := fun e => h.2.1 (Fin.ext e)
    have h3 : r.1 ≠ 1 := fun e => h.2.2 (Fin.ext e)
    exact hmatch ⟨Fin.ext (by change p.1 = 0; omega), Fin.ext (by change q.1 = 2; omega),
      Fin.ext (by change r.1 = 3; omega)⟩
  · have h1 : p.1 ≠ 2 := fun e => h.1 (Fin.ext e)
    have h2 : q.1 ≠ 2 := fun e => h.2.1 (Fin.ext e)
    have h3 : r.1 ≠ 2 := fun e => h.2.2 (Fin.ext e)
    exact hmatch ⟨Fin.ext (by change p.1 = 0; omega), Fin.ext (by change q.1 = 1; omega),
      Fin.ext (by change r.1 = 3; omega)⟩
  · have h1 : p.1 ≠ 3 := fun e => h.1 (Fin.ext e)
    have h2 : q.1 ≠ 3 := fun e => h.2.1 (Fin.ext e)
    have h3 : r.1 ≠ 3 := fun e => h.2.2 (Fin.ext e)
    exact hmatch ⟨Fin.ext (by change p.1 = 0; omega), Fin.ext (by change q.1 = 1; omega),
      Fin.ext (by change r.1 = 2; omega)⟩

private lemma phiFormVal_four_term {A : Type*} [CommRing A] [Algebra K A]
    (k : Fin 4) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (hvk : v k.castSucc = 1) (hωk : ω k.castSucc = 0) (p q r : Fin 5) :
    let e : Fin 5 → ExteriorAlgebra A (KaehlerDifferential K A) := fun s => ExteriorAlgebra.ι A (ω s)
    (if p < q ∧ q < r then
      (∑ m : Fin 5, v m * (eps5 ![m, 4, p, q, r] : A)) • (e p * e q * e r)
    else 0) =
    if p = (k.succAbove 0).castSucc ∧ q = (k.succAbove 1).castSucc ∧ r = (k.succAbove 2).castSucc then
      (-((-1 : K) ^ k.1)) • (e (k.succAbove 0).castSucc * e (k.succAbove 1).castSucc * e (k.succAbove 2).castSucc)
    else 0 := by
  intro e
  have hek : e k.castSucc = 0 := by dsimp only [e]; rw [hωk, map_zero]
  by_cases hmatch : p = (k.succAbove 0).castSucc ∧ q = (k.succAbove 1).castSucc ∧ r = (k.succAbove 2).castSucc
  · rcases hmatch with ⟨rfl, rfl, rfl⟩
    simp only [fin5_succAbove_lt k, and_self, ↓reduceIte]
    have hsum : (∑ m : Fin 5, v m *
        (eps5 ![m, 4, (k.succAbove 0).castSucc, (k.succAbove 1).castSucc, (k.succAbove 2).castSucc] : A)) =
        algebraMap K A (-((-1 : K) ^ k.1)) := by
      rw [Finset.sum_eq_single k.castSucc]
      · rw [hvk, one_mul, eps5_k_4_succAbove k]
        fin_cases k <;> norm_num
      · intro m _ hm
        rw [eps5_m_4_succAbove_eq_zero k m hm, Int.cast_zero, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsum, algebraMap_smul]
  · simp only [hmatch, ↓reduceIte]
    split_ifs with hlt
    · by_cases h4 : p = 4 ∨ q = 4 ∨ r = 4
      · suffices h0 : ∑ m : Fin 5, v m * (eps5 ![m, 4, p, q, r] : A) = 0 by
          rw [h0, zero_smul]
        refine Finset.sum_eq_zero fun m _ => ?_
        have heps0 : eps5 ![m, 4, p, q, r] = 0 := by
          rcases h4 with rfl | rfl | rfl
          · exact eps5_eq_zero_of_eq (show (1 : Fin 5) ≠ 2 by decide) rfl
          · exact eps5_eq_zero_of_eq (show (1 : Fin 5) ≠ 3 by decide) rfl
          · exact eps5_eq_zero_of_eq (show (1 : Fin 5) ≠ 4 by decide) rfl
        rw [heps0, Int.cast_zero, mul_zero]
      · push Not at h4
        rcases fin5_triple_mem_of_ne_succAbove k p q r hlt h4.1 h4.2.1 h4.2.2 hmatch with rfl | rfl | rfl <;>
          simp [hek]
    · rfl

private lemma phiFormVal_four_of_unit {A : Type*} [CommRing A] [Algebra K A]
    (k : Fin 4) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (hvk : v k.castSucc = 1) (hωk : ω k.castSucc = 0) :
    phiFormVal (K := K) v ω 4 =
      (-((-1 : K) ^ k.1)) •
        (ExteriorAlgebra.ι A (ω (k.succAbove 0).castSucc) *
          ExteriorAlgebra.ι A (ω (k.succAbove 1).castSucc) *
          ExteriorAlgebra.ι A (ω (k.succAbove 2).castSucc)) := by
  dsimp only [phiFormVal, sumTriplesVal]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => phiFormVal_four_term k v ω hvk hωk p q r]
  rw [Finset.sum_eq_single (k.succAbove 0).castSucc]
  · rw [Finset.sum_eq_single (k.succAbove 1).castSucc]
    · rw [Finset.sum_eq_single (k.succAbove 2).castSucc]
      · simp only [and_self, ↓reduceIte]
      · intro r _ hr; simp [hr]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro q _ hq
      exact Finset.sum_eq_zero fun r _ => by simp [hq]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro p _ hp
    exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by simp [hp]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- **Exact Pullback of `omegaP3Rect k` Along `id × π`:**
`idPiU1^* (omegaP3Rect k) = -((3 * (uRect k) ^ 2) • omegaTK3Rect k)`! -/
theorem deRhamPullback_idPiU1_omegaP3Rect (k : Fin 4) :
    deRhamMap (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)) 3 (omegaP3Rect k) =
      -((3 * (uRect k) ^ 2) • omegaTK3Rect k) := by
  apply Subtype.ext
  change deRhamAlgMap (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm))
      (omegaP3Rect k).1 = -((3 * (uRect k) ^ 2) • (omegaTK3Rect k).1)
  rw [omegaP3Rect_val k, three_u_sq_smul_omegaTK3Rect k]
  simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D, secPullback_idPiU1_coordP3]
  have hck : coordRect k k = 1 := by dsimp only [coordRect]; rw [tkCoordAlg_self, map_one]
  have hDk : KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k k.castSucc) = 0 := by
    rw [z5Rect_castSucc, hck, Derivation.map_one_eq_zero]
  have hvk : v5Rect k k.castSucc = 1 := by
    dsimp only [v5Rect]
    rw [z5Rect_castSucc, hck, mul_one]
    have hw : wt5 k.castSucc = 1 := by fin_cases k <;> rfl
    rw [hw]; simp
  rw [phiFormVal_four_of_unit k (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) hvk hDk,
    neg_smul, neg_neg]
  simp only [z5Rect_castSucc]

end FptGysinBindP3

end

universe u

theorem solution : FptGysinBindP3.GysinBindP3EulerChartBundle.{u} where
  omegaP3Rect_val := FptGysinBindP3.omegaP3Rect_val
  euler3_chart_change := FptGysinBindP3.euler3_chart_change
  omegaP3_P3_chart_change := FptGysinBindP3.omegaP3_P3_chart_change
  omegaP3Rect_chart_change := FptGysinBindP3.omegaP3Rect_chart_change
  deRhamPullback_idPiU1_omegaP3Rect := fun k _ => FptGysinBindP3.deRhamPullback_idPiU1_omegaP3Rect k
