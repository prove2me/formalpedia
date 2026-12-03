-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:56:36.193155+00:00
-- url     : https://prove2.me/submissions/ceeff885-6991-4873-9ff7-49dc1fe0166f

import Definitions.hex_88.hex_45.Def_HodgeComputerFPT_GysinBindP3_ArtClass
import Theorems.hex_4d.hex_86.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_euler_diff
import Theorems.hex_a0.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_mat_alg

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

private lemma idOmegaU1_comp_ι : idOmegaU1 ≫ U1_x_TK_open.ι = U1_x_TK_open.ι ≫ prodIdOmegaCxTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_ι
private lemma idOmegaU1_comp_π₁ : idOmegaU1 ≫ prodDataU1xTK.π₁ = prodDataU1xTK.π₁ :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_π₁
private lemma idOmegaU1_comp_π₂ : idOmegaU1 ≫ prodDataU1xTK.π₂ = prodDataU1xTK.π₂ ≫ omegaTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_π₂
private lemma idOmegaU1_comp_sU1xTK : idOmegaU1 ≫ sU1xTK = sU1xTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_sU1xTK
private lemma idOmegaU1_preimage_rectOpen (k : Fin 4) : idOmegaU1 ⁻¹ᵁ rectOpen k = rectOpen k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_preimage_rectOpen k
private lemma secPullback_idOmegaU1_fromR1 (k : Fin 4) (a : R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromR1 k a) = fromR1 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.secPullback_idOmegaU1_fromR1 k a
private lemma secPullback_idOmegaU1_coordRect (k j : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (coordRect k j) = coordRect k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.secPullback_idOmegaU1_coordRect k j
private lemma secPullback_idOmegaU1_uRect (k : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (uRect k) = zeta3K • uRect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.secPullback_idOmegaU1_uRect k
private lemma secPullback_idOmegaU1_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (dehom k P) = dehom k P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.secPullback_idOmegaU1_dehom k P
private lemma deRhamPullback_idOmegaU1_omegaTK3Rect (k : Fin 4) :
    deRhamMap (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)) 3 (omegaTK3Rect k) =
      zeta3K • omegaTK3Rect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.deRhamPullback_idOmegaU1_omegaTK3Rect k

private lemma omegaP3_P3_chart_change (k ℓ : Fin 4) {W : P3_K.Opens} (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ) :
    deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)) ^ 4) • deRhamSecRes sP3 hk 3 (omegaP3_P3 k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.omegaP3_P3_chart_change k ℓ hk hℓ
private lemma omegaP3Rect_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.omegaP3Rect_chart_change k ℓ hk hℓ
private lemma deRhamPullback_idPiU1_omegaP3Rect (k : Fin 4) :
    deRhamMap (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)) 3 (omegaP3Rect k) =
      -((3 * (uRect k) ^ 2) • omegaTK3Rect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.deRhamPullback_idPiU1_omegaP3Rect k _
private lemma dtMulOmegaP3_res (k : Fin 4) {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (c : Sec sU1xP3 W) :
    deRhamSecRes sU1xP3 hVW 4 (dtMulOmegaP3 k hW c) = dtMulOmegaP3 k (hVW.trans hW) (secRes sU1xP3 hVW c) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_res k hW hVW c
private lemma dtMulOmegaP3_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 ℓ hℓ c = dtMulOmegaP3 k hk (c * secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_chart_change k ℓ hk hℓ c
private lemma dtMulOmegaP3_zero (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) : dtMulOmegaP3 k hW 0 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_zero k hW
private lemma dtMulOmegaP3_add (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c₁ c₂ : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (c₁ + c₂) = dtMulOmegaP3 k hW c₁ + dtMulOmegaP3 k hW c₂ :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_add k hW c₁ c₂
private lemma dtMulOmegaP3_zsmul (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (n : ℤ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (n • c) = n • dtMulOmegaP3 k hW c :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_zsmul k hW n c
private lemma dtMulOmegaP3_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c : ι → Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaP3 k hW (c i) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.dtMulOmegaP3_sum s k hW c
private lemma p3ChartRing_mem_adjoin (k : Fin 4) (x : P3ChartRing k) :
    x ∈ Algebra.adjoin K (Set.range (p3CoordAlg k)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.p3ChartRing_mem_adjoin k x
private lemma totDiff_dtMulOmegaP3_of_isLocalization (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k)
    (g : Sec sU1xP3 (rectP3 k))
    (hloc : letI : Algebra (Sec sU1xP3 (rectP3 k)) (Sec sU1xP3 W) := (secRes sU1xP3 hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sU1xP3 W)) (c : Sec sU1xP3 W) :
    deRhamTotalDiff K (Sec sU1xP3 W) (dtMulOmegaP3 k hW c).1 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.totDiff_dtMulOmegaP3_of_isLocalization k hW g hloc c

private lemma permDetR_id.{u} (R : Type u) [CommRing R] : permDetR R id = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_id R
private lemma permDetR_map.{u, v} {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (α : Fin 4 → Fin 4) :
    φ (permDetR R α) = permDetR S α :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, v}.permDetR_map φ α
private lemma permDetR_map_algHom.{u, v} {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (α : Fin 4 → Fin 4) : φ (permDetR R α) = permDetR S α :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, v}.permDetR_map_algHom φ α
private lemma permDetR_eq_zero_of_not_injective.{u} {R : Type u} [CommRing R] {α : Fin 4 → Fin 4}
    (hα : ¬ Function.Injective α) : permDetR R α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_eq_zero_of_not_injective hα
private lemma permDetR_of_perm.{u} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin 4)) :
    permDetR R σ = (Equiv.Perm.sign σ : R) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_of_perm σ
private lemma bridge6_art_eq_zero_of_not_injective.{u} {A : Type u} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : ¬ Function.Injective j) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.bridge6_art_eq_zero_of_not_injective f q5 wu hj
private lemma bridge6_art_of_injective.{u} {A : Type u} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : Function.Injective j)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      permDetR A j * (f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.bridge6_art_of_injective f q5 wu hj u0 u1 u4 u5
private lemma laplace_col0_comb_eq_zero.{u} {R : Type u} [CommRing R]
    (g : Fin 5 → R) (Q : Fin 5 → Fin 4 → R) (c : Fin 4 → R)
    (hcomb : ∀ r : Fin 5, g r = ∑ k : Fin 4, Q r k * c k) :
    ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.laplace_col0_comb_eq_zero g Q c hcomb
private lemma p3Open_inf_eq_basicOpen (k ℓ : Fin 4) :
    p3Open ℓ ⊓ p3Open k = P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.p3Open_inf_eq_basicOpen k ℓ
private lemma ArtSysR1.d8_castAdd (S : ArtSysR1) (i : Fin 4) : S.d8 (i.castAdd 4) = S.N :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.d8_castAdd S i
private lemma ArtSysR1.g8_homog (S : ArtSysR1) (a : Fin 8) : (S.g8 a).IsHomogeneous (S.d8 a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.g8_homog S a
private lemma ArtSysR1.g8_eq_sum (S : ArtSysR1) (a : Fin 8) : S.g8 a = ∑ j : Fin 4, S.Q8 a j * S.f j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.g8_eq_sum S a
private lemma ArtSysR1.detQ8_natAdd (S : ArtSysR1) (j : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (j r).natAdd 4) = permDetR (MvPolynomial (Fin 4) R1) j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.detQ8_natAdd S j
private lemma ArtSysR1.detQ8_castAdd (S : ArtSysR1) (i : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (i r).castAdd 4) = permDetR (MvPolynomial (Fin 4) R1) i * S.A.det :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.detQ8_castAdd S i
private lemma ArtSysR1.P_mul_detQ8_homog (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (a : Fin 4 → Fin 8) :
    (P * S.detQ8 a).IsHomogeneous ((∑ r : Fin 4, S.d8 (a r)) - 4) ∧
      (P * S.detQ8 a = 0 ∨ 4 ≤ ∑ r : Fin 4, S.d8 (a r)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.P_mul_detQ8_homog S P hP a
private lemma ArtSysR1.isUnit_g8_on_inter (S : ArtSysR1) {k0 : Fin 4} {ak : Fin 8 × Fin 4} {W : U1_x_P3.Opens}
    (hk0 : W ≤ rectP3 k0) (hak : W ≤ S.open32 ak) :
    IsUnit (secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ak.1))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.isUnit_g8_on_inter S hk0 hak
private lemma ArtSysR1.cov32_opensInter_isLocalization (S : ArtSysR1) {q : ℕ} (α : Fin (q + 1) → Fin 32) :
    let k0 := (ArtSysR1.e32.symm (α 0)).2
    ∃ g : Sec sU1xP3 (rectP3 k0),
      letI : Algebra (Sec sU1xP3 (rectP3 k0)) (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
        (secRes sU1xP3 ((opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.cov32_opensInter_isLocalization S α
private lemma ArtSysR1.matScalar_eq_of_isUnit (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    S.matScalar P k hW a = secRes sU1xP3 hW (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (hu r).unit⁻¹.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matScalar_eq_of_isUnit S P k hW a hu
private lemma ArtSysR1.matScalar_res (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    secRes sU1xP3 hVW (S.matScalar P k hW a) = S.matScalar P k (hVW.trans hW) a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matScalar_res S P k hW hVW a hu
private lemma ArtSysR1.dtMulOmegaP3_matScalar_chart_change (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (k ℓ : Fin 4)
    {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : Fin 4 → Fin 8) :
    dtMulOmegaP3 ℓ hℓ (S.matScalar P ℓ hℓ a) = dtMulOmegaP3 k hk (S.matScalar P k hk a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.dtMulOmegaP3_matScalar_chart_change S P hP k ℓ hk hℓ a
private lemma ArtSysR1.matCocycle32_apply_eq_zero_of_ne (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin S.cov32.m) :
    S.matCocycle32 P p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matCocycle32_apply_eq_zero_of_ne S P hpq hne α

private lemma ArtSysR1.matCocycle32_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 S.cov32).totD 7 (S.matCocycle32 P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.matCocycle32_closed S P hP
private lemma ArtSysR1.artCocycle16P3_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 S.covArt16P3).totD 7 (S.artCocycle16P3 P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.artCocycle16P3_closed S P hP
private lemma ArtSysR1.stdCocycle4P3_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 rectP3Cover).totD 7 (S.stdCocycle4P3 P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.stdCocycle4P3_closed S P hP
private lemma ArtSysR1.artCocycle16P3_apply_43 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (α : Fin 4 → Fin 16) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter S.covArt16P3.open_ α
    let hk0 : W ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
    S.artCocycle16P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (e16.symm (α r)).1.natAdd 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.artCocycle16P3_apply_43 S P hP α
private lemma ArtSysR1.stdCocycle4P3_apply_43 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (α : Fin 4 → Fin 4) :
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    S.stdCocycle4P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (α r).castAdd 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.stdCocycle4P3_apply_43 S P hP α

namespace ArtSysR1

lemma artClassU1xP3_eq_artCocycle16P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ S.covArt16P3 7
        ((cechDeRhamComplex sU1xP3 S.covArt16P3).mkH 7 (S.artCocycle16P3 P)
          (S.artCocycle16P3_closed P hP)) := by
  have h1 := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso sU1xP3 ⟨rectP3Cover⟩ S.cov32 S.covArt16P3 7)
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P) (S.matCocycle32_closed P hP))
  refine h1.symm.trans ?_
  simp only [LinearEquiv.trans_apply]
  congr 1
  exact (LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt 7)
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P) (S.matCocycle32_closed P hP))).symm

lemma artClassU1xP3_eq_stdCocycle4P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ rectP3Cover 7
        ((cechDeRhamComplex sU1xP3 rectP3Cover).mkH 7 (S.stdCocycle4P3 P)
          (S.stdCocycle4P3_closed P hP)) := by
  have h1 := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso sU1xP3 ⟨rectP3Cover⟩ S.cov32 rectP3Cover 7)
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P) (S.matCocycle32_closed P hP))
  refine h1.symm.trans ?_
  simp only [LinearEquiv.trans_apply]
  congr 1
  exact (LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd 7)
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P) (S.matCocycle32_closed P hP))).symm

end ArtSysR1

lemma dehom_gensArtR1 (k j : Fin 4) :
    dehom k (gensArtR1 j) = cov6Gen (fRect k) (q5Rect k) (artIdx j) := by
  have hz : (fun i : Fin 45 => zPolyToR1 (zVars i)) = zVarsR1 := by
    funext i; simp [zVars, zPolyToR1]
  fin_cases j
  · change dehom k (MvPolynomial.map zPolyToR1 (polyQ2 zVars)) = dehom k Q2_R1
    rw [map_polyQ2, hz]; rfl
  · change dehom k (MvPolynomial.map zPolyToR1 (polyCurveH zVars)) = dehom k h_R1
    rw [map_polyCurveH, hz]; rfl
  · change dehom k (MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2)) = q5Rect k
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ofNat, map_pow, map_polyQ1, hz,
      map_mul, dehom_C, map_ofNat, map_pow]; rfl
  · change dehom k (MvPolynomial.map zPolyToR1 (polyG2 zVars)) = dehom k g2_R1
    rw [map_polyG2, hz]; rfl

lemma testNumR1P3_isHomogeneous :
    testNumR1P3.IsHomogeneous ((∑ j : Fin 4, degsArt4 j) - 4) := by
  have hsum : (∑ j : Fin 4, degsArt4 j) - 4 = 9 := by decide
  rw [hsum]
  have hQ1 : (-Q1_R1).IsHomogeneous 2 := (polyQ1_isHomogeneous zVarsR1).neg
  have hX0 : ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) R1) ^ 3).IsHomogeneous 3 := by
    have h1 := (MvPolynomial.isHomogeneous_X R1 (0 : Fin 4)).pow 3
    rwa [one_mul] at h1
  have hP4 : ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) R1) ^ 3 * MvPolynomial.X 2).IsHomogeneous 4 :=
    hX0.mul (MvPolynomial.isHomogeneous_X R1 2)
  have hH3 : (polyCurveH (fun j => derR1 (zVarsR1 j))).IsHomogeneous 3 :=
    polyCurveH_isHomogeneous _
  exact (hQ1.mul hP4).mul hH3

lemma dehom_testNumR1P3 (k : Fin 4) :
    dehom k testNumR1P3 =
      -(dehom k Q1_R1) * dehom k (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) * ftRect k 1 := by
  dsimp only [testNumR1P3]
  rw [map_mul, map_mul, map_neg, ← ftRect_one_eq k]

/-- `idOmegaU1` fixes every open of `covArt16`. -/
lemma idOmegaU1_preimage_covArt16 (a : Fin 16) :
    idOmegaU1 ⁻¹ᵁ covArt16.open_ a = covArt16.open_ a := by
  let j := (e16.symm a).1
  let k := (e16.symm a).2
  let g := cov6Gen (fRect k) (q5Rect k) (artIdx j)
  change idOmegaU1 ⁻¹ᵁ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g) =
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g)
  rw [Scheme.preimage_basicOpen]
  have hpre : idOmegaU1 ⁻¹ᵁ rectOpen k = rectOpen k := idOmegaU1_preimage_rectOpen k
  have hfix : secPullback idOmegaU1_comp_sU1xTK (le_of_eq hpre.symm) g = g := by
    dsimp only [g]; rw [← dehom_gensArtR1 k j, secPullback_idOmegaU1_dehom]
  have hres := Scheme.basicOpen_res U1_x_TK
    ((idOmegaU1.app (rectOpen k)).hom (secToΓ sU1xTK (rectOpen k) g))
    (homOfLE (le_of_eq hpre.symm)).op
  have hle : U1_x_TK.basicOpen ((idOmegaU1.app (rectOpen k)).hom (secToΓ sU1xTK (rectOpen k) g)) ≤
      rectOpen k :=
    (U1_x_TK.basicOpen_le _).trans (le_of_eq hpre)
  rw [inf_eq_right.mpr hle] at hres
  rw [← hres]
  change U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (secPullback idOmegaU1_comp_sU1xTK (le_of_eq hpre.symm) g)) = _
  rw [hfix]

/-- `idPiU1` pulls back every Artinian open of `S.covArt16P3` (when `S.f = gensArtR1`) to `covArt16`! -/
lemma idPiU1_preimage_covArt16P3 (S : ArtSysR1) (hf : S.f = gensArtR1) (a : Fin 16) :
    idPiU1 ⁻¹ᵁ S.covArt16P3.open_ a = covArt16.open_ a := by
  let j := (e16.symm a).1
  let k := (e16.symm a).2
  let g := dehomP3 k (gensArtR1 j)
  change idPiU1 ⁻¹ᵁ U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) (dehomP3 k (S.g8 (j.natAdd 4)))) =
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (cov6Gen (fRect k) (q5Rect k) (artIdx j)))
  rw [S.g8_natAdd j, hf, Scheme.preimage_basicOpen]
  have hpre : idPiU1 ⁻¹ᵁ rectP3 k = rectOpen k := idPiU1_preimage_rectP3 k
  have hpull : secPullback idPiU1_comp_sU1xP3 (le_of_eq hpre.symm) g =
      cov6Gen (fRect k) (q5Rect k) (artIdx j) := by
    dsimp only [g]; rw [secPullback_idPiU1_dehomP3, dehom_gensArtR1]
  have hres := Scheme.basicOpen_res U1_x_TK
    ((idPiU1.app (rectP3 k)).hom (secToΓ sU1xP3 (rectP3 k) g))
    (homOfLE (le_of_eq hpre.symm)).op
  have hle : U1_x_TK.basicOpen ((idPiU1.app (rectP3 k)).hom (secToΓ sU1xP3 (rectP3 k) g)) ≤
      rectOpen k := by
    rw [← hpre]; exact U1_x_TK.basicOpen_le _
  rw [inf_eq_right.mpr hle] at hres
  change U1_x_TK.basicOpen ((idPiU1.app (rectP3 k)).hom (secToΓ sU1xP3 (rectP3 k) g)) = _
  rw [← hres]
  change U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (secPullback idPiU1_comp_sU1xP3 (le_of_eq hpre.symm) g)) = _
  rw [hpull]

/-- Pullback of `dtMulOmegaTK4 k hW c` along `idOmegaU1`: picks up factor `ζ₃` from `Ω_{T_K}`! -/
lemma deRhamPullback_idOmegaU1_dtMulOmegaTK4 (k : Fin 4) {V W : U1_x_TK.Opens}
    (hV : V ≤ rectOpen k) (hW : W ≤ rectOpen k) (hWV : W ≤ idOmegaU1 ⁻¹ᵁ V) (c : Sec sU1xTK V) :
    deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWV) 4 (dtMulOmegaTK4 k hV c) =
      dtMulOmegaTK4 k hW (zeta3K • secPullback idOmegaU1_comp_sU1xTK hWV c) := by
  apply Subtype.ext
  change deRhamAlgMap (secPullback idOmegaU1_comp_sU1xTK hWV)
      (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xTK hV (tRect k))) *
        (c • (deRhamMap (secRes sU1xTK hV) 3 (omegaTK3Rect k)).1)) =
    ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xTK hW (tRect k))) *
      ((zeta3K • secPullback idOmegaU1_comp_sU1xTK hWV c) •
        (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)
  rw [map_mul, deRhamAlgMap_ι, kaehlerMap_D, deRhamAlgMap_smul]
  have hcomm : (secPullback idOmegaU1_comp_sU1xTK hWV).comp (secRes sU1xTK hV) =
      (secRes sU1xTK hW).comp (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)) := by
    ext x
    change secPullback idOmegaU1_comp_sU1xTK hWV (secRes sU1xTK hV x) =
      secRes sU1xTK hW (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) x)
    rw [secPullback_secRes_apply, secRes_secPullback_apply]
  have ht : secPullback idOmegaU1_comp_sU1xTK hWV (secRes sU1xTK hV (tRect k)) = secRes sU1xTK hW (tRect k) := by
    have := AlgHom.congr_fun hcomm (tRect k)
    simpa only [AlgHom.comp_apply, tRect, secPullback_idOmegaU1_fromR1] using this
  have hOm : deRhamAlgMap (secPullback idOmegaU1_comp_sU1xTK hWV)
        (deRhamMap (secRes sU1xTK hV) 3 (omegaTK3Rect k)).1 =
      zeta3K • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1 := by
    have h1 := LinearMap.congr_fun
      (deRhamMap_comp (secPullback idOmegaU1_comp_sU1xTK hWV) (secRes sU1xTK hV) 3) (omegaTK3Rect k)
    have h2 := LinearMap.congr_fun
      (deRhamMap_comp (secRes sU1xTK hW)
        (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)) 3) (omegaTK3Rect k)
    change (deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWV) 3
      (deRhamMap (secRes sU1xTK hV) 3 (omegaTK3Rect k))).1 = _
    rw [← LinearMap.comp_apply, ← h1, hcomm, h2, LinearMap.comp_apply,
      deRhamPullback_idOmegaU1_omegaTK3Rect k, map_smul]; rfl
  rw [ht, hOm, smul_comm (secPullback idOmegaU1_comp_sU1xTK hWV c) zeta3K, smul_assoc]

/-- Pullback of `dtMulOmegaP3 k hV c` along `idPiU1`: picks up factor `-(3 u²)` from `Ω_{ℙ³}`! -/
private lemma deRhamPullback_idPiU1_omegaP3Rect_res (k : Fin 4) {V : U1_x_P3.Opens} {W : U1_x_TK.Opens}
    (hV : V ≤ rectP3 k) (hW : W ≤ rectOpen k) (hWV : W ≤ idPiU1 ⁻¹ᵁ V)
    (hcomm : (secPullback idPiU1_comp_sU1xP3 hWV).comp (secRes sU1xP3 hV) =
      (secRes sU1xTK hW).comp (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm))) :
    deRhamAlgMap (secPullback idPiU1_comp_sU1xP3 hWV)
        (deRhamSecRes sU1xP3 hV 3 (omegaP3Rect k)).1 =
      -((3 * secRes sU1xTK hW (uRect k) ^ 2) • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1) := by
  have h1 := LinearMap.congr_fun
    (deRhamMap_comp (secPullback idPiU1_comp_sU1xP3 hWV) (secRes sU1xP3 hV) 3) (omegaP3Rect k)
  have h2 := LinearMap.congr_fun
    (deRhamMap_comp (secRes sU1xTK hW)
      (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)) 3) (omegaP3Rect k)
  change (deRhamMap (secPullback idPiU1_comp_sU1xP3 hWV) 3
    (deRhamMap (secRes sU1xP3 hV) 3 (omegaP3Rect k))).1 = _
  rw [← LinearMap.comp_apply, ← h1, hcomm, h2, LinearMap.comp_apply,
    deRhamPullback_idPiU1_omegaP3Rect k, map_neg]
  apply congrArg Neg.neg
  rw [deRhamMap_smul, map_mul, map_ofNat, map_pow]; rfl

lemma deRhamPullback_idPiU1_dtMulOmegaP3 (k : Fin 4) {V : U1_x_P3.Opens} {W : U1_x_TK.Opens}
    (hV : V ≤ rectP3 k) (hW : W ≤ rectOpen k) (hWV : W ≤ idPiU1 ⁻¹ᵁ V) (c : Sec sU1xP3 V) :
    deRhamMap (secPullback idPiU1_comp_sU1xP3 hWV) 4 (dtMulOmegaP3 k hV c) =
      dtMulOmegaTK4 k hW (-(3 * secRes sU1xTK hW (uRect k) ^ 2 * secPullback idPiU1_comp_sU1xP3 hWV c)) := by
  apply Subtype.ext
  change deRhamAlgMap (secPullback idPiU1_comp_sU1xP3 hWV)
      (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xP3 hV (tP3 k))) *
        (c • (deRhamSecRes sU1xP3 hV 3 (omegaP3Rect k)).1)) =
    ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xTK hW (tRect k))) *
      ((-(3 * secRes sU1xTK hW (uRect k) ^ 2 * secPullback idPiU1_comp_sU1xP3 hWV c)) •
        (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)
  rw [map_mul, deRhamAlgMap_ι, kaehlerMap_D, deRhamAlgMap_smul]
  have hcomm : (secPullback idPiU1_comp_sU1xP3 hWV).comp (secRes sU1xP3 hV) =
      (secRes sU1xTK hW).comp (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)) := by
    ext x
    change secPullback idPiU1_comp_sU1xP3 hWV (secRes sU1xP3 hV x) =
      secRes sU1xTK hW (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) x)
    rw [secPullback_secRes_apply, secRes_secPullback_apply]
  have ht : secPullback idPiU1_comp_sU1xP3 hWV (secRes sU1xP3 hV (tP3 k)) = secRes sU1xTK hW (tRect k) := by
    have := AlgHom.congr_fun hcomm (tP3 k)
    simpa only [AlgHom.comp_apply, tP3, tRect, secPullback_idPiU1_fromR1P3] using this
  have hOm := deRhamPullback_idPiU1_omegaP3Rect_res k hV hW hWV hcomm
  rw [ht, hOm, smul_neg, smul_smul, neg_smul, mul_comm (secPullback idPiU1_comp_sU1xP3 hWV c)]

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3BridgeAuxBundle where
  artClassU1xP3_eq_artCocycle16P3 := FptGysinBindP3.ArtSysR1.artClassU1xP3_eq_artCocycle16P3
  artClassU1xP3_eq_stdCocycle4P3 := FptGysinBindP3.ArtSysR1.artClassU1xP3_eq_stdCocycle4P3
  dehom_gensArtR1 := FptGysinBindP3.dehom_gensArtR1
  testNumR1P3_isHomogeneous := FptGysinBindP3.testNumR1P3_isHomogeneous
  dehom_testNumR1P3 := FptGysinBindP3.dehom_testNumR1P3
  idOmegaU1_preimage_covArt16 := FptGysinBindP3.idOmegaU1_preimage_covArt16
  idPiU1_preimage_covArt16P3 := FptGysinBindP3.idPiU1_preimage_covArt16P3
  deRhamPullback_idOmegaU1_dtMulOmegaTK4 := FptGysinBindP3.deRhamPullback_idOmegaU1_dtMulOmegaTK4
  deRhamPullback_idPiU1_dtMulOmegaP3 := FptGysinBindP3.deRhamPullback_idPiU1_dtMulOmegaP3
