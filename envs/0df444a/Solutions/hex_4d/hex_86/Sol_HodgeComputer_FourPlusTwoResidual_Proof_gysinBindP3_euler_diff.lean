-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:48:58.407161+00:00
-- url     : https://prove2.me/submissions/b3ee888d-55fc-4343-8c21-df288004cd4c

import Definitions.hex_c5.hex_01.Def_HodgeComputerFPT_GysinBindP3_Geom
import Theorems.hex_70.hex_45.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_part1
import Theorems.hex_6a.hex_2f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_euler_chart

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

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

private lemma omegaP3Rect_val (k : Fin 4) :
    (omegaP3Rect k).1 =
      ((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 0))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 1))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 2)))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_chart.{0}.omegaP3Rect_val k
private lemma omegaP3Rect_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_chart.{0}.omegaP3Rect_chart_change k ℓ hk hℓ

lemma dtMulOmegaP3_res (k : Fin 4) {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W)
    (c : Sec sU1xP3 W) :
    deRhamSecRes sU1xP3 hVW 4 (dtMulOmegaP3 k hW c) =
      dtMulOmegaP3 k (hVW.trans hW) (secRes sU1xP3 hVW c) := by
  apply Subtype.ext
  change deRhamAlgMap (secRes sU1xP3 hVW) (ExteriorAlgebra.ι _ _ * (c • _)) = _
  rw [map_mul, deRhamAlgMap_ι, kaehlerMap_D, deRhamAlgMap_smul]
  have h1 : secRes sU1xP3 hVW (secRes sU1xP3 hW (tP3 k)) = secRes sU1xP3 (hVW.trans hW) (tP3 k) :=
    AlgHom.congr_fun (secRes_comp sU1xP3 hVW hW) (tP3 k)
  have h2 : deRhamAlgMap (secRes sU1xP3 hVW) (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1 =
      (deRhamSecRes sU1xP3 (hVW.trans hW) 3 (omegaP3Rect k)).1 :=
    congrArg Subtype.val (LinearMap.congr_fun (deRhamSecRes_comp sU1xP3 hVW hW 3) (omegaP3Rect k))
  rw [h1, h2]; rfl

lemma dtMulOmegaP3_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 ℓ hℓ c =
      dtMulOmegaP3 k hk (c * secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xP3 hℓ (tP3 ℓ))) *
      (c • (deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ)).1) = _
  have ht : secRes sU1xP3 hℓ (tP3 ℓ) = secRes sU1xP3 hk (tP3 k) :=
    fromR1P3_eq_on_overlap k ℓ hk hℓ tParamR1
  have hom : (deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ)).1 =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • (deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k)).1 :=
    congrArg Subtype.val (omegaP3Rect_chart_change k ℓ hk hℓ)
  rw [ht, hom, smul_smul]; rfl

lemma dtMulOmegaP3_zero (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) :
    dtMulOmegaP3 k hW 0 = 0 := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((0 : Sec sU1xP3 W) • _) = 0
  rw [zero_smul, mul_zero]

lemma dtMulOmegaP3_add (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k)
    (c₁ c₂ : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (c₁ + c₂) = dtMulOmegaP3 k hW c₁ + dtMulOmegaP3 k hW c₂ := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((c₁ + c₂) • _) =
    ExteriorAlgebra.ι _ _ * (c₁ • _) + ExteriorAlgebra.ι _ _ * (c₂ • _)
  rw [add_smul, mul_add]

lemma dtMulOmegaP3_zsmul (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k)
    (n : ℤ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (n • c) = n • dtMulOmegaP3 k hW c := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((n • c) • _) = n • (ExteriorAlgebra.ι _ _ * (c • _))
  rw [smul_assoc, mul_smul_comm]

lemma dtMulOmegaP3_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {W : U1_x_P3.Opens}
    (hW : W ≤ rectP3 k) (c : ι → Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaP3 k hW (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dtMulOmegaP3_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dtMulOmegaP3_add, ih]

/-- Every element of `P3ChartRing k` lies in the `K`-subalgebra generated by `{p3CoordAlg k j}`! -/
lemma p3ChartRing_mem_adjoin (k : Fin 4) (x : P3ChartRing k) :
    x ∈ Algebra.adjoin K (Set.range (p3CoordAlg k)) := by
  obtain ⟨n, p, hp, rfl⟩ := x.mk_surjective P3Grad (x_mem_P3Grad' k)
  have hp_deg : p.IsHomogeneous n := by simpa [P3Grad] using hp
  have hmon : ∀ (m : Fin 4 →₀ ℕ) (c : K) (hm : ∑ j : Fin 4, m j = n),
      HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) n (MvPolynomial.monomial m c)
        (by
          have h1 : (MvPolynomial.monomial m c).IsHomogeneous n :=
            MvPolynomial.isHomogeneous_monomial _ (by
              change ∑ i ∈ m.support, m i = n
              rw [Finset.sum_subset (Finset.subset_univ m.support)
                (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
              exact hm)
          simpa [P3Grad, smul_eq_mul, mul_one] using h1) =
        kToP3ChartRing k c * ∏ j : Fin 4, (p3CoordAlg k j) ^ m j := by
    intro m c hm
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul]
    have hval_prod : ∀ (s : Finset (Fin 4)),
        (∏ j ∈ s, (p3CoordAlg k j) ^ m j).val =
          Localization.mk (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin 4) K) ^ m j)
            (⟨(MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ (∑ j ∈ s, m j), ⟨∑ j ∈ s, m j, rfl⟩⟩ :
              Submonoid.powers (MvPolynomial.X k : MvPolynomial (Fin 4) K)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, pow_zero, HomogeneousLocalization.val_one]
        exact (Localization.mk_one).symm
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
          HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, ih]
        simp only [p3CoordAlg, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
          Localization.mk_pow, Localization.mk_mul]
        congr 1; apply Subtype.ext; simp [pow_one, pow_add]
    have h0 : kToP3ChartRing k c =
        HomogeneousLocalization.mk { deg := 0, num := p3ZeroEquiv c, den := 1, den_mem := one_mem _ } := rfl
    rw [h0, hval_prod Finset.univ]
    simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, Localization.mk_mul]
    congr 1
    · rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    · apply Subtype.ext; simp [hm, one_mul]
  have hval_sum : ∀ (s : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → P3ChartRing k),
      (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [HomogeneousLocalization.val_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
  have hp_eq : HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) n p hp =
      ∑ m ∈ p.support, kToP3ChartRing k (p.coeff m) * ∏ j : Fin 4, (p3CoordAlg k j) ^ m j := by
    apply HomogeneousLocalization.val_injective
    rw [hval_sum]
    have hL : (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) n p hp).val =
        ∑ m ∈ p.support,
          (Localization.mk (MvPolynomial.monomial m (p.coeff m))
            ⟨(MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ n, ⟨n, rfl⟩⟩ :
            Localization (Submonoid.powers (MvPolynomial.X k : MvPolynomial (Fin 4) K))) := by
      let denom : Submonoid.powers (MvPolynomial.X k : MvPolynomial (Fin 4) K) :=
        ⟨(MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ n, ⟨n, rfl⟩⟩
      have hmk : (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) n p hp).val =
          Localization.mk p denom := rfl
      rw [hmk]
      conv_lhs => rw [p.as_sum]
      have hsum_mk : ∀ (s : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 4) K),
          Localization.mk (∑ m ∈ s, f m) denom = ∑ m ∈ s, Localization.mk (f m) denom := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [Localization.mk_zero]
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Localization.add_mk_self]
      exact hsum_mk p.support _
    rw [hL]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_deg : ∑ j : Fin 4, m j = n := by
      have h1 := hp_deg (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
    exact congrArg HomogeneousLocalization.val (hmon m (p.coeff m) hm_deg)
  rw [hp_eq]
  refine Subalgebra.sum_mem _ fun m _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  exact Subalgebra.prod_mem _ fun j _ =>
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (show p3CoordAlg k j ∈ Set.range (p3CoordAlg k) from ⟨j, rfl⟩)) _

/-- `Ω¹(Sec sU1xP3 (rectP3 k))` is generated over `Sec sU1xP3 (rectP3 k)` by `dt` and `d(coordP3 k j)`. -/
lemma kaehler_span_rectP3 (k : Fin 4) (a : Sec sU1xP3 (rectP3 k)) :
    KaehlerDifferential.D K (Sec sU1xP3 (rectP3 k)) a ∈
      Submodule.span (Sec sU1xP3 (rectP3 k))
        ({KaehlerDifferential.D K _ (tP3 k)} ∪
          Set.range (fun j : Fin 4 => KaehlerDifferential.D K _ (coordP3 k j))) := by
  let A := Sec sU1xP3 (rectP3 k)
  let M := Submodule.span A
      ({KaehlerDifferential.D K A (tP3 k)} ∪
        Set.range (fun j : Fin 4 => KaehlerDifferential.D K A (coordP3 k j)))
  let subA : Subalgebra K A :=
    { carrier := {x : A | KaehlerDifferential.D K A x ∈ M}
      mul_mem' := fun {x y} hx hy => by
        change KaehlerDifferential.D K A (x * y) ∈ M
        rw [Derivation.leibniz]
        exact M.add_mem (M.smul_mem x hy) (M.smul_mem y hx)
      one_mem' := by change KaehlerDifferential.D K A 1 ∈ M; rw [Derivation.map_one_eq_zero]; exact M.zero_mem
      add_mem' := fun {x y} hx hy => by change KaehlerDifferential.D K A (x + y) ∈ M; rw [map_add]; exact M.add_mem hx hy
      zero_mem' := by change KaehlerDifferential.D K A 0 ∈ M; rw [map_zero]; exact M.zero_mem
      algebraMap_mem' := fun c => by
        change KaehlerDifferential.D K A (algebraMap K A c) ∈ M
        rw [Derivation.map_algebraMap]; exact M.zero_mem }
  change a ∈ subA
  have hR1 : ∀ r : R1, fromR1P3 k r ∈ subA := fun r => by
    change KaehlerDifferential.D K A (fromR1P3 k r) ∈ M
    rw [← kaehlerMap_D, kaehler_D_R1, kaehlerMap_smul, kaehlerMap_D]
    exact M.smul_mem _ (Submodule.subset_span (Or.inl rfl))
  have hP3 : ∀ b : P3ChartRing k, fromP3 k b ∈ subA := by
    intro b
    have hb := p3ChartRing_mem_adjoin k b
    refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact subA.algebraMap_mem c)
      (fun x y _ _ hx hy => by rw [map_add]; exact subA.add_mem hx hy)
      (fun x y _ _ hx hy => by rw [map_mul]; exact subA.mul_mem hx hy) hb
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hbij := prodDataU1xP3.rect_bij (curveU1Cover1.isAffine 0) (isAffineOpen_p3Open k)
  obtain ⟨t, ht⟩ := hbij.2 a
  rw [← ht]; clear ht
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    have htmul : Algebra.TensorProduct.lift
        (secPullback prodDataU1xP3.h₁ (prodRect_le_fst _ _ ⊤ (p3Open k)))
        (secPullback prodDataU1xP3.h₂ (prodRect_le_snd _ _ ⊤ (p3Open k)))
        (fun _ _ => Commute.all _ _) (u ⊗ₜ[K] v) =
        fromR1P3 k (r1SecEquiv.symm u) * fromP3 k ((p3ChartSecEquiv k).symm v) := by
      rw [Algebra.TensorProduct.lift_tmul]
      change secPullback prodDataU1xP3.h₁ (prodRect_le_fst _ _ ⊤ (p3Open k)) u *
          secPullback prodDataU1xP3.h₂ (prodRect_le_snd _ _ ⊤ (p3Open k)) v =
        secPullback prodDataU1xP3.h₁ (prodRect_le_fst _ _ ⊤ (p3Open k)) (r1SecEquiv (r1SecEquiv.symm u)) *
          secPullback prodDataU1xP3.h₂ (prodRect_le_snd _ _ ⊤ (p3Open k)) (p3ChartSecEquiv k ((p3ChartSecEquiv k).symm v))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [htmul]
    exact subA.mul_mem (hR1 _) (hP3 _)
  | add t₁ t₂ h1 h2 =>
    rw [map_add]; exact subA.add_mem h1 h2

/-- Vertical exterior derivative of `dt ∧ c • Ω_{ℙ³}` vanishes on ANY basic localization
`W ≤ rectP3 k` (`Ω⁵(U₁ × D_+(x_k)) = 0` on 4 coordinates `t, y₀, y₁, y₂`!)! -/
theorem totDiff_dtMulOmegaP3_of_isLocalization (k : Fin 4) {W : U1_x_P3.Opens}
    (hW : W ≤ rectP3 k) (g : Sec sU1xP3 (rectP3 k))
    (hloc : letI : Algebra (Sec sU1xP3 (rectP3 k)) (Sec sU1xP3 W) :=
      (secRes sU1xP3 hW).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xP3 W))
    (c : Sec sU1xP3 W) :
    deRhamTotalDiff K (Sec sU1xP3 W) (dtMulOmegaP3 k hW c).1 = 0 := by
  let A := Sec sU1xP3 W
  let res := secRes sU1xP3 hW
  let dt : ExteriorAlgebra A (KaehlerDifferential K A) :=
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A (res (tP3 k)))
  let dy : Fin 4 → ExteriorAlgebra A (KaehlerDifferential K A) :=
    fun j => ExteriorAlgebra.ι A (KaehlerDifferential.D K A (res (coordP3 k j)))
  have hdy_k : dy k = 0 := by
    dsimp only [dy]; rw [coordP3_self, map_one, Derivation.map_one_eq_zero, map_zero]
  have hω_eq : (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1 =
      ((-1 : K) ^ k.1) • (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) := by
    change deRhamAlgMap res (omegaP3Rect k).1 = _
    rw [omegaP3Rect_val k]
    simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D]
    rfl
  have hdt_sq : dt * dt = 0 := ExteriorAlgebra.ι_sq_zero _
  have hdy_sq : ∀ j : Fin 4, dy j * dy j = 0 := fun j => ExteriorAlgebra.ι_sq_zero _
  have hanti : ∀ x y : KaehlerDifferential K A,
      ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) :=
    fun x y => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
  have hkill_dt : dt * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0 := by
    rw [← mul_assoc, hdt_sq, zero_mul]
  have hkill_dy : ∀ j : Fin 4,
      dy j * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk; rw [hdy_k, zero_mul]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjk
      subst hr
      fin_cases r
      · change dy (k.succAbove 0) * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0
        rw [← mul_assoc, hanti _ _, neg_mul, mul_assoc, ← mul_assoc (dy _), ← mul_assoc (dy _),
          hdy_sq, zero_mul, zero_mul, mul_zero, neg_zero]
      · change dy (k.succAbove 1) * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0
        rw [← mul_assoc, hanti _ _, neg_mul, mul_assoc, ← mul_assoc (dy _), ← mul_assoc (dy _),
          hanti (KaehlerDifferential.D K A (res (coordP3 k (k.succAbove 1)))) _, neg_mul,
          mul_assoc (dy (k.succAbove 0)), hdy_sq, mul_zero, neg_zero, zero_mul, mul_zero, neg_zero]
      · change dy (k.succAbove 2) * (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0
        rw [← mul_assoc, hanti _ _, neg_mul, mul_assoc, ← mul_assoc (dy _), ← mul_assoc (dy _),
          hanti (KaehlerDifferential.D K A (res (coordP3 k (k.succAbove 2)))) _, neg_mul,
          mul_assoc (dy (k.succAbove 0)), hanti (KaehlerDifferential.D K A (res (coordP3 k (k.succAbove 2)))) _,
          mul_neg, neg_neg, mul_assoc (dy (k.succAbove 0)), mul_assoc (dy (k.succAbove 1)),
          hdy_sq, mul_zero, mul_zero, mul_zero, neg_zero]
  have hD_kill : ∀ a : A,
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) *
        (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0 := by
    let Z : Submodule A (KaehlerDifferential K A) :=
      { carrier := {ω | ExteriorAlgebra.ι A ω *
          (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          change ExteriorAlgebra.ι A (x + y) * _ = 0
          rw [map_add, add_mul, hx, hy, add_zero]
        smul_mem' := fun r {x} hx => by
          change ExteriorAlgebra.ι A (r • x) * _ = 0
          rw [map_smul, smul_mul_assoc, hx, smul_zero] }
    have hres_mem : ∀ x : Sec sU1xP3 (rectP3 k), KaehlerDifferential.D K A (res x) ∈ Z := by
      intro x
      have hx := kaehler_span_rectP3 k x
      have hmap : KaehlerDifferential.D K A (res x) = kaehlerMap res (KaehlerDifferential.D K _ x) :=
        (kaehlerMap_D res x).symm
      rw [hmap]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ (rfl | ⟨j, rfl⟩)
        · rw [kaehlerMap_D]; exact hkill_dt
        · rw [kaehlerMap_D]; exact hkill_dy j
      · rw [map_zero]; exact Z.zero_mem
      · intro u v _ _ hu hv; rw [map_add]; exact Z.add_mem hu hv
      · intro r u _ hu; rw [kaehlerMap_smul]; exact Z.smul_mem (res r) hu
    intro a
    let _ : Algebra (Sec sU1xP3 (rectP3 k)) A := res.toRingHom.toAlgebra
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (M := Submonoid.powers g) (S := A) a
    have ha_eq : res s.1 * a = res x := by
      have h1 : a * res s.1 = res x := hxs
      rw [mul_comm, h1]
    have hDa := congrArg (KaehlerDifferential.D K A) ha_eq
    rw [Derivation.leibniz] at hDa
    have hs_unit : IsUnit (res s.1) := IsLocalization.map_units (S := A) s
    have hD_prod : res s.1 • KaehlerDifferential.D K A a ∈ Z := by
      have hsub : res s.1 • KaehlerDifferential.D K A a =
          KaehlerDifferential.D K A (res x) - a • KaehlerDifferential.D K A (res s.1) := by
        rw [← hDa]; abel
      rw [hsub]
      exact Z.sub_mem (hres_mem x) (Z.smul_mem a (hres_mem s.1))
    have hfinal := Z.smul_mem hs_unit.unit⁻¹.1 hD_prod
    rwa [smul_smul, hs_unit.val_inv_mul, one_smul] at hfinal
  have hrew : dt * (c • (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) =
      c • (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) :=
    mul_smul_comm c dt _
  have hd_dt : deRhamTotalDiff K A dt = 0 := deRhamTotalDiff_ι_D K A (res (tP3 k))
  have hd_dy : ∀ j : Fin 4, deRhamTotalDiff K A (dy j) = 0 := fun j =>
    deRhamTotalDiff_ι_D K A (res (coordP3 k j))
  have hd_prod : deRhamTotalDiff K A (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0 := by
    rw [deRhamTotalDiff_mul, hd_dt, zero_mul, zero_add, deRhamTotalDiff_mul, deRhamTotalDiff_mul,
      hd_dy, hd_dy, hd_dy]
    simp
  suffices hinner : deRhamTotalDiff K A
      (c • (dt * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)))) = 0 by
    change deRhamTotalDiff K A (dt * (c • (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1)) = 0
    rw [hω_eq, smul_comm c ((-1 : K) ^ k.1), mul_smul_comm, map_smul, hrew, hinner, smul_zero]
  rw [deRhamTotalDiff_smul, hd_prod, smul_zero, add_zero]
  exact hD_kill c

end FptGysinBindP3

end

universe u

theorem solution : FptGysinBindP3.GysinBindP3EulerDiffBundle.{u} where
  omegaP3_P3_chart_change := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_chart.{0}.omegaP3_P3_chart_change
  omegaP3Rect_chart_change := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_chart.{0}.omegaP3Rect_chart_change
  deRhamPullback_idPiU1_omegaP3Rect := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_chart.{0}.deRhamPullback_idPiU1_omegaP3Rect
  dtMulOmegaP3_res := FptGysinBindP3.dtMulOmegaP3_res
  dtMulOmegaP3_chart_change := FptGysinBindP3.dtMulOmegaP3_chart_change
  dtMulOmegaP3_zero := FptGysinBindP3.dtMulOmegaP3_zero
  dtMulOmegaP3_add := FptGysinBindP3.dtMulOmegaP3_add
  dtMulOmegaP3_zsmul := FptGysinBindP3.dtMulOmegaP3_zsmul
  dtMulOmegaP3_sum := FptGysinBindP3.dtMulOmegaP3_sum
  p3ChartRing_mem_adjoin := FptGysinBindP3.p3ChartRing_mem_adjoin
  totDiff_dtMulOmegaP3_of_isLocalization := FptGysinBindP3.totDiff_dtMulOmegaP3_of_isLocalization
