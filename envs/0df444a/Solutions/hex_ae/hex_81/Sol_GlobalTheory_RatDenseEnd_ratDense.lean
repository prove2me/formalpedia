-- Prove2me | solution 1 for GlobalTheory.RatDenseEnd.ratDense
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:28:57.777126+00:00
-- url     : https://prove2.me/submissions/8ebb4f40-976a-46dc-b297-2713c5a532f2

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_cf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MvPolynomialClearDenominatorsEval
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocal
import Definitions.hex_72.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfVanishSkewHermitianStatement
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformSkewMemUnitaryGroupStatement
import Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutesAllOfCommutesRationalUnitaryPoints
import Theorems.hex_2e.hex_42.Thm_GlobalTheory_CMTypePlaces_places_bijective
import Theorems.hex_d7.hex_22.Thm_GlobalTheory_ParIndex_gram_det_ne
import Theorems.hex_90.hex_fb.Thm_GlobalTheory_ParIndex_gram_herm
import Theorems.hex_e0.hex_95.Thm_GlobalTheory_RatDenseEnd_cayleyInv
import Theorems.hex_60.hex_cd.Thm_GlobalTheory_RatDenseEnd_map_inv_hom
import Theorems.hex_84.hex_fa.Thm_GlobalTheory_RatDenseEnd_sig_ne_id
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_T_cayleyTransform_skew_mem_unitaryGroup
import Theorems.hex_08.hex_a1.Thm_GlobalTheory_T_mvPolynomial_eq_zero_of_vanish_skewHermitian
import Theorems.hex_a6.hex_84.Thm_GlobalTheory_clearDenominators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatDenseEnd
theorem solution (D : D7) (V : Formalism.BasicNotions.TH.HSp D)
    (Q : MvPolynomial (D.what₂.Tau × Fin V.rank × Fin V.rank) ℂ)
    (hQ : ∀ γE : GL (Fin V.rank) D.host.E, γE ∈ Formalism.UG.UJ (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram →
      MvPolynomial.eval (fun p => Formalism.BasicNotions.TH.tauE D p.1
        ((γE : Matrix (Fin V.rank) (Fin V.rank) D.host.E) p.2.1 p.2.2)) Q = 0) :
    Q = 0 := by
  classical
  rcases isEmpty_or_nonempty D.what₂.Tau with hT | hT
  · apply MvPolynomial.funext
    intro x
    have h1 := hQ 1 (one_mem _)
    have hx : x = fun p => Formalism.BasicNotions.TH.tauE D p.1
        (((1 : GL (Fin V.rank) D.host.E) : Matrix (Fin V.rank) (Fin V.rank) D.host.E) p.2.1 p.2.2) :=
      funext fun p => isEmptyElim p.1
    rw [map_zero, hx]
    exact h1
  let Vv : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) (MvPolynomial (D.what₂.Tau × Fin V.rank × Fin V.rank) ℂ) :=
    fun σ => Matrix.of fun i j => MvPolynomial.X (σ, i, j)
  let P : D.what₂.Tau × Fin V.rank × Fin V.rank → MvPolynomial (D.what₂.Tau × Fin V.rank × Fin V.rank) ℂ :=
    fun p => ((1 + Vv p.1) * (1 - Vv p.1).adjugate) p.2.1 p.2.2
  let Dd : D.what₂.Tau × Fin V.rank × Fin V.rank → MvPolynomial (D.what₂.Tau × Fin V.rank × Fin V.rank) ℂ :=
    fun p => (1 - Vv p.1).det
  obtain ⟨G, M, hGM⟩ := GlobalTheory.clearDenominators Q P Dd
  have evV : ∀ (y : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) σ,
      (Vv σ).map (MvPolynomial.eval (pt y)) = y σ := by
    intro y σ; ext i j; simp [Vv, pt]
  have evDet : ∀ (y : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) σ,
      MvPolynomial.eval (pt y) ((1 - Vv σ).det) = (1 - y σ).det := by
    intro y σ
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _),
      Matrix.map_one _ (map_zero _) (map_one _), evV]
  have evDet' : ∀ (y : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) σ,
      MvPolynomial.eval (pt y) ((1 + Vv σ).det) = (1 + y σ).det := by
    intro y σ
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _),
      Matrix.map_one _ (map_zero _) (map_one _), evV]
  have evP : ∀ (y : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ), (∀ σ, (1 - y σ).det ≠ 0) →
      (fun p => MvPolynomial.eval (pt y) (P p) / MvPolynomial.eval (pt y) (Dd p)) =
        pt (fun σ => (1 + y σ) * (1 - y σ)⁻¹) := by
    intro y hy
    funext p
    have hm : ((1 + Vv p.1) * (1 - Vv p.1).adjugate).map (MvPolynomial.eval (pt y)) =
        (1 + y p.1) * (1 - y p.1).adjugate := by
      rw [Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
        RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _),
        Matrix.map_one _ (map_zero _) (map_one _), evV]
    have hP : MvPolynomial.eval (pt y) (P p) = ((1 + y p.1) * (1 - y p.1).adjugate) p.2.1 p.2.2 := by
      rw [← hm]; rfl
    rw [hP, show MvPolynomial.eval (pt y) (Dd p) = (1 - y p.1).det from evDet y p.1]
    simp only [pt, Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [div_eq_inv_mul]
  have hQ' : G * ∏ σ, (1 - Vv σ).det = 0 := by
    refine GlobalTheory.T.mvPolynomial_eq_zero_of_vanish_skewHermitian D.host.F D.host.E D.sp.cm.sig (fun x => star_star x) (sig_ne_id D) D.sp.cm.deg2
      (Formalism.BasicNotions.TH.tauE D) ?_ V.rank V.gram (GlobalTheory.ParIndex.gram_herm D V) (GlobalTheory.ParIndex.gram_det_ne D V) _ ?_
    · intro τ τ' h
      exact (GlobalTheory.CMTypePlaces.places_bijective D).1 (by simp only at h ⊢; rw [h])
    intro S hS
    let y : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ := fun τ => S.map (Formalism.BasicNotions.TH.tauE D τ)
    have hpt : (fun p : D.what₂.Tau × Fin V.rank × Fin V.rank => Formalism.BasicNotions.TH.tauE D p.1 (S p.2.1 p.2.2)) = pt y := rfl
    rw [hpt]
    have hdS : ∀ τ, (1 - y τ).det = Formalism.BasicNotions.TH.tauE D τ (1 - S).det := by
      intro τ
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _),
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [map_mul, map_prod]
    simp only [evDet, hdS]
    by_cases h0 : (1 - S).det = 0
    · obtain ⟨τ0⟩ := hT
      rw [Finset.prod_eq_zero (Finset.mem_univ τ0) (by rw [h0, map_zero]), mul_zero]
    · have hJ := GlobalTheory.ParIndex.gram_det_ne D V
      obtain ⟨γ, hγ, hγv⟩ : ∃ γ : GL (Fin V.rank) D.host.E,
          γ ∈ Formalism.UG.UJ (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram ∧
            (γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E) = (1 + S) * (1 - S)⁻¹ := by
        first
          | exact GlobalTheory.T.cayleyTransform_skew_mem_unitaryGroup (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram S hS h0
          | exact GlobalTheory.T.cayleyTransform_skew_mem_unitaryGroup (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram S hS hJ h0
          | exact GlobalTheory.T.cayleyTransform_skew_mem_unitaryGroup (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram S hJ hS h0
      have hne : ∀ τ, (1 - y τ).det ≠ 0 := fun τ => by
        rw [hdS]; exact (map_ne_zero _).2 h0
      have hDy : ∀ p, MvPolynomial.eval (pt y) (Dd p) ≠ 0 := fun p => by
        rw [show MvPolynomial.eval (pt y) (Dd p) = _ from evDet _ p.1]; exact hne p.1
      obtain ⟨-, hG⟩ := hGM _ hDy
      rw [hG, evP _ hne]
      have hc : pt (fun σ => (1 + y σ) * (1 - y σ)⁻¹) = fun p => Formalism.BasicNotions.TH.tauE D p.1
          ((γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E) p.2.1 p.2.2) := by
        funext p
        have e : (1 + y p.1) * (1 - y p.1)⁻¹ = ((γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E)).map
            (Formalism.BasicNotions.TH.tauE D p.1) := by
          rw [hγv, Matrix.map_mul, map_inv_hom, Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _),
            Matrix.map_one _ (map_zero _) (map_one _)]
        simp only [pt, e, Matrix.map_apply]
      rw [hc, hQ γ hγ, mul_zero, zero_mul]
  have hprod : (∏ σ, (1 - Vv σ).det) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (pt (fun _ => (0 : Matrix (Fin V.rank) (Fin V.rank) ℂ)))) h
    simp only [map_prod, evDet, sub_zero, Matrix.det_one, Finset.prod_const_one, map_zero] at this
    exact one_ne_zero this
  have hG0 : G = 0 := (mul_eq_zero.1 hQ').resolve_right hprod
  have hX : ∀ x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ, (∀ τ, (1 + x τ).det ≠ 0) →
      MvPolynomial.eval (pt x) Q = 0 := by
    intro x hx
    choose Y hYd hYX using fun τ => cayleyInv (x τ) (hx τ)
    have hDY : ∀ p, MvPolynomial.eval (pt Y) (Dd p) ≠ 0 := fun p => by
      rw [show MvPolynomial.eval (pt Y) (Dd p) = _ from evDet Y p.1]; exact hYd p.1
    obtain ⟨hM, hG⟩ := hGM _ hDY
    rw [hG0, map_zero, evP _ hYd, show (fun σ => (1 + Y σ) * (1 - Y σ)⁻¹) = x from funext hYX] at hG
    exact (mul_eq_zero.1 hG.symm).resolve_left hM
  have hprod2 : (∏ σ, (1 + Vv σ).det) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (pt (fun _ => (0 : Matrix (Fin V.rank) (Fin V.rank) ℂ)))) h
    simp only [map_prod, evDet', add_zero, Matrix.det_one, Finset.prod_const_one, map_zero] at this
    exact one_ne_zero this
  have hz : Q * ∏ σ, (1 + Vv σ).det = 0 := by
    apply MvPolynomial.funext
    intro z
    let x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ := fun τ => Matrix.of fun i j => z (τ, i, j)
    have hzx : z = pt x := rfl
    rw [map_zero, hzx, map_mul, map_prod]
    simp only [evDet']
    by_cases hx : ∀ τ, (1 + x τ).det ≠ 0
    · rw [hX x hx, zero_mul]
    · push_neg at hx
      obtain ⟨τ, hτ⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ τ) hτ, mul_zero]
  exact (mul_eq_zero.1 hz).resolve_right hprod2
