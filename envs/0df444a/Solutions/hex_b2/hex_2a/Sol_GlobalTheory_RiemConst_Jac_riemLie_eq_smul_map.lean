-- Prove2me | solution 1 for GlobalTheory.RiemConst.Jac.riemLie_eq_smul_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:26:40.953595+00:00
-- url     : https://prove2.me/submissions/c59ca8e2-9301-4936-bf9d-37c48d26349e

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormDetStrongContragredientDomRestrictAnnihilato
import Definitions.hex_9b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLieAlgebraEntriesOrthonormalFrameStatement
import Definitions.hex_68.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyInnerReEqStrictLowerAddDiagImStatement
import Definitions.hex_4b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyEqOfStrictLowerOfDiagImStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu
import Theorems.hex_d8.hex_be.Thm_GlobalTheory_RiemConst_Jac_addHaar_eq_gram
import Theorems.hex_16.hex_c8.Thm_GlobalTheory_RiemConst_Jac_skew_of_mem
import Theorems.hex_11.hex_7d.Thm_GlobalTheory_RiemConst_Jac_re_inner_skew
import Theorems.hex_17.hex_a3.Thm_GlobalTheory_RiemConst_Jac_eq_of_skew
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_RiemConst_Jac_frameL_apply
import Theorems.hex_77.hex_c4.Thm_GlobalTheory_RiemConst_Jac_fromFrame_frameL
import Theorems.hex_b7.hex_29.Thm_GlobalTheory_RiemConst_Jac_gram_angles
import Theorems.hex_89.hex_e8.Thm_GlobalTheory_RiemConst_Jac_angles_zero
import Theorems.hex_af.hex_0e.Thm_GlobalTheory_RiemConst_Jac_measurePreserving_curry_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_35.Thm_GlobalTheory_strongContragredient_apply
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.strongContragredient_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RiemConst GlobalTheory.RiemConst.Jac
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.RiemConst.Jac
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (x : Frame X.Ψ r) (hr : 1 ≤ r) (hx : IsOrth X x) (D : ChartSp X →L[ℝ] (X.Ψ → Fin r → Fin r → ℂ))
    (hD : ∀ w : ChartSp X, D w ∈ realLie X.Ψ X.Gm ∧
      (∀ τ a b, b < a → inFrame x (D w) τ a b = nmat X w.1 τ a b) ∧
      ∀ τ a, inFrame x (D w) τ a a = Complex.I * (angles (w.2 τ) a : ℂ)) :
    Function.Injective D ∧ riemLie X.Ψ X.Gm x =
      ENNReal.ofReal (2 ^ nd X * Real.sqrt r ^ X.Ψ.card) • (volume : Measure (ChartSp X)).map D := by
  classical
  have hinj : Function.Injective D := by
    intro w w' h
    have h1 : w.1 = w'.1 := by
      ext j
      obtain ⟨⟨τ, ⟨⟨a, b⟩, hab⟩⟩, rfl⟩ := (Fintype.equivFin (Ent X)).surjective j
      have := (hD w).2.1 τ a b hab
      rw [h, (hD w').2.1 τ a b hab] at this
      simpa [nmat, hab] using this.symm
    have h2 : w.2 = w'.2 := by
      funext τ k
      have := (hD w).2.2 τ ⟨k, by omega⟩
      rw [h, (hD w').2.2] at this
      have := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero this)
      simpa [angles] using this.symm
    exact Prod.ext h1 h2
  refine ⟨hinj, ?_⟩
  set s : Fin r → ℝ := fun a => sgn X.p0 a with hs_def
  have hs : ∀ a, s a * s a = 1 := fun a => by simp only [hs_def, sgn]; split_ifs <;> norm_num
  have hfv := fromFrame_frameL X x hx
  set S := (realLie X.Ψ X.Gm).comap (fromFrame x) with hS
  have hmem : ∀ w, frameL x (D w) ∈ S := fun w => by
    rw [hS, Submodule.mem_comap, hfv]; exact (hD w).1
  let T0 : ChartSp X →ₗ[ℝ] S := (frameL x ∘ₗ D.toLinearMap).codRestrict S hmem
  have hT0 : ∀ w, (T0 w : EuclideanSpace ℂ (X.Ψ × Fin r × Fin r)) = frameL x (D w) := fun w => rfl
  have hskw : ∀ w, (∀ τ a b, frameL x (D w) (τ, b, a) = -((s a * s b : ℝ) : ℂ) * conj (frameL x (D w) (τ, a, b))) ∧
      ∀ τ, ∑ a, frameL x (D w) (τ, a, a) = 0 := fun w =>
    skew_of_mem X x hx _ (by rw [hfv]; exact (hD w).1)
  have hT0inj : Function.Injective T0 := by
    intro w w' h
    apply hinj
    have := congrArg (fun Y : S => fromFrame x Y.1) h
    simpa only [hT0, hfv] using this
  have hT0surj : Function.Surjective T0 := by
    intro Y
    have hY := skew_of_mem X x hx Y.1 Y.2
    let w : ChartSp X := (WithLp.toLp 2 fun j => Y.1 (((Fintype.equivFin (Ent X)).symm j).1,
        ((Fintype.equivFin (Ent X)).symm j).2.1.1, ((Fintype.equivFin (Ent X)).symm j).2.1.2),
      fun τ k => (Y.1 (τ, ⟨k, by omega⟩, ⟨k, by omega⟩)).im)
    refine ⟨w, Subtype.ext ?_⟩
    rw [hT0]
    have key := eq_of_skew s hs (fun p => frameL x (D w) p) (fun p => Y.1 p) (hskw w).1 (hskw w).2 hY.1 hY.2
      (fun τ a b hab => by
        simp only [frameL_apply, (hD w).2.1 τ a b hab, nmat, dif_pos hab, w, PiLp.toLp_apply, Equiv.symm_apply_apply])
      (fun τ a ha => by
        simp only [frameL_apply, (hD w).2.2 τ a, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, zero_add, angles, dif_pos (show (a : ℕ) < r - 1 by omega), w])
    ext p
    exact congrFun key p
  let T : ChartSp X ≃ₗ[ℝ] S := LinearEquiv.ofBijective T0 ⟨hT0inj, hT0surj⟩
  have hTw : ∀ w, ((T w : S) : EuclideanSpace ℂ (X.Ψ × Fin r × Fin r)) = frameL x (D w) := fun w => rfl

  have hinner : ∀ w w' : ChartSp X, (inner ℝ (T w) (T w') : ℝ) =
      2 * (inner ℝ w.1 w'.1 : ℝ) + ∑ τ, ∑ a, angles (w.2 τ) a * angles (w'.2 τ) a := by
    intro w w'
    rw [Submodule.coe_inner, hTw, hTw, PiLp.inner_apply, PiLp.inner_apply]
    simp only [Complex.inner]
    have hre := re_inner_skew s hs (fun p => frameL x (D w) p) (fun p => frameL x (D w') p) (hskw w).1 (hskw w').1
    have hlow : ∀ (v : ChartSp X) (q : Ent X), frameL x (D v) (q.1, q.2.1.1, q.2.1.2) =
        v.1 (Fintype.equivFin (Ent X) q) := by
      intro v q
      rw [frameL_apply, (hD v).2.1 _ _ _ q.2.2]
      simp only [nmat, dif_pos q.2.2]
    have hdg : ∀ (v : ChartSp X) τ a, (frameL x (D v) (τ, a, a)).im = angles (v.2 τ) a := by
      intro v τ a
      rw [frameL_apply, (hD v).2.2]; simp
    calc _ = ∑ p, (conj (frameL x (D w) p) * frameL x (D w') p).re :=
          Finset.sum_congr rfl fun p _ => by rw [mul_comm]
      _ = _ := hre
      _ = _ := by
          simp only [hlow, hdg]
          congr 2
          exact (Equiv.sum_comp (Fintype.equivFin (Ent X)) (fun j => (conj (w.1 j) * w'.1 j).re)).trans
            (Finset.sum_congr rfl fun j _ => by rw [mul_comm])

  let b1 := stdOrthonormalBasis ℝ (V (nd X))
  let b2 : Module.Basis (X.Ψ × Fin (r - 1)) ℝ (X.Ψ → Fin (r - 1) → ℝ) :=
    (Pi.basisFun ℝ (X.Ψ × Fin (r - 1))).map (LinearEquiv.curry ℝ ℝ X.Ψ (Fin (r - 1)))
  let e := b1.toBasis.prod b2
  have hb2 : ∀ p τ k, b2 p τ k = if (τ, k) = p then 1 else 0 := by
    intro p τ k; simp [b2, Pi.single_apply]
  have hvol2 : b2.addHaar = volume := by
    have h1 := Module.Basis.map_addHaar (Pi.basisFun ℝ (X.Ψ × Fin (r - 1)))
      (LinearEquiv.curry ℝ ℝ X.Ψ (Fin (r - 1))).toContinuousLinearEquiv
    have h2 : (Pi.basisFun ℝ (X.Ψ × Fin (r - 1))).addHaar = volume := by
      rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
    rw [h2] at h1
    have h3 : b2.addHaar = Measure.map (LinearEquiv.curry ℝ ℝ X.Ψ (Fin (r - 1))).toContinuousLinearEquiv volume :=
      h1.symm
    rw [h3]
    exact (measurePreserving_curry_real X.Ψ (Fin (r - 1))).map_eq
  have hvol : e.addHaar = (volume : Measure (ChartSp X)) := by
    rw [Module.Basis.prod_addHaar, OrthonormalBasis.addHaar_eq_volume, hvol2]; rfl
  have hgram : (Matrix.of fun i j => (inner ℝ (T (e i)) (T (e j)) : ℝ)) =
      Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix _ _ ℝ)) 0 0
        (Matrix.kroneckerMap (· * ·) (1 : Matrix X.Ψ X.Ψ ℝ)
          (1 + Matrix.replicateCol Unit (fun _ : Fin (r - 1) => (1 : ℝ)) *
            Matrix.replicateRow Unit (fun _ : Fin (r - 1) => (1 : ℝ)))) := by
    have he1 : ∀ i, e (Sum.inl i) = (b1 i, 0) := fun i => by simp [e]
    have he2 : ∀ p, e (Sum.inr p) = (0, b2 p) := fun p => by simp [e]
    have hon := orthonormal_iff_ite.mp b1.orthonormal
    ext i j
    rcases i with i | ⟨τ, k⟩ <;> rcases j with j | ⟨τ', k'⟩
    · simp only [Matrix.of_apply, hinner, he1, Pi.zero_apply, angles_zero, mul_zero, Finset.sum_const_zero,
        add_zero, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply, hon, smul_eq_mul]
    · simp [hinner, he1, he2, angles_zero]
    · simp [hinner, he1, he2, angles_zero]
    · simp only [Matrix.of_apply, hinner, he2, inner_zero_left, mul_zero, zero_add, Matrix.fromBlocks_apply₂₂]
      rw [Matrix.kroneckerMap_apply]
      exact gram_angles hr τ τ' k k' _ _ (hb2 _) (hb2 _)
  have hdet : (Matrix.of fun i j => (inner ℝ (T (e i)) (T (e j)) : ℝ)).det =
      2 ^ (2 * nd X) * (r : ℝ) ^ X.Ψ.card := by
    rw [hgram, Matrix.det_fromBlocks_zero₂₁, Matrix.det_kronecker, Matrix.det_one_add_replicateCol_mul_replicateRow]
    have hfr : Module.finrank ℝ (V (nd X)) = 2 * nd X := by
      rw [← Module.finrank_mul_finrank ℝ ℂ]; simp
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hfr, Matrix.det_one, one_pow, one_mul,
      Fintype.card_coe]
    congr 2
    simp [dotProduct, Nat.cast_sub hr]
  have hK : Real.sqrt (2 ^ (2 * nd X) * (r : ℝ) ^ X.Ψ.card) = 2 ^ nd X * Real.sqrt r ^ X.Ψ.card := by
    have h1 : (2 : ℝ) ^ (2 * nd X) = (2 ^ nd X) ^ 2 := by rw [← pow_mul, mul_comm]
    have h2 : (r : ℝ) ^ X.Ψ.card = (Real.sqrt r ^ X.Ψ.card) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg r)]
    rw [h1, h2, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hmeasT : Measurable (fun w : ChartSp X => T w) :=
    (LinearMap.continuous_of_finiteDimensional (T : ChartSp X →ₗ[ℝ] S)).measurable
  have hf : Measurable (fun Y : S => fromFrame x Y.1) :=
    ((LinearMap.continuous_of_finiteDimensional (fromFrame x)).comp continuous_subtype_val).measurable
  show Measure.map (fun Y : S => fromFrame x Y.1) (stdOrthonormalBasis ℝ S).toBasis.addHaar = _
  rw [addHaar_eq_gram (stdOrthonormalBasis ℝ S) e T, hdet, hK, Measure.map_smul, Measure.map_map hf hmeasT, hvol]
  congr 2
  funext w
  exact hfv (D w)
end GlobalTheory.RiemConst.Jac
