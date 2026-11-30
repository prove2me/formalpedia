-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.sig_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:10:38.030679+00:00
-- url     : https://prove2.me/submissions/68570ad5-7d3e-4f14-8463-16c8a59f1a42

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Definitions.hex_3c.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmooth
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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


section
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
section cf
variable {D : RealPlaceData k r Wp Wq} {X : SigData k r}
private theorem semiExp_lemma_7 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [FiniteDimensional ℂ 𝔸]
    {H A B : 𝔸} (h : H * A = B * H) : H * NormedSpace.exp A = NormedSpace.exp B * H := by
  haveI : CompleteSpace 𝔸 := FiniteDimensional.complete ℂ 𝔸
  have hA := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hB := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B
  have hpow : ∀ n : ℕ, H * A ^ n = B ^ n * H := fun n =>
    (SemiconjBy.pow_right (show SemiconjBy H A B from h) n).eq
  refine (hA.mul_left H).unique ?_
  have hB' := hB.mul_right H
  convert hB' using 1
  funext n
  rw [mul_smul_comm, smul_mul_assoc, hpow n]
private theorem semiExp_lemma_8 {H A B : Mat k r} (h : H * A = B * H) :
    H * NormedSpace.exp A = NormedSpace.exp B * H :=
  @semiExp_lemma_7 (Mat k r) Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra _ H A B h
private theorem expGV_lemma_9 {Y : Mat k r} (hY : inLie k r Y) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • Y) ∈ GV k r := by
  show (NormedSpace.exp ((s : ℂ) • Y))ᴴ * Hpk k r * NormedSpace.exp ((s : ℂ) • Y) = Hpk k r
  have hHY : Hpk k r * Y = -(Yᴴ * Hpk k r) := eq_neg_of_add_eq_zero_right hY
  have hs : Hpk k r * ((s : ℂ) • Y) = (-((s : ℂ) • Yᴴ)) * Hpk k r := by
    rw [mul_smul_comm, hHY, neg_mul, smul_neg, smul_mul_assoc]
  have hc : (NormedSpace.exp ((s : ℂ) • Y))ᴴ = NormedSpace.exp ((s : ℂ) • Yᴴ) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  rw [hc, Matrix.mul_assoc, semiExp_lemma_8 hs, ← Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl ((s : ℂ) • Yᴴ)).neg_right), add_neg_cancel,
    NormedSpace.exp_zero, Matrix.one_mul]
end cf
section decay
variable {D : RealPlaceData k r Wp Wq} {X : SigData k r}
end decay
section ck
variable {D : RealPlaceData k r Wp Wq} {X : SigData k r}
end ck
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 SmoothA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end ReciprocityTheory.ChartRestriction.DS.Mult1
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {D : RealPlaceData k r Wp Wq} {X : SigData k r}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {Φ : Mat k r → ℂ} (hΦ : TG Φ) {Y : Mat k r} (hY : inLie k r Y) (t : ℝ) :
    X.σ (NormedSpace.exp (t • Y)) (V D X Φ) = V D X (fun x => Φ (NormedSpace.exp (t • (-Y)) * x)) := by
  haveI := X.hC
  have hrep := X.rep
  have hc : (t • Y : Mat k r) = (t : ℂ) • Y := by
    ext i j
    simp
  have hG : NormedSpace.exp (t • Y) ∈ GV k r := by
    rw [hc]
    exact expGV_lemma_9 hY t
  have hinv : NormedSpace.exp (t • -Y) * NormedSpace.exp (t • Y) = 1 := by
    rw [smul_neg, ← Matrix.exp_add_of_commute _ _ ((Commute.refl (t • Y)).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  have hinv' : NormedSpace.exp (t • Y) * NormedSpace.exp (t • -Y) = 1 := by
    rw [smul_neg, ← Matrix.exp_add_of_commute _ _ ((Commute.refl (t • Y)).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]
  have hct : ∀ a : Mat k r, Continuous (lmulM (k := k) (r := r) a) := fun a => by
    unfold lmulM
    exact continuous_const.matrix_mul continuous_id
  let L : X.Hs →ₗᵢ[ℂ] X.Hs := ⟨(X.σ (NormedSpace.exp (t • Y))).toLinearMap, hrep.2.1 _ hG⟩
  let e : Mt k r ≃ᵐ Mt k r :=
    { toFun := lmulM (NormedSpace.exp (t • Y))
      invFun := lmulM (NormedSpace.exp (t • -Y))
      left_inv := fun x => by
        show NormedSpace.exp (t • -Y) * (NormedSpace.exp (t • Y) * Matrix.of x) = x
        rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
        rfl
      right_inv := fun x => by
        show NormedSpace.exp (t • Y) * (NormedSpace.exp (t • -Y) * Matrix.of x) = x
        rw [← Matrix.mul_assoc, hinv', Matrix.one_mul]
        rfl
      measurable_toFun := (hct _).measurable
      measurable_invFun := (hct _).measurable }
  have hmap : Measure.map e D.μG = D.μG := by
    rw [show (⇑e : Mt k r → Mt k r) = lmulM (NormedSpace.exp (t • Y)) from rfl]
    exact D.haarG.left _ hG
  have hae : ∀ᵐ g ∂D.μG, (Matrix.of g : Mat k r) ∈ GV k r := ae_iff.mpr D.haarG.conc
  show X.σ (NormedSpace.exp (t • Y)) (∫ g : Mt k r, Φ (Matrix.of g) • X.σ (Matrix.of g) X.w ∂D.μG) =
    ∫ g : Mt k r, Φ (NormedSpace.exp (t • -Y) * Matrix.of g) • X.σ (Matrix.of g) X.w ∂D.μG
  have e1 : X.σ (NormedSpace.exp (t • Y)) (∫ g : Mt k r, Φ (Matrix.of g) • X.σ (Matrix.of g) X.w ∂D.μG) =
      ∫ g : Mt k r, X.σ (NormedSpace.exp (t • Y)) (Φ (Matrix.of g) • X.σ (Matrix.of g) X.w) ∂D.μG :=
    (L.integral_comp_comm _).symm
  rw [e1]
  conv_rhs => rw [← hmap]
  rw [integral_map_equiv]
  refine integral_congr_ae (hae.mono fun g hg => ?_)
  beta_reduce
  show X.σ (NormedSpace.exp (t • Y)) (Φ (Matrix.of g) • X.σ (Matrix.of g) X.w) =
    Φ (NormedSpace.exp (t • -Y) * (NormedSpace.exp (t • Y) * Matrix.of g)) •
      X.σ (NormedSpace.exp (t • Y) * Matrix.of g) X.w
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, map_smul, hrep.1.2 _ hG _ hg, ContinuousLinearMap.comp_apply]
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
