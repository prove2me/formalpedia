-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.fh_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:29:26.573227+00:00
-- url     : https://prove2.me/submissions/d0b5701d-622e-4eba-b957-05aee53f5ab2

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
import Theorems.hex_90.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_Jm_allPos
import Theorems.hex_b8.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_diag_conj
import Theorems.hex_df.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_not_cdom
import Theorems.hex_ab.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_conj_all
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



set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : KG (fun _ : Fin k => true) →* unitary (H →L[ℂ] H))
  (dτ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (H →L[ℂ] H))
  (hder : ∀ X, inK (fun _ : Fin k => true) X → ∀ γ : ℝ → KG (fun _ : Fin k => true),
    (∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
      HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (dτ X) 0)
  (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
  (hσ : ∀ g : KG (fun _ : Fin k => true), σ (toMK g) = ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
include hder hσ
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {Λ : Fin k → ℝ}
    (hK5 : ∀ (μ : Fin k → ℝ) (v : H), v ∈ (⊤ : Submodule ℂ H) → v ≠ 0 →
      Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset (fun _ : Fin k => true)) σ μ v → Formalism.MainNotions.S.CDom (fun _ : Fin k => true) μ Λ)
    {w : H} (hw : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset (fun _ : Fin k => true)) σ Λ w) (a b : Fin k) (hab : a < b) :
    dτ (Matrix.single a b 1) w = 0 := by
  have hJ : Jm (fun _ : Fin k => true) = 1 := fh_Jm_allPos
  by_contra hne
  refine fh_not_cdom hab (hK5 _ (dτ (Matrix.single a b 1) w) Submodule.mem_top hne ?_)
  intro θ hθ
  set d : Fin k → ℂ := fun c => Complex.exp ((θ c : ℂ) * Complex.I) with hd
  have hD1 : star (Matrix.diagonal d) * Matrix.diagonal d = 1 := Matrix.mem_unitaryGroup_iff'.mp hθ.1
  have hD2 : Matrix.diagonal d * star (Matrix.diagonal d) = 1 := Matrix.mem_unitaryGroup_iff.mp hθ.1
  let u0 : (Matrix (Fin k) (Fin k) ℂ)ˣ := ⟨Matrix.diagonal d, star (Matrix.diagonal d), hD2, hD1⟩
  have huJ : u0 ∈ UJ (fun _ : Fin k => true) := by
    show (Matrix.diagonal d)ᴴ * Jm (fun _ : Fin k => true) * Matrix.diagonal d = Jm (fun _ : Fin k => true)
    rw [hJ, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hD1]
  let g0 : UJ (fun _ : Fin k => true) := ⟨u0, huJ⟩
  let g : KG (fun _ : Fin k => true) := ⟨g0, hθ⟩
  have hg : toMK g = Matrix.diagonal d := rfl
  have hU1 : star ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1 :=
    Unitary.star_mul_self_of_mem (τ g).2
  have hcomm : ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * dτ (Matrix.single a b 1) =
      dτ (toMK g * Matrix.single a b 1 * star (toMK g)) * ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
    rw [← fh_conj_all τ dτ hder g, mul_assoc _ (star _) _, hU1, mul_one]
  have h3 : ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) w =
      Complex.exp (((∑ c, Λ c * θ c : ℝ) : ℂ) * Complex.I) • w := by
    rw [← hσ, hg]
    exact hw θ hθ
  have h2 := congrArg (fun T : H →L[ℂ] H => T w) hcomm
  simp only [ContinuousLinearMap.mul_apply] at h2
  rw [hg, fh_diag_conj, h3] at h2
  rw [← hg, hσ, h2, map_smul, LinearMap.map_smul, ContinuousLinearMap.smul_apply, smul_smul]
  congr 1
  have hs : ∑ c, (Λ + Pi.single a 1 - Pi.single b 1 : Fin k → ℝ) c * θ c = (∑ c, Λ c * θ c) + θ a - θ b := by
    simp [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply]
  have hst : star (d b) = Complex.exp (-((θ b : ℂ) * Complex.I)) := by
    rw [hd, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [hs, hst, hd]
  simp only
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring
end ReciprocityTheory.ChartRestriction.DS.HW
