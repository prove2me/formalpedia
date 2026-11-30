-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sum_kF_mul_prod_le_kx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:29:30.714024+00:00
-- url     : https://prove2.me/submissions/135d09f6-307d-4e81-bd78-e4bb0623110f

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Theorems.hex_99.hex_62.Thm_Formalism_MainNotions_flipOneThree_Pf_dimPol_pos
import Theorems.hex_d7.hex_5a.Thm_Formalism_MainNotions_flipOneThree_Pf_Ne_pos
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hD : RestDims) (K : Cst) (X : Dat) (hm : 1 ≤ X.m) (R : RS X.p X.n') (hK : KeyIneq K X R)
    (A : X.TT → ℕ) (hA : A ∈ Fintype.piFinset (fun _ : X.TT => X.WaP K))
    (B : X.TT → ℕ) (hB : B ∈ Fintype.piFinset (fun _ : X.TT => X.WbP K)) :
    ∑ j ∈ Fintype.piFinset (fun _ : X.TT => Finset.range (X.Jn K + 1)),
        X.kF K R (fun s => A s - j s) (fun s => B s - j s) *
          ∏ s, ((dimHar X.m (A s - j s) (B s - j s) : ℝ) / ((dimPol X.m (A s) : ℝ) * dimPol X.m (B s))) ≤
      X.kx K R A B := by
  have h := hK A hA B hB
  have hNe := Ne_pos R X.m
  have hHH : ((dimHH (m := X.m) R.Kf X.TT (ex A) (ex B) : ℕ) : ℝ) =
      ∏ s, ((dimPol X.m (A s) : ℝ) * dimPol X.m (B s)) := by
    rw [(hD X.p X.n' R X.m hm X.TT A B).1]; push_cast; rfl
  have hPpos : 0 < ∏ s, ((dimPol X.m (A s) : ℝ) * dimPol X.m (B s)) :=
    Finset.prod_pos fun s _ => mul_pos (by exact_mod_cast dimPol_pos _ _) (by exact_mod_cast dimPol_pos _ _)
  rw [hHH] at h
  have hterm : ∀ j : X.TT → ℕ,
      X.kF K R (fun s => A s - j s) (fun s => B s - j s) *
          ∏ s, ((dimHar X.m (A s - j s) (B s - j s) : ℝ) / ((dimPol X.m (A s) : ℝ) * dimPol X.m (B s))) =
      (X.kF K R (fun s => A s - j s) (fun s => B s - j s) *
          dL R (flatW X.m (fun s => A s - j s) (fun s => B s - j s))) *
        (gaussianNumber (X.p ^ X.n') (X.m + 1) / ∏ s, ((dimPol X.m (A s) : ℝ) * dimPol X.m (B s))) := by
    intro j
    unfold dL
    rw [(hD X.p X.n' R X.m hm X.TT (fun s => A s - j s) (fun s => B s - j s)).2, Finset.prod_div_distrib]
    push_cast
    field_simp
  simp only [hterm]
  rw [← Finset.sum_mul]
  calc _ ≤ (X.kx K R A B * ((∏ s, ((dimPol X.m (A s) : ℝ) * dimPol X.m (B s))) / gaussianNumber (X.p ^ X.n') (X.m + 1))) *
        (gaussianNumber (X.p ^ X.n') (X.m + 1) / ∏ s, ((dimPol X.m (A s) : ℝ) * dimPol X.m (B s))) :=
        mul_le_mul_of_nonneg_right h (le_of_lt (div_pos hNe hPpos))
    _ = X.kx K R A B := by field_simp
end Formalism.MainNotions.flipOneThree.Pf
