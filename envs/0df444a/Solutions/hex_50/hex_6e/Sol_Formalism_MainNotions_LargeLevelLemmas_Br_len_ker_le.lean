-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.Br.len_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:33:33.853767+00:00
-- url     : https://prove2.me/submissions/e9742918-b084-4e5b-81d7-161e1d710db1

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type*} [Ring A]
  [Algebra O A] {δ : Type*} [Fintype δ] {Q : Type*} [AddCommGroup Q] [Module O Q]
namespace Formalism.MainNotions.LargeLevelLemmas.Br
theorem _root_.solution (F : A →ₗ[O] Matrix δ δ O) (κ : (δ → KO O) →ₗ[O] Q)
    (hκ : Function.Injective κ) (actQ : Matrix δ δ O → Q →ₗ[O] Q)
    (hact : ∀ B v, actQ B (κ v) = κ (relMap O (KO O) B v)) {g m : ℕ}
    (P : Matrix (Fin m) (Fin g) A) (H : Submodule O (Fin g → Q))
    (hH : ∀ w : Fin g → Q, (∀ θ ∈ Submodule.span O (Set.range (fun k => P k)),
      ∑ j, actQ (F (θ j)) (w j) = 0) → w ∈ H) :
    Module.length O (LinearMap.ker (relMap O (KO O) (bigRect F P))) ≤ Module.length O H := by
  classical
  let φ : (Fin g × δ → KO O) →ₗ[O] (Fin g → Q) :=
    LinearMap.pi fun j => κ.comp (LinearMap.funLeft O (KO O) (Prod.mk j))
  have hφinj : Function.Injective φ := by
    intro v w hvw
    funext x
    obtain ⟨j, b⟩ := x
    have h1 : κ (fun b => v (j, b)) = κ (fun b => w (j, b)) := congrFun hvw j
    exact congrFun (hκ h1) b
  have hmem : ∀ v ∈ LinearMap.ker (relMap O (KO O) (bigRect F P)), φ v ∈ H := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    apply hH
    intro θ hθ
    let L : (Fin g → A) →ₗ[O] (δ → KO O) :=
      { toFun := fun θ => ∑ j, relMap O (KO O) (F (θ j)) (fun b => v (j, b))
        map_add' := fun θ θ' => by
          funext b
          simp [relMap, Finset.sum_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c θ => by
          funext b
          simp [relMap, Finset.sum_apply, Finset.smul_sum, smul_smul] }
    have hL : θ ∈ LinearMap.ker L := by
      refine Submodule.span_le.mpr ?_ hθ
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext b
      have hk := congrFun hv (k, b)
      simpa [L, relMap, bigRect, Fintype.sum_prod_type, Finset.sum_apply] using hk
    rw [LinearMap.mem_ker] at hL
    have hs : ∑ j, actQ (F (θ j)) (φ v j) = κ (L θ) := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hact _ _
    rw [hs, hL, map_zero]
  let ψ : LinearMap.ker (relMap O (KO O) (bigRect F P)) →ₗ[O] H :=
    LinearMap.codRestrict H (φ.comp (LinearMap.ker _).subtype) fun v => hmem v v.2
  have hψ : Function.Injective ψ := by
    intro v w hvw
    apply Subtype.ext
    apply hφinj
    exact congrArg Subtype.val hvw
  first
  | exact Module.length_le_of_injective ψ hψ
  | exact Module.length_le_of_injective hψ
end Formalism.MainNotions.LargeLevelLemmas.Br
