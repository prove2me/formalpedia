-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.isSSRep_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:32:13.70727+00:00
-- url     : https://prove2.me/submissions/5fac015e-5202-4b28-a405-a72e3b824824

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {Γ : Type} [Group Γ] {a : ℕ}
variable {K L : Type} [Field K] [Field L] [Algebra K L]
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (ρ : Γ →* GL (Fin a) K) (hs : IsSSRep (mapRep (algebraMap K L) ρ)) : IsSSRep ρ := by
  obtain ⟨s, hs1⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  have hs2 : ∀ x : K, s (algebraMap K L x) = x := fun x => LinearMap.congr_fun hs1 x
  let ext : (Fin a → K) →ₗ[K] (Fin a → L) := (Algebra.linearMap K L).compLeft (Fin a)
  let res : (Fin a → L) →ₗ[K] (Fin a → K) := s.compLeft (Fin a)
  have hre : ∀ v, res (ext v) = v := fun v => funext fun j => hs2 (v j)
  have hρL : ∀ g, ((mapRep (algebraMap K L) ρ g : GL (Fin a) L) : Matrix (Fin a) (Fin a) L) =
      (ρ g : Matrix (Fin a) (Fin a) K).map (algebraMap K L) := fun g => rfl
  have hext : ∀ (M : Matrix (Fin a) (Fin a) K) v, ext (M.mulVec v) = (M.map (algebraMap K L)).mulVec (ext v) := by
    intro M v
    funext j
    exact RingHom.map_mulVec (algebraMap K L) M v j
  have hres : ∀ (M : Matrix (Fin a) (Fin a) K) y, res ((M.map (algebraMap K L)).mulVec y) = M.mulVec (res y) := by
    intro M y
    funext j
    show s (∑ b, algebraMap K L (M j b) * y b) = ∑ b, M j b * s (y b)
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  intro W hW
  let WL : Submodule L (Fin a → L) := Submodule.span L (ext '' W)
  have hWL : IsInv (mapRep (algebraMap K L) ρ) WL := by
    intro g y hy
    have : WL.map ((ρ g : Matrix (Fin a) (Fin a) K).map (algebraMap K L)).mulVecLin ≤ WL := by
      rw [Submodule.map_span_le]
      rintro _ ⟨w, hw, rfl⟩
      rw [Matrix.mulVecLin_apply, ← hext]
      exact Submodule.subset_span ⟨_, hW g w hw, rfl⟩
    exact this ⟨y, hy, rfl⟩
  obtain ⟨WL', hWL', hc⟩ := hs WL hWL
  have hresW : ∀ y ∈ WL, ∀ c : L, res (c • y) ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      intro c
      have : res (c • ext w) = s c • w := by
        funext j
        show s (c * algebraMap K L (w j)) = s c * w j
        rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      rw [this]
      exact W.smul_mem _ hw
    | zero => intro c; simp
    | add y z _ _ hy hz => intro c; rw [smul_add, map_add]; exact W.add_mem (hy c) (hz c)
    | smul d y _ hy => intro c; rw [smul_smul]; exact hy _
  let πL : (Fin a → L) →ₗ[L] (Fin a → L) := WL.subtype ∘ₗ Submodule.projectionOnto WL WL' hc
  have hπmem : ∀ y, πL y ∈ WL := fun y => (Submodule.projectionOnto WL WL' hc y).2
  have hπl : ∀ y ∈ WL, πL y = y := by
    intro y hy
    show ((Submodule.projectionOnto WL WL' hc y : WL) : Fin a → L) = y
    rw [Submodule.projectionOnto_apply_left hc ⟨y, hy⟩]
  have hπr : ∀ y ∈ WL', πL y = 0 := by
    intro y hy
    show ((Submodule.projectionOnto WL WL' hc y : WL) : Fin a → L) = 0
    rw [(Submodule.projectionOnto_apply_eq_zero_iff hc).2 hy]
    rfl
  have hπsub : ∀ y, y - πL y ∈ WL' := by
    intro y
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hc, map_sub, sub_eq_zero]
    apply Subtype.ext
    exact (hπl _ (hπmem y)).symm
  have hπeq : ∀ g y, πL (((ρ g : Matrix (Fin a) (Fin a) K).map (algebraMap K L)).mulVec y) =
      ((ρ g : Matrix (Fin a) (Fin a) K).map (algebraMap K L)).mulVec (πL y) := by
    intro g y
    have h1 : y = πL y + (y - πL y) := by abel
    conv_lhs => rw [h1, Matrix.mulVec_add, map_add]
    have e1 : πL (((ρ g : Matrix (Fin a) (Fin a) K).map (algebraMap K L)).mulVec (πL y)) =
        ((ρ g : Matrix (Fin a) (Fin a) K).map (algebraMap K L)).mulVec (πL y) := hπl _ (hWL g _ (hπmem y))
    have e2 : πL (((ρ g : Matrix (Fin a) (Fin a) K).map (algebraMap K L)).mulVec (y - πL y)) = 0 :=
      hπr _ (hWL' g _ (hπsub y))
    rw [e1, e2, add_zero]
  let p : (Fin a → K) →ₗ[K] (Fin a → K) := res ∘ₗ (πL.restrictScalars K) ∘ₗ ext
  have hpW : ∀ v, p v ∈ W := by
    intro v
    have := hresW _ (hπmem (ext v)) 1
    rwa [one_smul] at this
  have hpid : ∀ w ∈ W, p w = w := by
    intro w hw
    show res (πL (ext w)) = w
    rw [hπl _ (Submodule.subset_span ⟨w, hw, rfl⟩), hre]
  have hpeq : ∀ g v, p ((ρ g : Matrix (Fin a) (Fin a) K).mulVec v) =
      (ρ g : Matrix (Fin a) (Fin a) K).mulVec (p v) := by
    intro g v
    show res (πL (ext _)) = _
    rw [hext, hπeq, hres]
    rfl
  refine ⟨LinearMap.ker p, ?_, ?_⟩
  · intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hpeq, hv, Matrix.mulVec_zero]
  · have := LinearMap.isCompl_of_proj (f := p.codRestrict W hpW) (fun x => Subtype.ext (hpid x x.2))
    rwa [LinearMap.ker_codRestrict] at this
end Formalism.MainNotions.SumRepresentations
