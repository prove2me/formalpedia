-- Prove2me | solution 1 for GlobalTheory.ExtDict.dict_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:59:59.0568+00:00
-- url     : https://prove2.me/submissions/41748f0f-0a19-475d-b156-67b391c2dac8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Theorems.hex_b8.hex_d3.Thm_GlobalTheory_ExtDict_agree_closed_subgroup
import Theorems.hex_77.hex_d1.Thm_GlobalTheory_ExtDict_one_tmul_injective
import Theorems.hex_be.hex_90.Thm_GlobalTheory_ExtDict_ses_tensor
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_ExtDict_lTensor_TWmap
import Theorems.hex_f7.hex_1a.Thm_GlobalTheory_ExtDict_lTensor_TWact
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
namespace GlobalTheory.ExtDict
theorem _root_.solution (S : Sit) (E : S.Comparison₂) [IsTopologicalRing S.LL] [T2Space S.LL]
    (hR : Function.Injective (algebraMap S.O S.RW))
    (hDel : S.PD.p = 2 → S.W.DelF = {1})
    (hdens : ∀ A : Subgroup S.G, IsClosed (A : Set S.G) → (∀ g, S.W.resΓ g ∈ S.W.DelF → g ∈ A) →
      (∀ g, S.W.resΓ g = S.W.gamK → g ∈ A) → ∀ g, g ∈ A)
    (T Yt Z : LocLat S.G S.Qp S.LL S.O) (ι : LatHom T.L Yt.L) (π : LatHom Yt.L Z.L)
    (hs : IsSESLat (Qp := S.Qp) ι π) (yt : ↥Yt.L.T) (z : ↥Z.L.T) (e : S.W.DD Yt)
    (hz : (z : Z.V) = π.f yt) (he : E.jD Z (S.W.map π e) = (1 : S.RW) ⊗ₜ[S.O] z)
    (hδ : ∀ δ ∈ S.W.DelF, S.W.γD Yt δ e = e) (pr : ↥(S.W.wachCocyclesDelta T))
    (h1 : S.W.map ι (pr : S.W.DD T × S.W.DD T).1 = S.W.φD Yt e - e)
    (h2 : S.W.map ι (pr : S.W.DD T × S.W.DD T).2 = S.W.γD Yt S.W.gamK e - e)
    (c : ↥(latticeCocycles T.L)) (hc : ∀ g : S.G, ι.f ((c : S.G → T.V) g) = Yt.ρ g yt - yt) :
    S.W.clK T pr = Submodule.Quotient.mk c := by
  obtain ⟨hinj, hex⟩ := ses_tensor (R := S.RW) ι π hs
  have hjι : ∀ x, E.jD Yt (S.W.map ι x) = (resT ι).lTensor S.RW (E.jD T x) := E.jD_map ι
  have hjπ : ∀ x, E.jD Z (S.W.map π x) = (resT π).lTensor S.RW (E.jD Yt x) := E.jD_map π
  obtain ⟨b, hb⟩ : ∃ b, (resT ι).lTensor S.RW b = E.jD Yt e - (1 : S.RW) ⊗ₜ[S.O] yt := by
    apply (hex _).1
    rw [map_sub, ← hjπ, he, LinearMap.lTensor_tmul, show resT π yt = z from Subtype.ext hz.symm,
      sub_self]
  have hφ : TWmap S.φR T b - b = E.jD T (pr : S.W.DD T × S.W.DD T).1 := by
    apply hinj
    rw [map_sub, lTensor_TWmap, hb, ← hjι, h1, map_sub, map_sub, E.jD_φ]
    have : TWmap S.φR Yt ((1 : S.RW) ⊗ₜ[S.O] yt) = (1 : S.RW) ⊗ₜ[S.O] yt := by simp [TWmap]
    rw [this]
    abel
  obtain ⟨c', hc', hval⟩ := E.clK_def hDel T pr b hφ
  rw [← hc']
  congr 1
  obtain ⟨A, hA, hmem⟩ := agree_closed_subgroup T c' c
  have key : ∀ g : S.G, ∀ t : ↥T.L.T, (t : T.V) = (c' : S.G → T.V) g →
      (resT ι).lTensor S.RW ((1 : S.RW) ⊗ₜ[S.O] t) =
        E.jD Yt (S.W.γD Yt (S.W.resΓ g) e - e) -
          (resT ι).lTensor S.RW (TWact (S.gR g) T g b - b) → g ∈ A := by
    intro g t ht h
    rw [hmem, ← ht]
    rw [map_sub (E.jD Yt), E.jD_act, map_sub, lTensor_TWact, hb, map_sub] at h
    have e1 : TWact (S.gR g) Yt g ((1 : S.RW) ⊗ₜ[S.O] yt) = (1 : S.RW) ⊗ₜ[S.O] Yt.actT g yt := by
      simp [TWact]
    rw [e1, LinearMap.lTensor_tmul] at h
    have e2 : resT ι t = Yt.actT g yt - yt := by
      apply one_tmul_injective hR Yt
      change (1 : S.RW) ⊗ₜ[S.O] resT ι t = (1 : S.RW) ⊗ₜ[S.O] (Yt.actT g yt - yt)
      rw [h, tmul_sub]
      abel
    apply hs.1
    rw [hc]
    exact congrArg Subtype.val e2
  have hT : ∀ g, (c' : S.G → T.V) g ∈ T.L.T := fun g => c'.2.2 g (Set.mem_univ g)
  apply Subtype.ext
  funext g
  refine (hmem g).1 (hdens A hA (fun g hg => ?_) (fun g hg => ?_) g)
  · refine key g ⟨_, hT g⟩ rfl ?_
    rw [(hval g ⟨_, hT g⟩ rfl).1 hg, hδ _ hg, sub_self, map_zero, zero_sub, map_neg]
  · refine key g ⟨_, hT g⟩ rfl ?_
    rw [(hval g ⟨_, hT g⟩ rfl).2 hg, hg, map_sub, ← hjι, h2]
end GlobalTheory.ExtDict
