-- Prove2me | solution 1 for GlobalTheory.RowStab.exists_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:08:42.780978+00:00
-- url     : https://prove2.me/submissions/15cb0dcd-59f7-42c2-8338-0f4b809712f3

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ec.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIpowSmulOfSmulMem
import Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianUnipotentGeneratorMapIsometryStatement
import Definitions.hex_c8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianUnipotentGeneratorMapCompNegStatement
import Definitions.hex_0f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReferenceLatticeMemOfMemInnerSpanStatement
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RefLatticeStabilizerMiddleBottomLayers
import Theorems.hex_09.hex_7e.Thm_GlobalTheory_RowStab_pair_mem
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_RowStab_e_mem_X
import Theorems.hex_1a.hex_21.Thm_GlobalTheory_RowStab_c_ne
import Theorems.hex_6b.hex_75.Thm_P2M_GlobalTheory_RowStab_e__eq_efb2b04d4493
import Theorems.hex_78.hex_43.Thm_GlobalTheory_RowStab_e_mem_II
import Theorems.hex_7b.hex_fd.Thm_P2M_GlobalTheory_RowStab_B_e__e_e8680c3b3a81
import Theorems.hex_d3.hex_6f.Thm_GlobalTheory_RowStab_Wn_B_e
import Theorems.hex_18.hex_1b.Thm_P2M_GlobalTheory_RowStab_Wn_B_e__3e6e6d0bd3be
import Theorems.hex_48.hex_45.Thm_GlobalTheory_RowStab_mem_JJ
import Theorems.hex_62.hex_e5.Thm_GlobalTheory_RowStab_gen_fix
import Theorems.hex_df.hex_49.Thm_GlobalTheory_RowStab_gen_perp
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_RowStab_gen_ref
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_63.Thm_GlobalTheory_DegCnt_NFGeom_c_ne
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_DegCnt_NFGeom_e_mem_II
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_T_hermitianUnipotentGeneratorMap_comp_neg
import Theorems.hex_35.hex_43.Thm_GlobalTheory_T_hermitianUnipotentGeneratorMap_isometry
import Theorems.hex_18.hex_fd.Thm_GlobalTheory_UnipStab_common_unipotent_stabiliser
import Theorems.hex_94.hex_90.Thm_GlobalTheory_UnipStab_e_mem_X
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.RowStab
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.RowStab
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (N : NF H r) (L : Submodule (𝓞 K) V) (hz : N.F.z ∈ L)
    (hzW : N.F.z ∈ N.Wn) (hL : ∀ x ∈ L, ∀ y ∈ L, H.B x y ∈ (1 : Submodule (𝓞 K) K))
    (ρ : Fin r → V) (c : Fin r → Fin r → K) (hρW : ∀ b, ρ b ∈ N.Wn)
    (hρ : ∀ b : Fin r, N.j ≤ b.val → ρ b ∈ ipow N.𝔡 (-((r : ℤ) - b.val)) • (L ⊓ rs (𝓞 K) N.Wn))
    (hcI : ∀ a b : Fin r, N.j ≤ a.val → N.j ≤ b.val → c a b ∈ ipow N.𝔡 (-((r : ℤ) - a.val) - ((r : ℤ) - b.val)))
    (hc : ∀ a b, star (c a b) + c b a + H.B (ρ a) (ρ b) = 0) :
    ∃ s ∈ N.Gam (N.Ref L), ∀ v, s v = gen H (JJ N) (eF N) ρ c v := by
  set c' : Fin r → Fin r → K := fun a b => -c a b - H.B (ρ b) (ρ a) with hc'
  have hee : ∀ a b, H.B (eF N a) (eF N b) = 0 := N.F.iso
  have hρe : ∀ a b, H.B (ρ a) (eF N b) = 0 := fun a b => Wn_B_e N (hρW a) b
  have hρe' : ∀ a b, H.B ((-ρ) a) (eF N b) = 0 := fun a b => by simp [hρe]
  have comp1 : ∀ v, gen H (JJ N) (eF N) ρ c (gen H (JJ N) (eF N) (-ρ) c' v) = v :=
    GlobalTheory.T.hermitianUnipotentGeneratorMap_comp_neg H (JJ N) (eF N) ρ c c' hee hρe (fun a b => by simp only [hc']; ring)
  have comp2 : ∀ v, gen H (JJ N) (eF N) (-ρ) c' (gen H (JJ N) (eF N) ρ c v) = v := by
    have := GlobalTheory.T.hermitianUnipotentGeneratorMap_comp_neg H (JJ N) (eF N) (-ρ) c' c hee hρe' (fun a b => by
      simp only [hc', Pi.neg_apply, map_neg, LinearMap.neg_apply, neg_neg]; ring)
    simpa [neg_neg] using this
  set g := gen H (JJ N) (eF N) ρ c with hg
  let s : V ≃ₗ[K] V := LinearEquiv.ofLinear g (gen H (JJ N) (eF N) (-ρ) c')
    (LinearMap.ext comp1) (LinearMap.ext comp2)
  have hs : ∀ v, s v = g v := fun v => rfl
  have hM : ∀ x ∈ L ⊓ rs (𝓞 K) N.Wn, ∀ y ∈ L ⊓ rs (𝓞 K) N.Wn, H.B x y ∈ (1 : Submodule (𝓞 K) K) :=
    fun x hx y hy => hL x hx.1 y hy.1
  have hisom : ∀ u v, H.B (g u) (g v) = H.B u v := GlobalTheory.T.hermitianUnipotentGeneratorMap_isometry H (JJ N) (eF N) ρ c hee hρe hc
  have hbij : Function.Bijective (s : V →ₗ[K] V) := s.bijective
  have cus := GlobalTheory.UnipStab.common_unipotent_stabiliser K V H hK r N
  refine ⟨s, Subgroup.mem_inf.mpr ⟨(cus.1 s).mpr ⟨⟨hisom, hbij, ?_, ?_⟩, ⟨hisom, hbij, ?_, ?_⟩⟩, ?_⟩, hs⟩
  · intro a
    show g (N.F.e a.castSucc) - N.F.e a.castSucc ∈ _
    rw [hg, gen_fix (JJ N) (eF N) ρ c (fun b _ => N.F.iso a b)
      (fun b _ => by rw [← H.herm, show H.B (ρ b) (N.F.e a.castSucc) = 0 from hρe b a, star_zero]), sub_self]
    exact zero_mem _
  · intro y hy
    show g y - y ∈ _
    rw [hg, gen_perp (JJ N) (eF N) ρ c (fun b _ => by rw [← H.herm, eF, hy b, star_zero]), sub_sub_cancel_left]
    exact neg_mem (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (e_mem_X N b))
  · intro a
    show g (N.F'.e a.castSucc) - N.F'.e a.castSucc ∈ _
    rw [hg, gen_fix (JJ N) (eF N) ρ c (fun b hb => B_e'_e N a b ((mem_JJ N b).mp hb))
      (fun b _ => by rw [← H.herm, Wn_B_e' N (hρW b) a, star_zero]), sub_self]
    exact zero_mem _
  · intro y hy
    show g y - y ∈ _
    have h1 : ∀ b ∈ JJ N, H.B y (eF N b) = 0 := by
      intro b hb
      have h := hy b
      rw [e'_eq N b ((mem_JJ N b).mp hb), map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      rw [← H.herm, eF, (mul_eq_zero.mp h).resolve_left (c_ne N), star_zero]
    rw [hg, gen_perp (JJ N) (eF N) ρ c h1, sub_sub_cancel_left]
    exact neg_mem (Submodule.sum_mem _ fun b hb =>
      Submodule.smul_mem _ _ (e_mem_II N b ((mem_JJ N b).mp hb)).2)
  · rw [MulAction.mem_stabilizer_iff]
    show (N.Ref L).map ((s : V →ₗ[K] V).restrictScalars (𝓞 K)) = N.Ref L
    have href := gen_ref N L hz hzW hL ρ c hρW hρ hcI
    have href' := gen_ref N L hz hzW hL (-ρ) c' (fun b => neg_mem (hρW b))
      (fun b hb => by rw [Pi.neg_apply]; exact neg_mem (hρ b hb)) (by
        intro a b ha hb
        have h1 : H.B (ρ b) (ρ a) ∈ ipow N.𝔡 (-((r : ℤ) - a.val) - ((r : ℤ) - b.val)) := by
          have := pair_mem N.𝔡_ne N.𝔡_star hM (hρ b hb) (hρ a ha)
          rwa [show -((r : ℤ) - b.val) + -((r : ℤ) - a.val) = -((r : ℤ) - a.val) - ((r : ℤ) - b.val) by ring]
            at this
        show -c a b - H.B (ρ b) (ρ a) ∈ _
        exact sub_mem (neg_mem (hcI a b ha hb)) h1)
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      intro v hv; exact href v hv
    · intro v hv
      exact Submodule.mem_map.mpr ⟨_, href' v hv, comp1 v⟩
end GlobalTheory.RowStab
