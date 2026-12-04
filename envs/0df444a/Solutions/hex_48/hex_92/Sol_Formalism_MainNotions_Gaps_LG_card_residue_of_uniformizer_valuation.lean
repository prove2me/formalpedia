-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.card_residue_of_uniformizer_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:26.565453+00:00
-- url     : https://prove2.me/submissions/092f6cfb-8264-4cec-887d-9a9f668323c8

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Theorems.hex_dc.hex_a1.Thm_Formalism_MainNotions_Gaps_LG_fm_incl_mem
import Theorems.hex_45.hex_49.Thm_Formalism_MainNotions_Gaps_LG_fm_mem_latS
import Theorems.hex_ad.hex_20.Thm_Formalism_MainNotions_Gaps_LG_fm_rho_surj
import Theorems.hex_d5.hex_8e.Thm_Formalism_MainNotions_Gaps_LG_fm_rho_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fc.hex_b9.Thm_Formalism_MainNotions_Gaps_LevGap_LbOf_eq_latT
import Theorems.hex_d1.hex_5b.Thm_Formalism_MainNotions_Gaps_LevGap_Ld_eq
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_05.hex_1d.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_ne
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {k : ℕ} (P : Par F E k)
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (hk : 0 < k) (hJ : P.J = 1) (pzc : 𝓞 E) (hc : (pzc : E) = P.σ (P.pz : E))
    (hz : (P.pz : E) ≠ 0) (v : HeightOneSpectrum (𝓞 F)) (s : SplitCore P.σ v)
    (h1 : Valued.v (s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).1 = WithZero.exp (-1 : ℤ))
    (h2 : Valued.v (s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).2 = 1) :
    Nat.card (P.fM v) = Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) := by
  classical
  let i0 : Fin k := ⟨0, hk⟩
  let ι : E →+* E ⊗[F] v.adicCompletion F := inclE (F := F) (E := E) (v.adicCompletion F)
  have hzc : P.σ (P.pz : E) ≠ 0 := (map_ne_zero _).2 hz
  have hinv : ι (P.σ (P.pz : E)) * ι (P.σ (P.pz : E))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hzc, map_one]
  have hLb : P.LbV v = latS (F := F) (v.adicCompletion F) (intV E v)
      (LevGap.diagLat (LevGap.vecAt i0 (P.pz : E))) := by
    unfold Par.LbV Par.Lb; rw [LevGap.LbOf_eq_latT hk]; rfl
  have hLd : P.LdV v = latS (F := F) (v.adicCompletion F) (intV E v)
      (LevGap.diagLat (LevGap.vecAt i0 (P.σ (P.pz : E))⁻¹)) := by
    unfold Par.LdV; rw [LevGap.Ld_eq hk P hJ hz]
  have memLb : ∀ y, y ∈ P.LbV v ↔ ∀ i, ∃ c : intV E v,
      y i = ι (LevGap.vecAt i0 (P.pz : E) i) * (c : E ⊗[F] v.adicCompletion F) := fun y => by
    rw [hLb]; exact fm_mem_latS v _ y
  have memLd : ∀ y, y ∈ P.LdV v ↔ ∀ i, ∃ c : intV E v,
      y i = ι (LevGap.vecAt i0 (P.σ (P.pz : E))⁻¹ i) * (c : E ⊗[F] v.adicCompletion F) := fun y => by
    rw [hLd]; exact fm_mem_latS v _ y
  let sp : intV E v := ⟨ι (pzc : E), fm_incl_mem v pzc⟩
  have hc0 : ∀ y : P.LdV v, ι (P.σ (P.pz : E)) * y.1 i0 ∈ intV E v := by
    intro y
    obtain ⟨c, hc'⟩ := (memLd y.1).1 y.2 i0
    rw [hc', LevGap.vecAt_same, ← mul_assoc, hinv, one_mul]
    exact c.2
  let c0 : P.LdV v →ₗ[intV E v] intV E v :=
    { toFun := fun y => ⟨ι (P.σ (P.pz : E)) * y.1 i0, hc0 y⟩
      map_add' := fun x y => Subtype.ext (by
        show ι (P.σ (P.pz : E)) * (x.1 i0 + y.1 i0) = ι (P.σ (P.pz : E)) * x.1 i0 + ι (P.σ (P.pz : E)) * y.1 i0
        ring)
      map_smul' := fun r y => Subtype.ext (by
        show ι (P.σ (P.pz : E)) * ((r : E ⊗[F] v.adicCompletion F) * y.1 i0) =
          (r : E ⊗[F] v.adicCompletion F) * (ι (P.σ (P.pz : E)) * y.1 i0)
        ring) }
  let _ : Module (intV E v) (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Module.compHom _ (fm_rho s)
  let ρl : intV E v →ₗ[intV E v] IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
    { toFun := fm_rho s
      map_add' := map_add _
      map_smul' := fun r x => by
        show fm_rho s (r * x) = fm_rho s r * fm_rho s x
        exact map_mul _ _ _ }
  let θ : P.LdV v →ₗ[intV E v] IsLocalRing.ResidueField (v.adicCompletionIntegers F) := ρl.comp c0
  have hθ : ∀ y, θ y = fm_rho s (c0 y) := fun _ => rfl
  have hsm : ∀ (r : intV E v) (y : P.LdV v), θ (r • y) = fm_rho s r * θ y := fun r y => by
    rw [map_smul]; rfl
  have hu0 : (Pi.single i0 (ι (P.σ (P.pz : E))⁻¹) : Fin k → E ⊗[F] v.adicCompletion F) ∈ P.LdV v := by
    rw [memLd]
    intro i
    by_cases hi : i = i0
    · subst hi
      exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne hi]⟩
  let u0 : P.LdV v := ⟨_, hu0⟩
  have hc0u : c0 u0 = 1 := Subtype.ext (by
    show ι (P.σ (P.pz : E)) * (Pi.single i0 (ι (P.σ (P.pz : E))⁻¹) : Fin k → E ⊗[F] v.adicCompletion F) i0 = 1
    rw [Pi.single_eq_same, hinv])
  have hsurj : Function.Surjective θ := by
    intro y
    obtain ⟨c, rfl⟩ := fm_rho_surj s y
    refine ⟨c • u0, ?_⟩
    rw [hsm, hθ, hc0u, map_one, mul_one]
  have hzero := fm_rho_eq_zero s (P.pzV v) h1 h2
  have hker : LinearMap.ker θ = P.fKer v := by
    apply le_antisymm
    · intro y hy
      have hy' : fm_rho s (c0 y) = 0 := hy
      obtain ⟨z, hz'⟩ := (hzero _).1 hy'
      have hz'' : ι (P.σ (P.pz : E)) * y.1 i0 = ι (P.pz : E) * (z : E ⊗[F] v.adicCompletion F) :=
        congrArg Subtype.val hz'
      unfold Par.fKer
      rw [Submodule.mem_sup]
      refine ⟨y - P.pzV v • (z • u0), ?_, P.pzV v • (z • u0), ⟨z • u0, rfl⟩, sub_add_cancel _ _⟩
      show (y - P.pzV v • (z • u0)).1 ∈ P.LbV v
      rw [memLb]
      intro i
      have hcoord : (y - P.pzV v • (z • u0)).1 i = y.1 i - ι (P.pz : E) * ((z : E ⊗[F] v.adicCompletion F) *
          (Pi.single i0 (ι (P.σ (P.pz : E))⁻¹) : Fin k → E ⊗[F] v.adicCompletion F) i) := rfl
      rw [hcoord]
      by_cases hi : i = i0
      · subst hi
        refine ⟨0, ?_⟩
        rw [Pi.single_eq_same]
        have : y.1 i0 = ι (P.σ (P.pz : E))⁻¹ * (ι (P.σ (P.pz : E)) * y.1 i0) := by
          rw [← mul_assoc, mul_comm (ι (P.σ (P.pz : E))⁻¹), hinv, one_mul]
        rw [this, hz'']
        simp only [ZeroMemClass.coe_zero, mul_zero]
        ring
      · obtain ⟨c, hc'⟩ := (memLd y.1).1 y.2 i
        refine ⟨c, ?_⟩
        rw [Pi.single_eq_of_ne hi, mul_zero, mul_zero, sub_zero, hc', LevGap.vecAt_ne hi, LevGap.vecAt_ne hi]
    · unfold Par.fKer
      apply sup_le
      · intro y hy
        have hy' : y.1 ∈ P.LbV v := hy
        obtain ⟨c, hc'⟩ := (memLb _).1 hy' i0
        rw [LinearMap.mem_ker, hθ, hzero]
        refine ⟨sp * c, Subtype.ext ?_⟩
        show ι (P.σ (P.pz : E)) * y.1 i0 = ι (P.pz : E) * (ι (pzc : E) * (c : E ⊗[F] v.adicCompletion F))
        rw [hc', LevGap.vecAt_same, hc]
        ring
      · rintro _ ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        show θ (P.pzV v • y) = 0
        rw [hsm, (hzero _).2 ⟨1, (mul_one _).symm⟩, zero_mul]
  show Nat.card (P.LdV v ⧸ P.fKer v) = _
  rw [← hker]
  exact Nat.card_congr (θ.quotKerEquivOfSurjective hsurj).toEquiv
end Formalism.MainNotions.Gaps.LG
