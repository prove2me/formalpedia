-- Prove2me | solution 1 for GlobalTheory.ArchLineModulus.map_mul_right_lineStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:38:57.090137+00:00
-- url     : https://prove2.me/submissions/e555b450-69cd-4258-82d7-7a39c4f75521

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_d3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseB
import Definitions.hex_57.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSignatureDropsByPlane
import Definitions.hex_7f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerModulusHaar
import Theorems.hex_ab.hex_38.Thm_GlobalTheory_ArchLineModulus_map_mul_right_of_retract
import Theorems.hex_6e.hex_c9.Thm_GlobalTheory_ArchLineModulus_compArch_of_mem
import Theorems.hex_8d.hex_cb.Thm_GlobalTheory_ArchLineModulus_commute_compArch
import Theorems.hex_14.hex_20.Thm_GlobalTheory_ArchLineModulus_compArch_line
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_4d.hex_1d.Thm_GlobalTheory_IwKInt_levi_section
import Theorems.hex_2d.hex_d7.Thm_GlobalTheory_IwKInt_modular_lineStab
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_41.hex_40.Thm_GlobalTheory_LeviSec_leviSection_props
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4e.hex_fe.Thm_GlobalTheory_ThK_ConeEuler_compArch_mem
import Theorems.hex_41.hex_d8.Thm_GlobalTheory_ThK_ConeEuler_continuous_components
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_69.hex_8d.Thm_GlobalTheory_UnitaryAdelicTop_lcsc_UA
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_fd.hex_66.Thm_GlobalTheory_isHerm_plane_complement
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.IwasawaKAvgInt
noncomputable section
open GlobalTheory GlobalTheory.ArchLineModulus
open GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.ArchLineModulus
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s : ℕ),
    B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B X X₁ i₀ i₁ →
    ∀ μP : Measure (lineStab σ X H.x), μP.IsHaarMeasure → ∀ (p : lineStab σ X H.x) (t : (AE F E)ˣ),
      mat p.1.1 *ᵥ incV F H.x = t.1 • incV F H.x → μP.map (· * p) = (absE F E t ^ (n₁ + 1)) • μP := by
  intro F E _ _ _ _ _ σ B n₁ X X₁ H i₀ i₁ r s hB hX hH μP hμ p t ht
  have hX₁ := GlobalTheory.isHerm_plane_complement F E σ B hB _ _ X X₁ H i₀ i₁ r s hX hH
  obtain ⟨t1, t2, t3, t4⟩ := GlobalTheory.UnitaryAdelicTop.lcsc_UA F E σ _ X.J
  haveI : BorelSpace (UA σ X.J) := ⟨rfl⟩
  obtain ⟨m, hm⟩ := GlobalTheory.IwKInt.levi_section hB hX hX₁ hH
  obtain ⟨-, -, -, -, hQc, -, -, -⟩ :=
    GlobalTheory.LeviSec.leviSection_props F E σ B _ _ X X₁ r s _ _ i₀ i₁ H hB hX hX₁ hH m hm
  haveI : LocallyCompactSpace (GlobalTheory.IwLine.lineStab σ X.J H.x) := hQc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology (GlobalTheory.IwLine.lineStab σ X.J H.x) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : LocallyCompactSpace (UAtSub σ X (evI F)) :=
    (isClosed_UAtSub X (evI F)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology (UAtSub σ X (evI F)) := TopologicalSpace.Subtype.secondCountableTopology _
  have hPc : IsClosed ((lineStab σ X H.x : Subgroup _) : Set (UAtSub σ X (evI F))) :=
    hQc.preimage continuous_subtype_val
  haveI : LocallyCompactSpace (lineStab σ X H.x) := hPc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology (lineStab σ X H.x) := TopologicalSpace.Subtype.secondCountableTopology _
  let j : lineStab σ X H.x →* GlobalTheory.IwLine.lineStab σ X.J H.x :=
    { toFun := fun q => ⟨q.1.1, q.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ρ : GlobalTheory.IwLine.lineStab σ X.J H.x →* lineStab σ X H.x :=
    { toFun := fun q => ⟨⟨compArch σ X.J q.1, compArch_mem q.1⟩, ⟨_, compArch_line q.2.choose_spec⟩⟩
      map_one' := Subtype.ext (Subtype.ext (map_one (compArch σ X.J)))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul (compArch σ X.J) a.1 b.1)) }
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hρ : Continuous ρ :=
    (((continuous_components F E σ _ X.J).2.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hρj : ∀ a, ρ (j a) = a := fun a => Subtype.ext (Subtype.ext (compArch_of_mem a.1.2))
  have hc : ∀ a k, ρ k = 1 → Commute (j a) k := fun a k hk => by
    have hk' : compArch σ X.J k.1 = 1 := congrArg (fun z : lineStab σ X H.x => z.1.1) hk
    have h := commute_compArch k.1 a.1.1 hk'
    rw [compArch_of_mem a.1.2] at h
    exact Subtype.ext h.eq
  rw [map_mul_right_of_retract j ρ hj hρ hρj hc μP p, GlobalTheory.IwKInt.modular_lineStab hB hX hX₁ hH (j p) ht]
end GlobalTheory.ArchLineModulus
