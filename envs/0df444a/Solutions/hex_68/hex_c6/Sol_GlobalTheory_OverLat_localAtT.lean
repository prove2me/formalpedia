-- Prove2me | solution 1 for GlobalTheory.OverLat.localAtT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:47:15.353733+00:00
-- url     : https://prove2.me/submissions/489955a1-bb5d-47f3-8ec3-87e12a3ce62f

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
import Definitions.hex_97.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLatticeVectorApproxAllFinitePlacesStatement
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsExtra
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSplittingOfCharacter
import Definitions.hex_8b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAddEquivField
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSecondFunctional
import Definitions.hex_ae.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemIff
import Definitions.hex_71.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemRangeBcOfTransposeMulEqOne
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
import Theorems.hex_78.hex_66.Thm_P2M_GlobalTheory_OverLat_prP_e__0356cc09f39e
import Theorems.hex_e0.hex_e6.Thm_P2M_GlobalTheory_OverLat_prPbar_e__81e2a32f7de2
import Theorems.hex_09.hex_3f.Thm_GlobalTheory_OverLat_map_smul_vec
import Theorems.hex_57.hex_a3.Thm_P2M_GlobalTheory_OverLat_e__e__feabd92c8661
import Theorems.hex_70.hex_ff.Thm_GlobalTheory_OverLat_prP_sig
import Theorems.hex_38.hex_6c.Thm_GlobalTheory_OverLat_prPbar_sig
import Theorems.hex_04.hex_20.Thm_GlobalTheory_OverLat_map_gram
import Theorems.hex_a9.hex_4d.Thm_Formalism_BasicNotions_Spaces_baseGram_isHermitian
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_7f.Thm_GlobalTheory_DualFrame_exists_dual_frames
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_bb.hex_ea.Thm_GlobalTheory_OverCompare_IsFrame_mem_stabGL_iff
import Theorems.hex_59.hex_e9.Thm_GlobalTheory_OverCompare_StabPart_stabPart
import Theorems.hex_ae.hex_0e.Thm_GlobalTheory_OverCompare_existsUnique_upts
import Theorems.hex_a0.hex_fd.Thm_GlobalTheory_OverCompare_gram_matrix_det_unit
import Theorems.hex_de.hex_ee.Thm_GlobalTheory_OverCompare_mem_partOf
import Theorems.hex_70.hex_6e.Thm_GlobalTheory_OverCompare_mem_stabFun_iff_part
import Theorems.hex_ec.hex_eb.Thm_GlobalTheory_OverCompare_mem_stabGL_iff_of_dual_frames
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_OverCompare_sur_prP
import Theorems.hex_4c.hex_51.Thm_GlobalTheory_OverCompare_sur_prPbar
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open GlobalTheory GlobalTheory.OverLat
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection GlobalTheory.OverCompare
open scoped TensorProduct
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace GlobalTheory.OverLat
theorem _root_.solution (L : ColLevel R F E sp gp C A clsLat) (N : Submodule (𝓞 E) (Fin R.k → E))
    (v : HeightOneSpectrum (𝓞 F)) (hv : (A.T : 𝓞 F) ∈ v.asIdeal)
    {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}
    (hs : IsSplitting sp.cm.sig v s)
    (hfac : ∀ x : locLat v (dualLb L), (∀ i, prP s (x.1 i) = 0) → L.fT v hv x = 0)
    (ε : L.fM v hv ≃+ IsLocalRing.ResidueField (v.adicCompletionIntegers F))
    (hε : ∀ (a : intV E v) (a' : v.adicCompletionIntegers F), (a' : v.adicCompletion F) = prP s a →
      ∀ m, ε (a • m) = a' • ε m)
    (iso : Nonempty ((locLat v (dualLb L) ⧸ (locLat v L.Lb).submoduleOf (locLat v (dualLb L))) ≃ₗ[intV E v]
      (intV E v ⧸ primeOf (prP s)) × (intV E v ⧸ primeOf (prPbar s))))
    (hle : locLat v L.Lb ≤ locLat v (dualLb L))
    (hker : ∀ x : locLat v (dualLb L), L.fT v hv x = 0 → e₁ hs • x.1 ∈ locLat v L.Lb)
    (hN : ∀ y, y ∈ locLat v N ↔ y ∈ locLat v (dualLb L) ∧ e₂ hs • y ∈ locLat v L.Lb) :
    LocalAtT L N v hv s := by
  obtain ⟨B, C', hBC, hB, hC⟩ := GlobalTheory.DualFrame.exists_dual_frames F E sp.cm.sig R.k sp.gram0 (gram_matrix_det_unit sp) L.Lb
    L.Lb_fin L.Lb_span v
  obtain ⟨m₁, st₁, fr₁⟩ := GlobalTheory.OverCompare.StabPart.stabPart F E sp.cm.sig v s hs R.k (locLat v L.Lb)
  obtain ⟨m₂, st₂, fr₂⟩ := GlobalTheory.OverCompare.StabPart.stabPart F E sp.cm.sig v s hs R.k (locLat v (dualLb L))
  obtain ⟨-, stN, -⟩ := GlobalTheory.OverCompare.StabPart.stabPart F E sp.cm.sig v s hs R.k (locLat v N)
  obtain ⟨fB1, fB2⟩ := fr₁ B hB
  obtain ⟨firstChern_family, fC2⟩ := fr₂ C' hC
  have hpart1 : partOf (prP s) (locLat v N) = partOf (prP s) (locLat v (dualLb L)) := by
    ext y
    rw [mem_partOf _ (sur_prP hs), mem_partOf _ (sur_prP hs)]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ((hN x).1 hx).1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e₁ hs • x, (hN _).2 ⟨Submodule.smul_mem _ _ hx, ?_⟩, funext fun i => ?_⟩
      · rw [e₂_e₁]; exact zero_mem _
      · rw [map_smul_vec, prP_e₁, one_mul]
  have hpart2 : partOf (prPbar s) (locLat v N) = partOf (prPbar s) (locLat v L.Lb) := by
    ext y
    rw [mem_partOf _ (sur_prPbar hs), mem_partOf _ (sur_prPbar hs)]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e₂ hs • x, ((hN x).1 hx).2, funext fun i => ?_⟩
      rw [map_smul_vec, prPbar_e₂, one_mul]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (hN x).2 ⟨hle hx, Submodule.smul_mem _ _ hx⟩, rfl⟩
  have d1 : ∀ g ∈ UPts sp.cm.sig sp.gram0 (v.adicCompletion F),
      bc (prPbar s) g ∈ stabGL (partOf (prPbar s) (locLat v L.Lb)) ↔
        bc (prP s) g ∈ stabGL (partOf (prP s) (locLat v (dualLb L))) := fun g hg =>
    GlobalTheory.OverCompare.mem_stabGL_iff_of_dual_frames _ _ R.k _ _ _ _ _ _ _ fB2 firstChern_family
      ((map_gram _ (prP s) (prPbar s) (prP_sig hs) _ _ _ _ hBC).trans
        (Matrix.map_one _ (map_zero _) (map_one _)))
      (map_gram _ (prP s) (prPbar s) (prP_sig hs) _ _ _ _ hg)
  have d2 : ∀ g ∈ UPts sp.cm.sig sp.gram0 (v.adicCompletion F),
      bc (prP s) g ∈ stabGL (partOf (prP s) (locLat v L.Lb)) ↔
        bc (prPbar s) g ∈ stabGL (partOf (prPbar s) (locLat v (dualLb L))) := fun g hg =>
    GlobalTheory.OverCompare.mem_stabGL_iff_of_dual_frames _ _ R.k _ _ _ _ _ _ _ fB1 fC2
      ((map_gram _ (prPbar s) (prP s) (prPbar_sig hs) _ _ _ _ hBC).trans
        (Matrix.map_one _ (map_zero _) (map_one _)))
      (map_gram _ (prPbar s) (prP s) (prPbar_sig hs) _ _ _ _ hg)
  have hstab : ∀ g ∈ UPts sp.cm.sig sp.gram0 (v.adicCompletion F),
      g ∈ levelVL sp.cm.sig sp.gram0 v N ↔ bc (prP s) g ∈ stabGL (partOf (prP s) (locLat v N)) := by
    intro g hg
    refine ⟨fun h => ((stN g).1 h.2).1, fun h => ⟨hg, (stN g).2 ⟨h, ?_⟩⟩⟩
    rw [hpart2, d1 g hg, ← hpart1]; exact h
  have hb : IsFrame (partOf (prP s) (locLat v N)) (bc (prP s) C') := hpart1 ▸ firstChern_family
  have hΛ : ∀ y, y ∈ partOf (prP s) (locLat v N) ↔
      ∃ x ∈ locLat v (dualLb L), (fun i => prP s (x i)) = y := fun y => by
    rw [hpart1, mem_partOf _ (sur_prP hs)]
  have hcong : ∀ x x' : locLat v (dualLb L), (∀ i, prP s (x.1 i) = prP s (x'.1 i)) →
      L.fT v hv x = L.fT v hv x' := by
    intro x x' h
    have := hfac (x - x') (fun i => by
      show prP s (x.1 i - x'.1 i) = 0
      rw [map_sub, h, sub_self])
    exact sub_eq_zero.1 (((L.fT v hv).map_sub _ _).symm.trans this)
  choose lift hlift hlift' using fun y : partOf (prP s) (locLat v N) => (hΛ y.1).1 y.2
  let f : partOf (prP s) (locLat v N) →ₗ[v.adicCompletionIntegers F]
      IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
    { toFun := fun y => ε (L.fT v hv ⟨lift y, hlift y⟩)
      map_add' := fun y z => by
        refine Eq.trans (congrArg ε ?_) (ε.map_add _ _)
        refine (hcong _ (⟨lift y, hlift y⟩ + ⟨lift z, hlift z⟩) fun i => ?_).trans ((L.fT v hv).map_add _ _)
        show prP s (lift (y + z) i) = prP s (lift y i + lift z i)
        rw [map_add, congrFun (hlift' (y + z)) i, congrFun (hlift' y) i, congrFun (hlift' z) i]
        rfl
      map_smul' := fun a y => by
        obtain ⟨d, hd, hda⟩ := sur_prP hs a a.2
        refine Eq.trans (congrArg ε ?_) (hε ⟨d, hd⟩ a hda.symm _)
        refine (hcong _ ((⟨d, hd⟩ : intV E v) • ⟨lift y, hlift y⟩) fun i => ?_).trans
          ((L.fT v hv).map_smul _ _)
        show prP s (lift (a • y) i) = prP s (d * lift y i)
        rw [map_mul, congrFun (hlift' (a • y)) i, congrFun (hlift' y) i, hda]
        rfl }
  have hfe : ∀ (x : locLat v (dualLb L)) (y : partOf (prP s) (locLat v N)),
      (∀ i, y.1 i = prP s (x.1 i)) → f y = ε (L.fT v hv x) := fun x y h =>
    congrArg ε (hcong _ _ fun i => (congrFun (hlift' y) i).trans (h i))
  have hk : ∀ y, f y = 0 ↔ y.1 ∈ partOf (prP s) (locLat v L.Lb) := by
    intro y
    rw [mem_partOf _ (sur_prP hs)]
    constructor
    · intro h
      have h0 : L.fT v hv ⟨lift y, hlift y⟩ = 0 := (map_eq_zero_iff _ ε.injective).1 h
      refine ⟨_, hker _ h0, funext fun i => ?_⟩
      rw [map_smul_vec, prP_e₁, one_mul]
      exact congrFun (hlift' y) i
    · rintro ⟨x, hx, hxy⟩
      exact (hfe ⟨x, hle hx⟩ y fun i => (congrFun hxy i).symm).trans
        ((congrArg ε (L.fT_L v hv ⟨x, hle hx⟩ hx)).trans ε.map_zero)
  refine ⟨hs, hfac, iso, hpart1, hpart2,
    existsUnique_upts sp.cm.sig sp.gram0 sp.baseGram_isHermitian (gram_matrix_det_unit sp) _ s hs.2.1, hstab,
    ⟨bc (prP s) C', hb, fun g hg => (hstab g hg).trans (hb.mem_stabGL_iff _)⟩, f, ε, hε, hfe, ?_, ?_, hk, ?_⟩
  · intro h0
    apply L.fT_ne v hv
    ext x
    have := hfe x ⟨_, (hΛ _).2 ⟨x.1, x.2, rfl⟩⟩ (fun _ => rfl)
    rw [h0, LinearMap.zero_apply] at this
    exact (map_eq_zero_iff _ ε.injective).1 this.symm
  · intro y
    refine (hfe ((A.T : intV E v) • ⟨lift y, hlift y⟩) _ fun i => ?_).trans
      ((congrArg ε (L.fT_T v hv _)).trans ε.map_zero)
    show ((A.T : v.adicCompletionIntegers F) : v.adicCompletion F) * y.1 i =
      prP s (((A.T : intV E v) : E ⊗[F] v.adicCompletion F) * lift y i)
    rw [map_mul, congrFun (hlift' y) i]
    simp
  · intro g
    rw [L.UlocAlt v hv, Subgroup.mem_inf]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : bc (prP s) g ∈ stabGL (partOf (prP s) (locLat v N)) := hpart1 ▸ ((st₂ g).1 h2.1).1
      exact ⟨(hstab g h1.1).2 h3, (mem_stabFun_iff_part (prP s) _ _ hΛ _ f ε hfe g h2.1 h3).1 h2⟩
    · rintro ⟨h1, h3, h4⟩
      have hsub : ∀ y ∈ partOf (prP s) (locLat v L.Lb), y ∈ partOf (prP s) (locLat v N) := fun y hy => by
        obtain ⟨x, hx, hxy⟩ := (mem_partOf _ (sur_prP hs) _ _).1 hy
        exact (hΛ y).2 ⟨x, hle hx, hxy⟩
      have h5 : bc (prP s) g ∈ stabGL (partOf (prP s) (locLat v L.Lb)) := by
        intro y
        constructor
        · intro hy
          exact (hk ⟨_, (h3 y).1 (hsub y hy)⟩).1 ((h4 ⟨y, hsub y hy⟩).trans ((hk ⟨y, hsub y hy⟩).2 hy))
        · intro hy
          have hy' := (h3 y).2 (hsub _ hy)
          exact (hk ⟨y, hy'⟩).1 ((h4 ⟨y, hy'⟩).symm.trans ((hk ⟨_, hsub _ hy⟩).2 hy))
      have h6 : bc (prP s) g ∈ stabGL (partOf (prP s) (locLat v (dualLb L))) := hpart1 ▸ h3
      have h7 : g ∈ stabGL (locLat v (dualLb L)) := (st₂ g).2 ⟨h6, (d2 g h1.1).1 h5⟩
      exact ⟨⟨h1.1, (st₁ g).2 ⟨h5, (d1 g h1.1).2 h6⟩⟩,
        (mem_stabFun_iff_part (prP s) _ _ hΛ _ f ε hfe g h7 h3).2 ⟨h3, h4⟩⟩
end GlobalTheory.OverLat
