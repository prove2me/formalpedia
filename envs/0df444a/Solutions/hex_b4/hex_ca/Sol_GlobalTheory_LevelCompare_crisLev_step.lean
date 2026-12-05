-- Prove2me | solution 1 for GlobalTheory.LevelCompare.crisLev_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:52:36.750773+00:00
-- url     : https://prove2.me/submissions/b4798b72-9be7-4063-9f51-3022ebbe48d6

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_7b.hex_63.Thm_GlobalTheory_LevelCompare_serMul_mul
import Theorems.hex_55.hex_f9.Thm_GlobalTheory_LevelCompare_subset_serSpan
import Theorems.hex_59.hex_17.Thm_GlobalTheory_LevelCompare_serSpan_le
import Theorems.hex_d7.hex_25.Thm_GlobalTheory_LevelCompare_serSpan_closed
import Theorems.hex_49.hex_55.Thm_GlobalTheory_LevelCompare_isLaurent_twist
import Theorems.hex_d5.hex_32.Thm_GlobalTheory_LevelCompare_map_serSpan
import Theorems.hex_43.hex_d6.Thm_GlobalTheory_LevelCompare_levB_smul
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_06.hex_b9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GradedSeries_serMul_one
import Theorems.hex_1d.hex_31.Thm_GlobalTheory_WachTie_Laur_co_tw
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.WachTie.Laur.co_tw
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
variable {W} {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
    (tie : CmpTie W E ιdR p1 tS zS)
namespace GlobalTheory.LevelCompare
theorem _root_.solution [CharZero LL] (hT : IsCrys PD T.ρ) (hζ : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j))
    (hQ : IsUnit (W.lev i ζ W.Q)) :
    crisLev T i ζ tie =
      (crisLev T (i - 1) (ζ ^ PD.p) tie).map (twist (PD.p : LL) (φVB PD (LL := LL) (V := T.V))) := by
  obtain ⟨w, hw⟩ := hQ.exists_left_inv
  have hφ : ∀ (x : ↥(W.N T)) (m : ℕ) (hx : W.Q ^ m • W.φD T (x : W.DD T) ∈ W.N T),
      tie.levB T i ζ ⟨_, hx⟩ = serMul (W.lev i ζ (W.Q ^ m))
        (twist (PD.p : LL) (φVB PD (LL := LL) (V := T.V)) (tie.levB T (i - 1) (ζ ^ PD.p) x)) :=
    fun x m hx => funext (tie.levB_φ T hT i ζ hζ x m hx)
  have hinv : ∀ (m : ℕ) (u : ℤ → T.V ⊗[Qp] B), IsLaurent u →
      serMul (w ^ m) (serMul (W.lev i ζ (W.Q ^ m)) u) = u := fun m u hu => by
    rw [← serMul_mul _ _ hu, map_pow, ← mul_pow, hw, one_pow, serMul_one]
  rw [crisLev, crisLev, map_serSpan (Nat.cast_ne_zero.2 PD.hp.ne_zero) _ _
    (by rintro _ ⟨x, rfl⟩; exact tie.levB_supp T _ _ x)]
  set Λ := serSpan LL (twist (PD.p : LL) (φVB PD (LL := LL) (V := T.V)) ''
    Set.range (tie.levB T (i - 1) (ζ ^ PD.p))) with hΛ
  apply le_antisymm
  · have key : ∀ z ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))),
        ∃ (m : ℕ) (hz : W.Q ^ m • z ∈ W.N T), tie.levB T i ζ ⟨_, hz⟩ ∈ Λ := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨x, hx, rfl⟩ := hz
        obtain ⟨m, hm⟩ := W.N_φ T x hx
        refine ⟨m, hm, ?_⟩
        rw [hφ ⟨x, hx⟩ m hm]
        exact Submodule.subset_span ⟨_, _, ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩,
          isLaurent_twist _ _ (tie.levB_supp T _ _ _), rfl⟩
      | zero =>
        refine ⟨0, by simp, ?_⟩
        rw [show (⟨W.Q ^ 0 • (0 : W.DD T), _⟩ : ↥(W.N T)) = 0 from Subtype.ext (smul_zero _), map_zero]
        exact zero_mem _
      | add y z _ _ hy hz =>
        obtain ⟨m, hm, h⟩ := hy
        obtain ⟨m', hm', h'⟩ := hz
        have e : W.Q ^ (m + m') • (y + z) = ((W.Q ^ m' • (⟨_, hm⟩ : ↥(W.N T)) + W.Q ^ m • ⟨_, hm'⟩ : ↥(W.N T)) : W.DD T) := by
          simp only [Submodule.coe_add, Submodule.coe_smul, smul_smul, ← pow_add, smul_add, add_comm m' m]
        refine ⟨m + m', e ▸ Subtype.property _, ?_⟩
        rw [show (⟨W.Q ^ (m + m') • (y + z), _⟩ : ↥(W.N T)) = _ from Subtype.ext e, map_add, levB_smul, levB_smul]
        exact add_mem ((serSpan_closed h).2 _) ((serSpan_closed h').2 _)
      | smul a y _ hy =>
        obtain ⟨m, hm, h⟩ := hy
        have e : W.Q ^ m • (a • y) = ((a • (⟨_, hm⟩ : ↥(W.N T)) : ↥(W.N T)) : W.DD T) := smul_comm _ _ _
        refine ⟨m, e ▸ Subtype.property _, ?_⟩
        rw [show (⟨W.Q ^ m • (a • y), _⟩ : ↥(W.N T)) = _ from Subtype.ext e, levB_smul]
        exact (serSpan_closed h).2 _
    refine serSpan_le ?_
    rintro f _ ⟨y, rfl⟩ hl
    obtain ⟨k, hk⟩ := W.N_φinv T y y.2
    obtain ⟨m, hm, h⟩ := key _ hk
    rw [show (⟨W.Q ^ m • _, hm⟩ : ↥(W.N T)) = W.Q ^ (m + k) • y from Subtype.ext (by
      rw [Submodule.coe_smul, pow_add, mul_smul]; rfl), levB_smul] at h
    have h2 := (serSpan_closed h).2 (w ^ (m + k))
    rw [hinv _ _ hl] at h2
    exact (serSpan_closed h2).2 f
  · refine serSpan_le ?_
    rintro f _ ⟨_, ⟨x, rfl⟩, rfl⟩ hl
    obtain ⟨m, hm⟩ : ∃ m : ℕ, W.Q ^ m • W.φD T x ∈ W.N T := W.N_φ T x x.2
    have h := subset_serSpan (L := LL) (S := Set.range (tie.levB T i ζ)) ⟨⟨_, hm⟩, rfl⟩ (tie.levB_supp T _ _ _)
    rw [hφ x m hm] at h
    have h2 := (serSpan_closed h).2 (w ^ m)
    rw [hinv _ _ hl] at h2
    exact (serSpan_closed h2).2 f
end GlobalTheory.LevelCompare
