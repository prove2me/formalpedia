-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.rd_intK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:59.680551+00:00
-- url     : https://prove2.me/submissions/49aae409-ea60-4947-bc82-5c32710e74dd

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_50.hex_6b.Thm_GlobalTheory_Dec_PsiEig_hasDerivAt_curveR
import Theorems.hex_2e.hex_27.Thm_GlobalTheory_Dec_PsiEig_hasDerivAt_integral_compact
import Theorems.hex_11.hex_55.Thm_GlobalTheory_Dec_PsiEig_analytic_Dz
import Theorems.hex_0a.hex_5f.Thm_GlobalTheory_Dec_PsiEig_hasDerivAt_slice
import Theorems.hex_ac.hex_d3.Thm_GlobalTheory_Dec_PsiEig_continuous_toMK
import Theorems.hex_1d.hex_c0.Thm_GlobalTheory_Dec_PsiEig_continuous_pk
import Theorems.hex_f7.hex_ae.Thm_GlobalTheory_Dec_PsiEig_pk_mem
import Theorems.hex_37.hex_29.Thm_GlobalTheory_Dec_PsiEig_continuous_slice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds
import Theorems.hex_12.hex_b8.Thm_Formalism_REAL_kHaar
import Theorems.hex_dc.hex_2b.Thm_Formalism_REAL_maximal_compact_facts
import Theorems.hex_33.hex_fa.Thm_Formalism_REAL_mem_KG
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


section
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
section Linfty
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace
end Linfty
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
private theorem compactSpace_KG'' (ε : Fin n → Bool) : CompactSpace (KG ε) := by
  have hKc : IsCompact (Kset ε) := (Formalism.REAL.maximal_compact_facts n ε).2.1
  have hrange : Set.range (fun k : KG ε => toMK k) = Kset ε := by
    ext M
    constructor
    · rintro ⟨k, rfl⟩
      exact (Formalism.REAL.mem_KG ε _).1 k.2
    · intro hM
      exact ⟨⟨⟨⟨M, star M, Matrix.mem_unitaryGroup_iff.1 hM.1, Matrix.mem_unitaryGroup_iff'.1 hM.1⟩,
        (Formalism.REAL.maximal_compact_facts n ε).1 M hM⟩, (Formalism.REAL.mem_KG ε _).2 hM⟩, rfl⟩
  have h1 : Topology.IsInducing (fun k : KG ε => Units.embedProduct Mt ((k : UJ ε) : Mtˣ)) :=
    Units.isEmbedding_embedProduct.isInducing.comp
      (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
  have hg : Continuous (fun M : Mt => (M, MulOpposite.op Mᴴ)) :=
    continuous_id.prodMk (MulOpposite.continuous_op.comp continuous_id.matrix_conjTranspose)
  have hind : Topology.IsInducing (fun k : KG ε => toMK k) := by
    refine Topology.IsInducing.of_comp (continuous_toMK ε) hg ?_
    convert h1 using 1
    funext k
    have hu : toMK k ∈ Matrix.unitaryGroup (Fin n) ℂ := ((Formalism.REAL.mem_KG ε _).1 k.2).1
    have hs : toMK k * (toMK k)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 hu
    simp only [Function.comp_apply, Units.embedProduct_apply]
    exact Prod.ext rfl (congrArg MulOpposite.op (Units.eq_inv_of_mul_eq_one_left hs))
  have hc : IsCompact (Set.univ : Set (KG ε)) := by
    rw [hind.isCompact_iff, Set.image_univ, hrange]; exact hKc
  exact isCompact_univ_iff.1 hc
private theorem inUJ_mul_flag_measures {ε : Fin n → Bool} {a b : Mt} (ha : inUJ ε a) (hb : inUJ ε b) :
    inUJ ε (a * b) := by
  have ha' : aᴴ * Formalism.REAL.Jm ε * a = Formalism.REAL.Jm ε := ha
  have hb' : bᴴ * Formalism.REAL.Jm ε * b = Formalism.REAL.Jm ε := hb
  show (a * b)ᴴ * Formalism.REAL.Jm ε * (a * b) = Formalism.REAL.Jm ε
  rw [Matrix.conjTranspose_mul]
  calc bᴴ * aᴴ * Formalism.REAL.Jm ε * (a * b) = bᴴ * (aᴴ * Formalism.REAL.Jm ε * a) * b := by
        simp only [Matrix.mul_assoc]
    _ = Formalism.REAL.Jm ε := by rw [ha', hb']
end GlobalTheory.Dec.PsiEig
end
end

set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Dec.PsiEig
theorem _root_.solution {ε : Fin n → Bool} {c : KG ε → ℂ} (hc : Continuous c)
    {G : (Mt × Mt) × Mt → ℂ} (hG : AnalyticOnNhd ℂ G (Om3 n)) {f : Mt → ℂ} {z X : Mt} (hz : inUJ ε z)
    (hX : inG ε X) (h : ∀ᶠ y in 𝓝 z, inUJ ε y → y ∈ U1 ε ∧ f y = intK c G y) :
    Rd X f z = intK c (Dz X G) z := by
  have hcK := compactSpace_KG'' ε
  have hP : IsProbabilityMeasure (muK ε) := (Formalism.REAL.kHaar n ε).1
  have hexp : ∀ t : ℝ, inUJ ε (NormedSpace.exp ((t : ℂ) • X)) := Formalism.REAL.exp_indefinite_unitary_holds n ε X hX
  have hpJ : ∀ t : ℝ, inUJ ε (z * NormedSpace.exp ((t : ℂ) • X)) := fun t => inUJ_mul_flag_measures hz (hexp t)
  have hcurve : Continuous (fun t : ℝ => z * NormedSpace.exp ((t : ℂ) • X)) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_curveR z X t).continuousAt
  set S := (fun t : ℝ => z * NormedSpace.exp ((t : ℂ) • X)) ⁻¹'
    {y | inUJ ε y → y ∈ U1 ε ∧ f y = intK c G y} with hS_def
  have hn : {y | inUJ ε y → y ∈ U1 ε ∧ f y = intK c G y} ∈
      𝓝 ((fun t : ℝ => z * NormedSpace.exp ((t : ℂ) • X)) 0) := by
    have e : (fun t : ℝ => z * NormedSpace.exp ((t : ℂ) • X)) 0 = z := by simp
    rw [e]; exact h
  have hs : S ∈ 𝓝 (0 : ℝ) := hcurve.continuousAt.preimage_mem_nhds hn
  have hU1 : ∀ t ∈ S, z * NormedSpace.exp ((t : ℂ) • X) ∈ U1 ε := fun t ht => (ht (hpJ t)).1
  have hF : ∀ t ∈ S, Continuous (fun k : KG ε => G (pk k, z * NormedSpace.exp ((t : ℂ) • X)) * c k) :=
    fun t ht => continuous_slice hc hG (hU1 t ht)
  have hDz := analytic_Dz hG X
  have hq : Continuous (fun x : ℝ × KG ε => (pk x.2, z * NormedSpace.exp ((x.1 : ℂ) • X))) :=
    ((continuous_pk ε).comp continuous_snd).prodMk (hcurve.comp continuous_fst)
  have hF' : ContinuousOn (fun x : ℝ × KG ε => Dz X G (pk x.2, z * NormedSpace.exp ((x.1 : ℂ) • X)) * c x.2)
      (S ×ˢ Set.univ) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hm : (pk x.2, z * NormedSpace.exp ((x.1 : ℂ) • X)) ∈ Om3 n := pk_mem (hU1 x.1 hx.1) x.2
    exact (ContinuousAt.comp (f := fun x : ℝ × KG ε => (pk x.2, z * NormedSpace.exp ((x.1 : ℂ) • X)))
      (hDz _ hm).continuousAt hq.continuousAt).mul (hc.comp continuous_snd).continuousAt
  have hd : ∀ k, ∀ t ∈ S, HasDerivAt (fun t : ℝ => G (pk k, z * NormedSpace.exp ((t : ℂ) • X)) * c k)
      (Dz X G (pk k, z * NormedSpace.exp ((t : ℂ) • X)) * c k) t := by
    intro k t ht
    have h1 := hasDerivAt_slice hG (pk k) z X (t : ℂ) (pk_mem (hU1 t ht) k)
    exact h1.comp_ofReal.mul_const (c k)
  have key := hasDerivAt_integral_compact (muK ε)
    (F := fun t k => G (pk k, z * NormedSpace.exp ((t : ℂ) • X)) * c k)
    (F' := fun t k => Dz X G (pk k, z * NormedSpace.exp ((t : ℂ) • X)) * c k) hs hF hF' hd
  show deriv (fun t : ℝ => f (z * NormedSpace.exp ((t : ℂ) • X))) 0 = intK c (Dz X G) z
  have heq : (fun t : ℝ => f (z * NormedSpace.exp ((t : ℂ) • X))) =ᶠ[𝓝 0]
      fun t => ∫ k, G (pk k, z * NormedSpace.exp ((t : ℂ) • X)) * c k ∂(muK ε) := by
    filter_upwards [hs] with t ht
    exact (ht (hpJ t)).2
  rw [heq.deriv_eq, key.deriv]
  simp [intK]
end GlobalTheory.Dec.PsiEig
