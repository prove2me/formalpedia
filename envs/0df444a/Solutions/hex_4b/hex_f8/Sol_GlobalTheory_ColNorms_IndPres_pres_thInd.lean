-- Prove2me | solution 1 for GlobalTheory.ColNorms.IndPres.pres_thInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:50.22457+00:00
-- url     : https://prove2.me/submissions/776d6c8e-d436-41d6-9bb4-d2698ad6f1a0

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexOfLeNsmul
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPoints
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Theorems.hex_6e.hex_ae.Thm_GlobalTheory_ColNorms_IndPres_sm_zero
import Theorems.hex_b1.hex_a2.Thm_GlobalTheory_ColNorms_IndPres_sm_one
import Theorems.hex_a5.hex_d6.Thm_GlobalTheory_ColNorms_IndPres_Sm_mul
import Theorems.hex_1e.hex_68.Thm_GlobalTheory_ColNorms_IndPres_sm_avg
import Theorems.hex_6c.hex_54.Thm_GlobalTheory_ColNorms_IndPres_sm_exp
import Theorems.hex_f9.hex_92.Thm_GlobalTheory_ColNorms_IndPres_sm_vol
import Theorems.hex_0d.hex_fb.Thm_GlobalTheory_ColNorms_IndPres_sm_inv_mul
import Theorems.hex_fb.hex_6e.Thm_GlobalTheory_ColNorms_IndPres_xiInd_expand
import Theorems.hex_6f.hex_45.Thm_GlobalTheory_ColNorms_IndPres_pres_of_finset
import Theorems.hex_51.hex_c2.Thm_GlobalTheory_ColNorms_IndPres_HV_herm
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_ColNorms_IndPres_HV_eq
import Theorems.hex_68.hex_c1.Thm_GlobalTheory_ColNorms_IndPres_rel_host
import Theorems.hex_e6.hex_d8.Thm_GlobalTheory_ColNorms_IndPres_rel_embH
import Theorems.hex_85.hex_df.Thm_GlobalTheory_ColNorms_IndPres_AA_fg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_d5.hex_2f.Thm_GlobalTheory_ColNorms_HalfReps_half_reps
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_ef.hex_a4.Thm_GlobalTheory_RationalPoints_rational_points
import Theorems.hex_a5.hex_94.Thm_GlobalTheory_SeamSelfDual_seam_selfDual
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.IndPres
open Formalism.L2.Th1.H
namespace GlobalTheory.ColNorms.IndPres
theorem _root_.solution : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (dl : ℂ) (B : Base D cc dl) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ), X.Ok → s.Ok → StandardLatticesGL3.Crv D cc dl → ∀ (a b : ℕ) (S : Finset (HeightOneSpectrum (𝓞 X.E))) (L : Submodule (𝓞 X.E) (Sp X.E a)) (L' : Submodule (𝓞 X.E) (Sp X.E b)) (c : ℕ) (x : HomE X.E a b), IsSdLat L → IsSdLat L' → 0 < c → Pres D (TaylorLogMetric.tor0 D cc dl) (s.lat L) (s.lat L') (B.thMoved a b (s.lat L) (s.lat L')) (toHost s fun z => ((ambOf s B χ cD).chiF a b L L')⁻¹ * (ambOf s B χ cD).thInd S L L' c x z) ((c : ℝ) ^ (Module.finrank ℚ X.E * a * b)) := by
  intro D X s cc dl B χ cD hX hs hC a b S L L' c x hL hL' hc
  have hdl : dl ≠ 0 := (GlobalTheory.CurveLattice.lattice_of_curve D (GlobalTheory.InducedType.induced_type D).1 cc dl hC).2.1
  have : Nonempty X.Tau := Fintype.card_pos_iff.1 hX.f_pos
  obtain ⟨hA, hB, hcard⟩ := GlobalTheory.ColNorms.HalfReps.half_reps X.E X.Tau a b (X.embC s.σ₀) dl (ambOf s B χ cD).AA S L L' c hdl (AA_fg s cc dl B χ cD) hL.1 hL'.1 hc
  obtain ⟨hQ, hrat⟩ := GlobalTheory.RationalPoints.rational_points D cc dl hC a b _ _ ((GlobalTheory.SeamSelfDual.seam_selfDual D X s hs a).2 L hL) ((GlobalTheory.SeamSelfDual.seam_selfDual D X s hs b).2 L' hL')
  set Hh : Sesq (Formalism.L2.Ker.VV X.Tau a b) := Formalism.L2.Ker.HV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc dl))⁻¹ with hHh
  have hQ' : ∀ u : HomE X.E a b, StandardLatticesGL3.LaQ D (TaylorLogMetric.tor0 D cc dl) (s.lat L) (s.lat L') (rel s (embH (X.embC s.σ₀) dl u)) := fun u => by
    rw [rel_embH s hs cc]; exact hQ _
  have hE : ∀ u u' : HomE X.E a b, ∃ q : ℚ, altE Hh (embH (X.embC s.σ₀) dl u) (embH (X.embC s.σ₀) dl u') = q := fun u u' => by
    rw [altE, hHh, HV_eq s]
    exact (hrat _ _ (hQ' u) (hQ' u')).1
  have hα : ∀ u : HomE X.E a b, Sm (alV D.host.d (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc dl))⁻¹ (embH (X.embC s.σ₀) dl u)) := fun u => by
    obtain ⟨q, hq⟩ := (hrat _ _ (hQ' u) (hQ' u)).2
    have h1 := congrArg Complex.re hq
    rw [Complex.re_ofReal_mul, Complex.ofReal_re] at h1
    rw [alV, alphaQ, Formalism.L2.Th1.H.qOf, HV_eq s, h1]
    exact sm_exp q
  set SA := repsOf (BC (X.embC s.σ₀) dl (ambOf s B χ cD).AA S L L' c)
    (LamC (X.embC s.σ₀) dl (ambOf s B χ cD).AA L L' ⊓ AC (X.embC s.σ₀) dl (ambOf s B χ cD).AA S L L' c) with hSA
  set SB := repsOf (LamC (X.embC s.σ₀) dl (ambOf s B χ cD).AA L L') (BC (X.embC s.σ₀) dl (ambOf s B χ cD).AA S L L' c) with hSB
  set v := volC (ambOf s B χ cD).AA S L L' with hv
  set p := embH (X.embC s.σ₀) dl ((ambOf s B χ cD).liftW S L L' c x) with hp
  set k := (ambOf s B χ cD).chiF a b L L' with hk
  refine pres_of_finset D _ _ _ _ _ _ SB (fun y => (k⁻¹ * k) * ((((Real.sqrt v : ℝ) : ℂ)⁻¹ * ((Real.sqrt v : ℝ) : ℂ)⁻¹ * (v : ℂ)) *
        ((SA.card : ℂ)⁻¹ * ∑ t ∈ SA, indL (BC (X.embC s.σ₀) dl (ambOf s B χ cD).AA S L L' c) t * (brk Hh y t)⁻¹) *
        (alV D.host.d (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc dl))⁻¹ p * alV D.host.d (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc dl))⁻¹ y *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (altE Hh p y : ℂ))))) (fun y => rel s (y - p)) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨u, -, rfl⟩ := hB.1 y hy
    refine (sm_inv_mul k).mul (((sm_vol v).mul (sm_avg _ _ fun t ht => ?_)).mul (((hα _).mul (hα _)).mul ?_))
    · obtain ⟨⟨u', -, rfl⟩, -⟩ := hA.1 t ht
      refine Sm.mul ?_ ?_
      · unfold indL
        split_ifs
        exacts [sm_one, sm_zero]
      · obtain ⟨q, hq⟩ := hE u' u
        rw [brk, hq, ← Complex.exp_neg]
        convert sm_exp (2 * q) using 2
        push_cast; ring
    · obtain ⟨q, hq⟩ := hE ((ambOf s B χ cD).liftW S L L' c x) u
      rw [hq]
      exact sm_exp q
  · intro y hy
    obtain ⟨u, -, rfl⟩ := hB.1 y hy
    rw [hp, ← map_sub]
    exact hQ' _
  · exact_mod_cast hcard
  · intro w
    have h1 := xiInd_expand Hh (HV_herm _) (alV D.host.d (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc dl))⁻¹) v
      (BC (X.embC s.σ₀) dl (ambOf s B χ cD).AA S L L' c) SA SB ((ambOf s B χ cD).e a b L L') p (fun τ => w (s.iT τ))
    have h2 : toHost s (fun z => k⁻¹ * (ambOf s B χ cD).thInd S L L' c x z) w = k⁻¹ * (((Real.sqrt v : ℝ) : ℂ)⁻¹ *
      xiInd Hh (alV D.host.d (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc dl))⁻¹) v
      (BC (X.embC s.σ₀) dl (ambOf s B χ cD).AA S L L' c) SA SB ((ambOf s B χ cD).e a b L L') p (fun τ => w (s.iT τ))) := rfl
    rw [h2, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h3 : opU Hh (y - p) ((ambOf s B χ cD).e a b L L') (fun τ => w (s.iT τ)) =
        k * TaylorLogMetric.U D (TaylorLogMetric.tor0 D cc dl) (rel s (y - p)) (B.thMoved a b (s.lat L) (s.lat L')) w := by
      rw [opU, TaylorLogMetric.U, hHh, HV_eq s, HV_eq s, rel_host, ← mul_assoc]
      congr 1
      change k * B.thMoved a b (s.lat L) (s.lat L') (rel s ((fun τ => w (s.iT τ)) + (y - p))) = _
      congr 2
      rw [← rel_host s w]
      funext τ
      simp [rel]
    rw [h3]
    ring
end GlobalTheory.ColNorms.IndPres
