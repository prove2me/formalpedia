-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig.linEig_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:17:11.57447+00:00
-- url     : https://prove2.me/submissions/07dbd57c-f38e-49eb-972e-ae41a50afad0

import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_ef.hex_a3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DegreeOneStatement
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Theorems.hex_16.hex_be.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_Tv_zero
import Theorems.hex_13.hex_8d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_Tv_add
import Theorems.hex_c2.hex_89.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_localization_quotient_separated_dvd
import Theorems.hex_d7.hex_c5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_combT_add
import Theorems.hex_da.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_combT_sum
import Theorems.hex_67.hex_af.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_combT_Dt
import Theorems.hex_11.hex_a1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_Tv_act
import Theorems.hex_64.hex_14.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_embK_sep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_e3.hex_5c.Thm_Formalism_L2_Pj_smT_zero_jetTan
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (S : Type) [CommRing S] [Algebra c.F S]
    [Algebra ℚ S] (y : FrPt Xo c S) (C : ChartAt Xo c y) (a : 𝓞 E) (ℓ : Lt1 Dw) (i : Fin C.d),
    ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j = algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i := by
  intro E _ _ _ H Dw l Xo c _ S _ _ _ y C a ℓ i
  classical
  have h0T : Tv y C.x 0 = 1 := Tv_zero (C.chart.zero 1)
  have haddT : ∀ v w, Tv y C.x (v + w) = Tv y C.x v * Tv y C.x w := Tv_add C.B.G (C.chart.law 1)
  have hD : ∀ j, smT y.x 0 (Dt y C.x j) = 1 := fun j =>
    smT_zero_jetTan y.x ((0 : Fin 1), j) 0 (C.x 1) (C.chart.zero 1)
  let Y : Lt1 Dw → (overAt y.x (DualNumber S) ⟶ Xo.univ.t.G) := fun ℓ => combT y.x (Dt y C.x) (C.uvec ℓ)
  have hYl : ∀ ℓ, (Y ℓ).left = y.u ℓ.1 ℓ.2 := fun ℓ =>
    (isCombAtG_iff Xo.univ.t y.x (Dt y C.x) _ _).1 (C.chart.tan ℓ)
  have hYt : ∀ ℓ, smT y.x 0 (Y ℓ) = 1 := fun ℓ => combT_tan y.x _ hD _
  have hYe : ∀ ℓ (b : 𝓞 E), Y ℓ ≫ Xo.univ.t.act.act b = smT y.x (algebraMap c.F S (embK c ℓ.1 b)) (Y ℓ) := by
    intro ℓ b
    apply Over.OverMorphism.ext
    rw [Over.comp_left, smT_left, hYl]
    exact y.eig ℓ.1 ℓ.2 b
  let χ : (E →+* ℂ) → 𝓞 E → S := fun τ b => algebraMap c.F S (embK c τ b)
  have hsep : ∀ τ τ', τ ≠ τ' → ∃ b, IsUnit (χ τ b - χ τ' b) := by
    intro τ τ' hne
    obtain ⟨b, hb⟩ := embK_sep c τ τ' hne
    refine ⟨b, ?_⟩
    show IsUnit (algebraMap c.F S (embK c τ b) - algebraMap c.F S (embK c τ' b))
    rw [← map_sub]
    exact (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hb)).map _

  have inj : ∀ p : Fin C.d → S, combT y.x (Dt y C.x) p = 1 → p = 0 := by
    intro p hp
    obtain ⟨b, hb, -⟩ := C.chart.basis p
    have hpb : p = ∑ ℓ, b ℓ • C.uvec ℓ := by
      funext j
      rw [← hb j, Finset.sum_apply]
      simp [smul_eq_mul]
    let W : (E →+* ℂ) → (overAt y.x (DualNumber S) ⟶ Xo.univ.t.G) := fun τ =>
      combT y.x (fun k : Fin (Dw.mult τ) => Y ⟨τ, k⟩) (fun k => b ⟨τ, k⟩)
    have hprod : ∏ τ ∈ Finset.univ, W τ = 1 := by
      rw [← hp, hpb, combT_sum y.x _ hD, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun τ _ => ?_
      show ∏ k, smT y.x (b ⟨τ, k⟩) (Y ⟨τ, k⟩) = _
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [smT_combT]
      rfl
    have hWe : ∀ τ (b' : 𝓞 E), W τ ≫ Xo.univ.t.act.act b' = smT y.x (χ τ b') (W τ) := by
      intro τ b'
      have := Xo.univ.t.act.hom b'
      exact combT_eig y.x (fun k => Y ⟨τ, k⟩) (Xo.univ.t.act.act b') (χ τ b') (fun k => hYe ⟨τ, k⟩ b')
        (fun k => b ⟨τ, k⟩)
    have hWt : ∀ τ, smT y.x 0 (W τ) = 1 := fun τ => combT_tan y.x _ (fun k => hYt _) _
    have hW1 : ∀ τ, W τ = 1 := fun τ =>
      localization_quotient_separated_dvd y.x (fun b' => Xo.univ.t.act.act b') (fun b' => Xo.univ.t.act.hom b') χ hsep _ Finset.univ W rfl
        hWe hWt hprod τ (Finset.mem_univ τ)
    have hb0 : ∀ τ (k : Fin (Dw.mult τ)), b ⟨τ, k⟩ = 0 := by
      intro τ k
      have e : (fun k : Fin (Dw.mult τ) => (Y ⟨τ, k⟩).left) = y.u τ := funext fun k => hYl ⟨τ, k⟩
      have h1 : IsCombAt y.x (y.u τ) (fun k => b ⟨τ, k⟩) (W τ).left := by
        have := (isCombAtG_iff Xo.univ.t y.x (fun k : Fin (Dw.mult τ) => Y ⟨τ, k⟩) (fun k => b ⟨τ, k⟩)
          (W τ).left).2 rfl
        rw [e] at this
        exact this
      have h2 : IsCombAt y.x (y.u τ) 0 (W τ).left := by
        have := (isCombAtG_iff Xo.univ.t y.x (fun k : Fin (Dw.mult τ) => Y ⟨τ, k⟩) 0 (W τ).left).2
          (by rw [combT_zero y.x _ (fun k => hYt _), hW1 τ])
        rw [e] at this
        exact this
      have htan : IsTanAt y.x (W τ).left := isTanAtG_of (t := Xo.univ.t) (W τ) (hWt τ)
      have heig : IsEigAt c τ (W τ).left := by
        intro b'
        have := congrArg (fun f => f.left) (hWe τ b')
        simpa only [Over.comp_left, smT_left] using this
      have hu := (y.basis τ _ htan heig).unique h1 h2
      simpa using congrFun hu k
    rw [hpb]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    obtain ⟨τ, k⟩ := ℓ
    rw [hb0 τ k, zero_smul]

  have e1 : Y ℓ ≫ Xo.univ.t.act.act a =
      combT y.x (Dt y C.x) (fun i => ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j) := by
    show combT y.x (Dt y C.x) (C.uvec ℓ) ≫ _ = _
    rw [combT_Dt h0T haddT, Tv_act a (C.B.A.act a) (C.chart.act 1 a), combT_Dt h0T haddT]
  have e2 : Y ℓ ≫ Xo.univ.t.act.act a =
      combT y.x (Dt y C.x) (fun i => algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i) := by
    rw [hYe, smT_combT]
  have hz := combT_add y.x (Dt y C.x) hD
    (fun i => ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j -
      algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i)
    (fun i => algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i)
  have hs : ((fun i => ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j -
      algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i) +
      fun i => algebraMap c.F S (embK c ℓ.1 a) * C.uvec ℓ i) =
      fun i => ∑ j, ReciprocityTheory.ChartRestriction.G.TB.dLin (C.B.A.act a) i j * C.uvec ℓ j := by
    funext i
    simp
  rw [hs, ← e1, e2] at hz
  have hd := inj _ (mul_eq_right.1 hz.symm)
  have := congrFun hd i
  simpa [sub_eq_zero] using this
end Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
