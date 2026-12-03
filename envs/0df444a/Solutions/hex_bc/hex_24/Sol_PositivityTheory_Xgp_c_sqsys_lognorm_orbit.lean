-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.lognorm_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T04:02:46.921133+00:00
-- url     : https://prove2.me/submissions/0b5fcfa1-c85c-4302-831e-0d759e8bd942

import Mathlib
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
import Theorems.hex_7a.hex_68.Thm_PositivityTheory_Xgp_c_sqsys_log_eval_smul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_a9.hex_22.Thm_P2M_PositivityTheory_Xgp_c_algsq____ne_4cec04fb34e0
import Theorems.hex_93.hex_20.Thm_P2M_PositivityTheory_Xgp_c_algsq____self_40180beea9b9
import Theorems.hex_96.hex_ee.Thm_P2M_PositivityTheory_Xgp_c_algsq_isBlockMap_v__997b00cbfa29
import Theorems.hex_63.hex_4f.Thm_PositivityTheory_Xgp_c_sqsys_log_smul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution {τ : Ψ} {a : Fin N} {k₀ : K} {g h : MRing fun o : Option K => ι (o.getD k₀)}
    {dg dh : Option K → ℕ} (hg : IsMultiHomog g dg) (hh : IsMultiHomog h dh) {A : Ψ × Fin N → HermLine ι}
    (hxi : ∑ p, xiCoef τ a p * (A p).a k₀ = -2)
    (hdeg : ∀ o : Option K, (dg o : ℤ) - dh o =
      o.elim 1 fun k => -(∑ p, xiCoef τ a p * (A p).a k) - if k₀ = k then 1 else 0)
    {z z' : (Σ o : Option K, ι (o.getD k₀)) → ℂ} (ho : SameOrbit z' z)
    (h₀ : ∀ k, ∃ i, fstPt k₀ z ⟨k, i⟩ ≠ 0) (h₁ : ∀ k, ∃ i, sndPt k₀ z ⟨k, i⟩ ≠ 0)
    (g0 : eval z (map (Int.castRingHom ℂ) g) ≠ 0) (h0 : eval z (map (Int.castRingHom ℂ) h) ≠ 0) :
    eval z' (map (Int.castRingHom ℂ) g) ≠ 0 ∧ eval z' (map (Int.castRingHom ℂ) h) ≠ 0 ∧
      lognorm τ a k₀ g h A z' = lognorm τ a k₀ g h A z := by
  obtain ⟨c, hc, rfl⟩ := ho
  obtain ⟨g1, g2⟩ := log_eval_smul hg c hc g0
  obtain ⟨h1, h2⟩ := log_eval_smul hh c hc h0
  refine ⟨g1, h1, ?_⟩
  have e₀ : fstPt k₀ (fun q => c q.1 * z q) = fun q => (fun k => c (some k)) q.1 * fstPt k₀ z q := rfl
  have e₁ : sndPt k₀ (fun q => c q.1 * z q) = fun q => (fun k => c (κ₁ k₀ k)) q.1 * sndPt k₀ z q := by
    funext q
    show c (v₁ k₀ q).1 * _ = _
    rw [(isBlockMap_v₁ k₀).2.2.1]
    rfl
  unfold lognorm
  rw [g2, h2, e₀, e₁]
  simp only [fun p => log_smul (A p) (fun k => c (some k)) (fun k => hc _) h₀,
    fun p => log_smul (A p) (fun k => c (κ₁ k₀ k)) (fun k => hc _) h₁]
  have hd : ∀ o, (dg o : ℝ) - dh o = (((o.elim 1 fun k => -(∑ p, xiCoef τ a p * (A p).a k) -
      if k₀ = k then 1 else 0 : ℤ)) : ℝ) := fun o => by rw [← hdeg]; push_cast; rfl
  have key : ∑ o, (dg o : ℝ) * Real.log ‖c o‖ - ∑ o, (dh o : ℝ) * Real.log ‖c o‖ + (1 / 2) * ∑ p, (xiCoef τ a p : ℝ) *
      (∑ k, ((A p).a k : ℝ) * Real.log ‖c (some k)‖ + ∑ k, ((A p).a k : ℝ) * Real.log ‖c (κ₁ k₀ k)‖) = 0 := by
    have e2 : ∑ p, (xiCoef τ a p : ℝ) *
        (∑ k, ((A p).a k : ℝ) * Real.log ‖c (some k)‖ + ∑ k, ((A p).a k : ℝ) * Real.log ‖c (κ₁ k₀ k)‖) =
        ∑ k, ((∑ p, xiCoef τ a p * (A p).a k : ℤ) : ℝ) * (Real.log ‖c (some k)‖ + Real.log ‖c (κ₁ k₀ k)‖) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by push_cast; ring
    rw [e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [← sub_mul, hd]
    rw [Fintype.sum_option, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_single k₀]
    · simp only [Option.elim, hxi, κ₁_self, if_true]
      push_cast
      ring
    · intro k _ hk
      simp only [Option.elim, κ₁_ne hk, if_neg (Ne.symm hk)]
      push_cast
      ring
    · simp
  have e3 : ∑ p, (xiCoef τ a p : ℝ) * (Real.log ((A p).h (fstPt k₀ z)) + ∑ k, ((A p).a k : ℝ) * Real.log ‖c (some k)‖ +
      (Real.log ((A p).h (sndPt k₀ z)) + ∑ k, ((A p).a k : ℝ) * Real.log ‖c (κ₁ k₀ k)‖)) =
      ∑ p, (xiCoef τ a p : ℝ) * (Real.log ((A p).h (fstPt k₀ z)) + Real.log ((A p).h (sndPt k₀ z))) +
      ∑ p, (xiCoef τ a p : ℝ) *
        (∑ k, ((A p).a k : ℝ) * Real.log ‖c (some k)‖ + ∑ k, ((A p).a k : ℝ) * Real.log ‖c (κ₁ k₀ k)‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e3]
  linarith
end PositivityTheory.Xgp.c_sqsys
