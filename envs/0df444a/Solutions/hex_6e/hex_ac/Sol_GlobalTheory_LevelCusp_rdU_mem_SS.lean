-- Prove2me | solution 1 for GlobalTheory.LevelCusp.rdU_mem_SS
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:45:04.346966+00:00
-- url     : https://prove2.me/submissions/f0fbb597-a33d-4753-918c-2cacced10834

import Mathlib
import Definitions.hex_52.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPointsStatement
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_34.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteDimensionalOfLeHolSub
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfSabMap
import Definitions.hex_5e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnitGramFrameBorelChange
import Definitions.hex_31.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsEqConstMulOfForallExistsNormEqStatement
import Definitions.hex_44.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRationalIsometryOfTraceIsometryStatement
import Definitions.hex_13.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotAntiIsometryOfTriangularRelatedPeriodsStatement
import Definitions.hex_61.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesDifferByIsometryAndTriangularOfPeriodsStatement
import Definitions.hex_70.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryTriangularPeriodsOfFramePointMoveStatement
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemCuspFormsOfMultipleRationalIsometryMoveStatement
import Definitions.hex_4c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMoveStatement
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_Dict_Extend_differentiable_lact
import Theorems.hex_cf.hex_04.Thm_GlobalTheory_Dict_Extend_lact_rmul
import Theorems.hex_a9.hex_47.Thm_GlobalTheory_Dict_Pull_cast_bchar
import Theorems.hex_c3.hex_09.Thm_GlobalTheory_Dict_Pull_cast_bor
import Theorems.hex_0f.hex_1e.Thm_GlobalTheory_Dict_Pull_cast_diff
import Theorems.hex_3c.hex_4a.Thm_GlobalTheory_Dict_Pull_cast_rmul
import Theorems.hex_3b.hex_e6.Thm_GlobalTheory_FrameNorm_exists_unitFr_frBor
import Theorems.hex_4f.hex_c7.Thm_GlobalTheory_Frames_algebraic_laws
import Theorems.hex_9a.hex_5f.Thm_GlobalTheory_LevelCusp_IsMatch_mem_dom
import Theorems.hex_dd.hex_ab.Thm_GlobalTheory_LevelCusp_exists_match
import Theorems.hex_a6.hex_e8.Thm_GlobalTheory_LevelCusp_laU_match
import Theorems.hex_90.hex_5c.Thm_GlobalTheory_T_mem_cuspForms_of_multiple_rational_isometry_move
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_c9.hex_64.Thm_P2M_GlobalTheory_T_exists_eq_const_mul_of_forall_exists_norm_eq__22882968d2af
import Theorems.hex_9c.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_bchar_ne
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LevelCusp
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Formalism.L2.PjFree.Unf Xo c σ r}
theorem solution (hσ : Formalism.L2.PjFree.GoodEmb c σ) (hU : Formalism.L2.PjFree.IsUnf U) (hr : 1 ≤ r)
    (hxi : ∀ k k' (τ : E →+* ℂ), ‖τ (U.X k).ξ0‖ = ‖τ (U.X k').ξ0‖) {w : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hD : Dom w n)
    {f g : Rul Xo c} (hf : f ∈ sec Xo c w n) (hg : g ∈ sec Xo c w n)
    (hfc : ∀ k, Formalism.L2.PjFree.rdU U f k ∈ (U.X k).SS (Formalism.L2.PjFree.laU U w n k))
    (hmv : ∀ y : FrPt Xo c (CAt σ), ∃ (ρ : Xo.X ⟶ Xo.X) (ν : SABMap Xo.univ.t Xo.univ.t ρ) (y' : FrPt Xo c (CAt σ)),
      FrMove ρ ν y y' ∧ evR Xo c g y = evR Xo c f y') (k : U.Comp) :
    Formalism.L2.PjFree.rdU U g k ∈ (U.X k).SS (Formalism.L2.PjFree.laU U w n k) := by
  have hsec := hU.2.2.2.2.1 w n hD g hg k
  obtain ⟨hun1, hun2⟩ := GlobalTheory.FrameNorm.exists_unitFr_frBor E H Dw l Xo c σ r U hσ hU
  obtain ⟨⟨k', a, h⟩, c₀, hc⟩ := GlobalTheory.T.exists_eq_const_mul_of_forall_exists_norm_eq' (Frame (U.X k).Ψ r)
    (Σ k' : U.Comp, {a : GL (Fin r) E // IsMatch (U.X k) (U.X k') a}) (U.X k).dom (FourierCoefficientDomain.isOpen_dom _)
    (GlobalTheory.frames_isConnected E r (U.X k)).isPreconnected (GlobalTheory.frames_isConnected E r (U.X k)).nonempty
    (Formalism.L2.PjFree.rdU U g k) (fun i x => Formalism.L2.PjFree.rdU U f i.1 (lact i.2.1 (castFr i.2.2.psi x))) hsec.1
    (fun i => (hfc i.1).1.1.1.comp ((GlobalTheory.Dict.Extend.differentiable_lact i.2.1).comp
      (GlobalTheory.Dict.Pull.cast_diff i.2.2.psi)).differentiableOn fun x hx => i.2.2.mem_dom hx)
    (fun x hx => by
      obtain ⟨x₀, hx₀, ⟨b₀, hb₀, e₀⟩, -⟩ := hun1 k ⟨x, hx⟩
      obtain ⟨ρ, ν, y', hm, hv⟩ := hmv (U.un k x₀)
      obtain ⟨k', x', t, hx', hb⟩ := hun2 y'
      obtain ⟨a, h, b, hbB, hxb, hb1, ht⟩ := exists_match hσ hU hr hxi hm hb hx₀ hx'
      refine ⟨⟨k', a, h⟩, ?_⟩
      have hQ := (hfc k').1.1
      have v1 : Formalism.L2.PjFree.rdU U g k x₀.1 = Formalism.L2.PjFree.toC (evR Xo c g (U.un k x₀)) := dif_pos x₀.2
      have v2 : Formalism.L2.PjFree.rdU U f k' x'.1 = Formalism.L2.PjFree.toC (evR Xo c f (U.un k' x')) := dif_pos x'.2
      have v3 := (GlobalTheory.Frames.algebraic_laws GlobalTheory.lawsFieldsSeparately.2.1 E H Dw l Xo c).2.2.2.2.2.2 (CAt σ)
        (inferInstanceAs (IsReduced ℂ)) w n f hf t _ y' hb
      have v4 : ‖Formalism.L2.PjFree.toC (wchar (ex Dw w n) t : CAt σ)‖ = 1 := by
        have : Formalism.L2.PjFree.toC (wchar (ex Dw w n) t : CAt σ) =
          ∏ j, Formalism.L2.PjFree.toC (t j : CAt σ) ^ ex Dw w n j := rfl
        rw [this, norm_prod]
        exact Finset.prod_eq_one fun j _ => by
          rw [norm_pow, show ‖Formalism.L2.PjFree.toC (t j : CAt σ)‖ = 1 from ht j, one_pow]
      have v5 : ‖Formalism.L2.PjFree.rdU U g k x₀.1‖ = ‖Formalism.L2.PjFree.rdU U f k' x'.1‖ := by
        rw [v1, v2, hv, v3]
        exact (norm_mul (Formalism.L2.PjFree.toC (wchar (ex Dw w n) t : CAt σ)) _).trans (by rw [v4, one_mul]; rfl)
      have v6 : ‖bchar (Formalism.L2.PjFree.laU U w n k') b‖ = 1 := by
        unfold bchar
        simp only [norm_prod, norm_zpow, hb1, one_zpow, Finset.prod_const_one]
      rw [hxb, hQ.2.1 _ (h.mem_dom x₀.2) b hbB, norm_mul, v6, one_mul, e₀, hsec.2.1 x hx b₀ hb₀,
        GlobalTheory.Dict.Pull.cast_rmul, GlobalTheory.Dict.Extend.lact_rmul,
        hQ.2.1 _ (h.mem_dom hx) _ (GlobalTheory.Dict.Pull.cast_bor h.psi hb₀),
        GlobalTheory.Dict.Pull.cast_bchar h.psi (laU_match h w n), norm_mul, norm_mul] at v5
      exact mul_left_cancel₀ (norm_ne_zero_iff.2 (AR.Up.OntoE.bchar_ne _ _ hb₀)) v5)
  exact GlobalTheory.T.mem_cuspForms_of_multiple_rational_isometry_move E r _ _ a h _ _ (laU_match h w n) _ _ c₀ hsec (hfc k') hc
