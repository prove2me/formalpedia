-- Prove2me | solution 1 for GlobalTheory.ThetaLower.thetaRule_sum_lower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:39:13.310663+00:00
-- url     : https://prove2.me/submissions/025465ae-598d-4034-89cb-b1d6a2b35cea

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValCAlpha
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_56.hex_92.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupGenTies
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GCauchyHolds
import Definitions.hex_f0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_SemicharUnitFrame
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactor
import Definitions.hex_f6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaFunctionTorusL2Norm
import Definitions.hex_76.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_RelabellingGoodEmbeddingIsTypeFn
import Definitions.hex_3c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleValuePeriods
import Definitions.hex_a2.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivLevelSqEqAlpha
import Definitions.hex_da.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HmEqDiagonal
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfRows
import Definitions.hex_f5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsTorusAtOfIsTorusOf
import Definitions.hex_ea.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivProdFockEqTranslate
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsPiActLOfIsTorusOf
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsRepsLevelTranslates
import Definitions.hex_a3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DatumNsmulEqZero
import Definitions.hex_75.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DeterminantBlockProductRenameTorusPolynomial
import Definitions.hex_97.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumLeFinsumOfSurjectsOntoFinset
import Theorems.hex_6b.hex_b6.Thm_GlobalTheory_AnVal_IsPiAct_isPi_actL_of_isTorusOf
import Theorems.hex_f0.hex_38.Thm_GlobalTheory_AnVal_marking_iso_mod
import Theorems.hex_a3.hex_3d.Thm_GlobalTheory_AnVal_thetaRule_value_periods
import Theorems.hex_6e.hex_e9.Thm_GlobalTheory_BlockRen_blockProd_rename
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_EtaAn_ThetaTorus_theta_section_l2_torus
import Theorems.hex_39.hex_93.Thm_GlobalTheory_EtaAn_relab_isTypeFn
import Theorems.hex_e8.hex_8c.Thm_GlobalTheory_HermDiag_hm_eq_diagonal
import Theorems.hex_86.hex_ad.Thm_GlobalTheory_OrthoPeriodTorus_isTorusAt_of_isTorusOf
import Theorems.hex_87.hex_ee.Thm_GlobalTheory_ScalarTorus_exists_torusOf_rows
import Theorems.hex_22.hex_14.Thm_GlobalTheory_ThetaLower_differentiable_translate
import Theorems.hex_f5.hex_fd.Thm_GlobalTheory_ThetaLower_exists_kappa
import Theorems.hex_6b.hex_38.Thm_GlobalTheory_ThetaLower_exists_mult_le
import Theorems.hex_8e.hex_4d.Thm_GlobalTheory_ThetaLower_finite_levQ
import Theorems.hex_a0.hex_e8.Thm_GlobalTheory_ThetaLower_normSq_emb_bar
import Theorems.hex_6a.hex_54.Thm_GlobalTheory_ThetaLower_norm_dmin
import Theorems.hex_1a.hex_43.Thm_GlobalTheory_ThetaLower_norm_sq_value
import Theorems.hex_f1.hex_c3.Thm_GlobalTheory_ThetaLower_sum_le_finsum
import Theorems.hex_3a.hex_af.Thm_GlobalTheory_ThetaLower_theta_law
import Theorems.hex_e3.hex_34.Thm_GlobalTheory_ThetaLower_value_torus
import Theorems.hex_a0.hex_84.Thm_GlobalTheory_ThetaTorus_I_holds
import Theorems.hex_47.hex_27.Thm_GlobalTheory_isReps_level_translates
import Theorems.hex_4f.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_rep_level
import Theorems.hex_80.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_nonempty_unfAt
import Theorems.hex_64.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_nonempty_unitAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaLower
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal GlobalTheory.BlockTh GlobalTheory.EtaAn
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution : ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (k : U.Comp) (x : (U.X k).dom) (xR : ℝ) (nab : NabV Xo c), IsNab Xo c nab → GoodEmb c σ → IsUnf U → FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (U.un k x) → (U.X k).IsOrtho x.1 → (∀ τ : E →+* ℂ, ‖τ (U.X k).ξ0‖ = xR) → ∀ α : 𝓞 E, α * H.bar α = (l.M : 𝓞 E) → l.Mb = Ideal.span {H.bar α} → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (P₁ : MvPolynomial (LtN Dw n) c.F), P₁ ∈ harmA c a n → IsBlockProd P₁ → ∀ (R0 : ℝ) (m : ℕ), RunOK E r P₁.totalDegree l.M R0 m → (Dw.p ≤ m ∨ Dw.q ≤ m) → ∃ (T : I2.PT E) (Pr : I2.Par T P₁.totalDegree), T.r = r ∧ Pr.q = l.M ∧ Pr.m = m ∧ Pr.ph = I2.phiFD (U.X k) (I2.th (E := E) l.M R0) x.1 ∧ ∀ f : (Fin n → LevQ Dw l) → Rul Xo c, (∀ q, IsThRule Xo c nab (fun b => levRep (q b)) P₁ (f q)) → (2 * xR / l.M) ^ P₁.totalDegree * Pr.Jbound n ≤ ∑ᶠ q, ‖toC (evR Xo c (f q) (U.un k x))‖ ^ 2 := by
  intro hCI E _ _ _ H Dw l Xo c _ σ r U k x xR nab hnab hσ hU hft hx hxR α hα hMb a n P₁ hP hB R0 m hrun hm
  classical
  obtain ⟨W⟩ := nonempty_unfAt hU k x
  have hu := norm_dmin (U.X k) hx
  obtain ⟨Wu⟩ := nonempty_unitAt W hu
  have hM0 : (0 : ℝ) < l.M := by have := l.three_le; exact_mod_cast (by omega : 0 < l.M)
  have hxR0 : 0 < xR := by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    rw [← hxR τ]
    exact norm_pos_iff.2 ((map_ne_zero τ).2 (U.X k).ξ0_ne)
  have hHm : Wu.Hm = Matrix.diagonal fun _ => ((2 * xR : ℝ) : ℂ) := by
    rw [GlobalTheory.HermDiag.hm_eq_diagonal E H Dw l Xo c σ r U k x W Wu hσ hU hx]
    simp only [hxR]
  obtain ⟨hbij, hmul, hty⟩ := relab_isTypeFn E H Dw l Xo c σ hσ
  change Function.Bijective (relab c σ) at hbij
  change ∀ τ, Dw.mult (relab c σ τ) = Dw.mult τ at hmul
  have hty' : IsTypeFn H (W.F.Di (W.ik k)).p (W.F.Di (W.ik k)).q (fun j => relab c σ (W.e j).1) := by
    rw [(W.F.sig _).1, (W.F.sig _).2]; exact hty W.g W.e
  have hDm : ∀ τ, (W.F.Di (W.ik k)).mult τ = Dw.mult τ := fun τ => by
    simp only [Datum.mult, (W.F.sig _).1, (W.F.sig _).2]
  obtain ⟨T, ψ, hT, hrow⟩ := GlobalTheory.ScalarTorus.exists_torusOf_rows E H (W.F.Di (W.ik k)) W.g
    (fun j => relab c σ (W.e j).1) W.Pm (2 * xR) (fun j => (W.e j).2.1) (by positivity) hty' W.per
    (fun a b => by rw [← hHm]; exact Wu.c1 a b)
    (fun j => by rw [hDm, hmul]; exact (W.e j).2.2)
    (fun j j' h h' => by
      apply W.e.injective
      have h1 := hbij.1 h
      generalize W.e j = y at h1 h'
      generalize W.e j' = y' at h1 h'
      obtain ⟨τ, i⟩ := y
      obtain ⟨τ', i'⟩ := y'
      dsimp only at h1 h'
      subst h1
      rw [Fin.ext h'])
  rw [← hHm] at hT
  obtain ⟨-, hTr, hTph⟩ := GlobalTheory.OrthoPeriodTorus.isTorusAt_of_isTorusOf E H Dw l Xo c σ r U k x W Wu T ψ hσ hU hx hT
  have hdim : ∀ τ, T.dim τ = Dw.mult τ := fun τ => (hT.2.1 τ).trans (hDm τ)
  have hd : ∀ τ, Dw.mult τ ≤ T.dim (relab c σ τ) := fun τ => by rw [hdim, hmul]
  obtain ⟨hP0, hhom, nb, bs, hdisj, hDF, hren⟩ := GlobalTheory.BlockRen.blockProd_rename E H Dw n c.F σ P₁ hB T.dim
    (relab c σ) hd hbij.1
  obtain ⟨hθ, hlaw⟩ := theta_law hU W Wu hu
  obtain ⟨hsec, hl2, -⟩ := ThetaTorus.theta_section_l2_torus E H _ _ _ W.Pm Wu.Hm T ψ Wu.θ Wu.Fd hT hθ hlaw Wu.c8
  rw [Wu.c9] at hl2
  set s : (Fin 1 → I2.Vsp T.dim) → ℂ := fun v => Wu.θ (ψ.symm (v 0)) with hs
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hl2
    simp [I2.PT.l2, I2.PT.ptN2] at hl2
  have hπ := IsPiAct.isPi_actL_of_isTorusOf E H _ _ _ W.Pm Wu.Hm T ψ W.per hT α l.M hα
  choose x2 hx2a hx2b using fun q : LevQ Dw l => Pf.rep_level Dw l (levRep q)
  obtain ⟨hmi, hms⟩ := marking_iso_mod E H Dw l Xo c _ _ _ W.F (W.ik k)
  let mk : Dw.La →+ I2.Vsp T.dim :=
    (ψ.toLinearMap.toAddMonoidHom.comp W.Pm).comp (W.F.t (W.ik k)).toAddMonoidHom
  have hmk : ∀ a, mk a = ψ (W.Pm (W.F.t (W.ik k) a)) := fun _ => rfl
  have hnat : ∀ b, ψ (W.Pm (l.M • b)) = (l.M : ℂ) • ψ (W.Pm b) := fun b => by
    rw [map_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨K, hK, hKq⟩ := GlobalTheory.isReps_level_translates E H Dw l T mk α hα hMb
    (fun a => (hT.2.2.2.1 _).2 ⟨_, rfl⟩)
    (fun β a => by
      rw [hmk, hmk, map_smul, ← hT.2.2.2.2.1]
      exact congrArg ψ (funext fun j => W.per.1 β _ j))
    (fun a ⟨v, hv, h⟩ => by
      obtain ⟨b, rfl⟩ := (hT.2.2.2.1 v).1 hv
      rw [hmk, ← hnat] at h
      exact hmi a ⟨b, W.per.2.1 (ψ.injective h)⟩)
    (fun v hv => by
      obtain ⟨b, rfl⟩ := (hT.2.2.2.1 v).1 hv
      obtain ⟨a, e, rfl⟩ := hms b
      exact ⟨a, ψ (W.Pm e), (hT.2.2.2.1 _).2 ⟨_, rfl⟩, by rw [map_add, map_add, hnat, hmk]⟩)
    x2 hx2a hx2b n
  obtain ⟨κ, hκ, hκm⟩ := exists_kappa c σ hP hP0 hhom (fun τ => relab c σ τ ((H.bar α : 𝓞 E) : E)) l.M
    (fun τ => normSq_emb_bar α l.M hα _)
  obtain ⟨τ0, hτ0⟩ := exists_mult_le Dw m hm
  obtain ⟨Pr, hq, hR, hm'⟩ := hrun T hTr ⟨τ0, by rwa [hdim]⟩
  refine ⟨T, Pr, hTr, hq, hm', by rw [I2.Par.ph, hq, hR, hTph], fun f hf => ?_⟩
  have hI : Pr.Jbound n ≤ ∑ b ∈ K, ‖I2.polyDeriv (I2.P1 bs) I2.dir (T.U l.M b (I2.s0 T (vspActL α) s)) 0‖ ^ 2 := by
    have gen : ∀ (d : ℕ) (_ : I2.DF bs = d) (Pr : I2.Par T d), Pr.q = l.M →
        Pr.Jbound n ≤ ∑ b ∈ K, ‖I2.polyDeriv (I2.P1 bs) I2.dir (T.U l.M b (I2.s0 T (vspActL α) s)) 0‖ ^ 2 := by
      rintro d rfl Pr hq
      have := GlobalTheory.ThetaTorus.I_holds E T n nb bs hdisj Pr (vspActL α) (hq ▸ hπ) s hsec hs0 K (hq ▸ hK)
      rwa [hl2, one_pow, _root_.mul_one, hq] at this
    exact gen _ hDF Pr hq
  haveI := finite_levQ Dw l
  refine le_trans (mul_le_mul_of_nonneg_left hI (pow_nonneg (div_nonneg (by positivity) hM0.le) _)) ?_
  rw [Finset.mul_sum]
  refine sum_le_finsum K (fun q i => I2.act (H.bar α) (-(((l.M : ℂ) ^ 2)⁻¹ • mk (x2 (q i)))))
    (fun b => (2 * xR / l.M) ^ P₁.totalDegree *
      ‖I2.polyDeriv (I2.P1 bs) I2.dir (T.U l.M b (I2.s0 T (vspActL α) s)) 0‖ ^ 2)
    (fun q => ‖toC (evR Xo c (f q) (U.un k x))‖ ^ 2) hKq
    (fun q => ?_) fun _ => sq_nonneg _
  have hv := (GlobalTheory.AnVal.thetaRule_value_periods hCI E H Dw l Xo c σ r U k x W Wu nab hnab hft n (fun b => levRep (q b))
    (fun b => x2 (q b)) (fun b => hx2a _) (fun b => hx2b _) a P₁ hP (f q) (hf q)).2
  have hw := value_torus T W.e ψ Wu.Hm Wu.θ hT.2.2.1 hθ (relab c σ) hd _ hrow α l.M hα _ κ hκm
    (fun b => ((l.M : ℂ) ^ 2)⁻¹ • W.Pm (W.F.t (W.ik k) (x2 (q b))))
  rw [hren _ _ (differentiable_translate T _ _ _ _ hsec.1 _)] at hw
  simp only [map_smul] at hw
  exact norm_sq_value _ κ _ l.M _ (2 * xR) hM0 (by positivity) hκ (hv.trans (congrArg _ hw))
