-- Prove2me | solution 1 for GlobalTheory.WholeFlag.GlueProof.chosen_minor_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:28:40.128659+00:00
-- url     : https://prove2.me/submissions/b03159dd-83ab-4d18-a5aa-44064f185802

import Mathlib
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
import Definitions.hex_b9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartMinorRegularity
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_dd.hex_27.Thm_GlobalTheory_NormExt_w_valAt_eq_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_cc.hex_7a.Thm_GlobalTheory_WholeFlag_GlueProof_valAt_symm
import Theorems.hex_28.hex_0e.Thm_GlobalTheory_WholeFlag_GlueProof_w_nmin
import Theorems.hex_4e.hex_63.Thm_GlobalTheory_WholeFlag_minorAt_zero
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
open IsDedekindDomain GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.GlueProof
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.GlueProof
namespace GlobalTheory.WholeFlag.GlueProof
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F} {g : ℕ} (A : Fin g → Adl C Y) (p : ℕ) (V : Cover Y) (W : Y.X.Opens) {ι : Type} (U : ι → V.X.Opens) (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField) (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn) (L : Fin g → LB V.X) (m : ℕ) (r : ∀ i, ((L i).pull V.j).ι → V.G.functionFieldˣ), Hyp A p V W U H J d T L m r → ∀ (v : HeightOneSpectrum (𝓞 F)), resP v = p → ∀ (e : Ext v) (y : AlgPt Y), below y.1 ∈ W → ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j → ∀ q : Idx ι L, ⊤ ≤ yt ⁻¹ᵁ chartOpen V U H L m r q → ∀ (k : ℕ) (hk : k ≤ g), 0 < e.w (minorAt (valMat V (H q.1) (T (below y.1)) z) k hk (q.2.1 k)) ∧ ∀ σ : Fin k → Fin (g + g), e.w (minorAt (valMat V (H q.1) (T (below y.1)) z) k hk σ) ≤ e.w (minorAt (valMat V (H q.1) (T (below y.1)) z) k hk (q.2.1 k)) := by
  intro F _ _ Y C g A p V W ι U H J d T L m r hH v hv e y hyW z yt hz hyt q hq k hk
  obtain ⟨hp, hg, hJ, hgen, hm, hcov, hcovL, hT, hGd, hrl, hnorm, hreg, htest⟩ := hH
  obtain ⟨ν, hν, hlg, hU⟩ := htest v hv e y hyW z yt hz hyt
  have hq1 : ⊤ ≤ yt ⁻¹ᵁ U q.1 := fun x hx => (hq hx).1
  obtain ⟨hle, hex, -, -⟩ := hU q.1 hq1
  have hc : yt (IsLocalRing.closedPoint e.O) ∈ chartOpen V U H L m r q := hq (x := IsLocalRing.closedPoint e.O) trivial
  have hbπ : V.π (below z) = below y.1 := by rw [← hz]; rfl
  have hjz : V.j (below z) ∈ chartOpen V U H L m r q := by
    have e1 : V.j (below z) = below (spMap e.O.subtype ≫ yt) := by rw [hyt]; rfl
    rw [e1]
    exact hq (x := below (spMap e.O.subtype)) trivial
  have hν0 : ν 0 = 1 := by
    obtain ⟨σ, hσ⟩ := hex 0 (Nat.zero_le g)
    rw [← hσ, minorAt_zero, map_one]
  have hHz : ∀ a b, RegAt (below z) ((H q.1 * ((T (below y.1)).map V.φ)⁻¹) a b) := by
    have := hreg q.1 (below z) hjz.1
    rw [hbπ] at this
    exact this
  have hGd' : ∀ i, UnitAt (V.π (below z)) (genAt (A i).D (below y.1) * d (below y.1) i) := by
    rw [hbπ]; exact fun i => hGd i (below y.1)
  have hrl' : ∀ i, UnitAt (below z) (V.φ (genAt (A i).D (below y.1) ^ m) * (frames r q.2.2 i : V.G.functionField)) := by
    intro i
    have := hrl i (fun _ => q.2.2 i) (below z) ((LB.pull_U V.j (fun _ => q.2.2 i)).ge (hjz.2.1 i))
    rw [hbπ] at this
    exact this
  have hnorm' : ∀ i, (m : ℝ) * (A i).lg v e y =
      Real.log (e.w (valAt z (V.φ (genAt (A i).D (below y.1) ^ m) * (frames r q.2.2 i : V.G.functionField)))) :=
    fun i => hnorm i v hv e y z yt (fun _ => q.2.2 i) hz hyt (fun x hx => (hq hx).2.1 i)
  have hlg' : ∀ i : Fin g, (A i).lg v e y = Real.log (e.w (valAt (z ≫ V.π) (genAt (A i).D (below y.1) * d (below y.1) i))) +
      Real.log (ν ((i : ℕ) + 1)) - Real.log (ν (i : ℕ)) := by
    rw [hz]; exact hlg
  have hw := w_nmin V e z (H q.1) (frames r q.2.2) m k hk (q.2.1 k) (T (below y.1)) (d (below y.1))
    (fun i => genAt (A i).D (below y.1)) (hT _).1 (hT _).2 hHz hGd' hrl' ν hν hν0 (fun i => (A i).lg v e y) hnorm' hlg'
  have h1 := GlobalTheory.NormExt.w_valAt_eq_one e yt (hc.2.2 k hk)
  rw [hyt, valAt_symm] at h1
  rw [h1] at hw
  have hνk := hν k hk
  have hX : e.w (minorAt (valMat V (H q.1) (T (below y.1)) z) k hk (q.2.1 k)) = ν k := by
    have h2 : e.w (minorAt (valMat V (H q.1) (T (below y.1)) z) k hk (q.2.1 k)) ^ m = ν k ^ m := by
      have hpos : 0 < ν k ^ m := pow_pos hνk m
      have := hw.symm
      rw [div_eq_one_iff_eq hpos.ne'] at this
      exact this
    exact (pow_left_inj₀ (e.w.nonneg _) hνk.le hm.ne').1 h2
  rw [hX]
  exact ⟨hνk, fun σ => hle k hk σ⟩
end GlobalTheory.WholeFlag.GlueProof
