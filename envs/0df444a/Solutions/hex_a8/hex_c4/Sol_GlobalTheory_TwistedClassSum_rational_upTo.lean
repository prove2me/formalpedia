-- Prove2me | solution 1 for GlobalTheory.TwistedClassSum.rational_upTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:57:18.865114+00:00
-- url     : https://prove2.me/submissions/e5a160af-4314-4eae-903c-b8c0b9c47041

import Mathlib
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Definitions.hex_39.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TupPrimeEmpty
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapOfOfPtIdent
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCoreStatement
import Definitions.hex_2d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormClassSumNormalisedDataStatement
import Definitions.hex_32.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuplesStatement
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormalisedTupleDataOverCoefficientFieldStatement
import Definitions.hex_ba.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRationalOfOneMapOverL
import Theorems.hex_65.hex_d2.Thm_GlobalTheory_TwistedClassSum_adForm_smul
import Theorems.hex_a9.hex_0e.Thm_GlobalTheory_TwistedClassSum_exists_translate
import Theorems.hex_72.hex_41.Thm_GlobalTheory_TwistedClassSum_exists_adForm_of_translate
import Theorems.hex_26.hex_a0.Thm_GlobalTheory_TwistedClassSum_ennreal_volume_ratio_step_cancel
import Theorems.hex_a6.hex_00.Thm_Formalism_L2_PjFree_lieFac_pos
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_92.hex_76.Thm_Formalism_L2_Pj_lieFac_pos
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_bd.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RationalFormValues_ValuesIn_reps
import Theorems.hex_87.hex_a2.Thm_GlobalTheory_LinDescent_exists_translate
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistedClassSum
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.OneMapTuples GlobalTheory.OnTies GlobalTheory.TwistField GlobalTheory.RealIndexBound GlobalTheory.AdTh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
  {i : Fin D.R.m}
variable {Tp : Type} {tup : Tp → T0} {O O' : OMDat T.toCore R i Tp tup}
namespace GlobalTheory.TwistedClassSum
theorem _root_.solution (fw : FWTie T R κ v₀) (hHW : R.models_HW) (hmem : R.thP_thF_mem) (hU : R.LUnif) {ph : ℂ}
    (hP : O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0))
    (hrow : O.OneMapOf (κ i) (v₀ i (sg0 D A)) (T.cE ((i : ℕ) + 1) O.s0) ph)
    (hF : O'.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange)
    (hP' : O'.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O'.s0))
    {cc : (T.U ((i : ℕ) + 1) T.σ₀).Comp → ℂ} {u u' : ℂ} (hS : SerOf O (κ i) (v₀ i (sg0 D A)) (u • cc) 1)
    (hS' : SerOf O' (κ i) (v₀ i (sg0 D A)) (u' • cc) 1) (hex : ∀ t x, ∃ f ∈ cuspOf O' (κ i), IsCls O' t x f)
    (t : Tp) (x₀ : A.fam.amb.FL i (tup t)) :
    ∃ y, ph • R.thF i (tup t) (jVx R i (tup t) x₀) = (u' / u) • adForm R i y := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨z, k, hk, h⟩ := exists_translate (O := O) fw hP hrow
  obtain ⟨ze, h⟩ := h t
  obtain ⟨r, J, hr, h2, h3, h4⟩ := (hP.tuple t).reps
  obtain ⟨r', J', hr', h2', -, -⟩ := (hP'.tuple t).reps
  obtain ⟨x, hx⟩ := h2 x₀
  obtain ⟨x', hx'⟩ := h2' x₀
  obtain ⟨f, hf, hc, h⟩ := h x ((h4 x).2 ⟨x₀, hx⟩)
  obtain ⟨f', hf', hc'⟩ := hex t x'
  have hl : ((lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA (κ i)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (lieFac_pos _ _ _).ne'
  have e : ∀ g, rdAd O f g = u' / u * rdAd O' f' g := fun g => by
    have e1 := hS.2.2 t r J hr _ x hx f ((mem_cusp _ _ _ _ _ _).1 hf).1 hc g
    have e2 := hS'.2.2 t r' J' hr' _ x' hx' f' ((mem_cusp _ _ _ _ _ _).1 hf').1 hc' g
    have h0 : u * cc (O.dict g).1 ≠ 0 := norm_ne_zero_iff.1 ((hS.1 (O.dict g).1).trans_ne one_ne_zero)
    have e3 : u * cc (O.dict g).1 * (lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA (κ i)) : ℂ) * O.mu g *
        rdU (unfBC O.hle (T.U ((i : ℕ) + 1)) (inC O.c')) f (O.dict g).1 (O.dict g).2 =
        u' * cc (O.dict g).1 * (lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA (κ i)) : ℂ) * O.mu g *
        rdU (unfBC O'.hle (T.U ((i : ℕ) + 1)) (inC O'.c')) f' (O'.dict g).1 (O'.dict g).2 := e1.symm.trans e2
    exact ennreal_volume_ratio_step_cancel h0 hl e3 _
  have hm : ph • R.thF i (tup t) (jVx R i (tup t) x₀) ∈ R.Wall i (sg0 D A) := (R.Wall i (sg0 D A)).smul_mem ph (hmem i _ _)
  obtain ⟨y, hy⟩ := exists_adForm_of_translate (O := O) (O' := O') fw hHW hU hrow.1 hk hF hf' hm (u' / u * D.what₂.embLL ze)
    fun q => ((congrArg (ph * ·) (congrFun (h3 _ x hx) q).symm).trans (h q)).trans (by rw [e]; ring)
  exact hn ⟨ze • y, hy.trans ((mul_smul _ _ _).trans (congrArg ((u' / u) • ·) (adForm_smul ze y).symm))⟩
end GlobalTheory.TwistedClassSum
