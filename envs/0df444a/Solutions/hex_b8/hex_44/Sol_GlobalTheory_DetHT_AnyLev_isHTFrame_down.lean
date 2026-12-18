-- Prove2me | solution 1 for GlobalTheory.DetHT.AnyLev.isHTFrame_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T07:01:17.611775+00:00
-- url     : https://prove2.me/submissions/8d65e4b5-18c5-4bbc-ad69-e071f5a7de90

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateConstantEverywhere
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanExistenceEverywhere
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLawsOfSignature
import Definitions.hex_3d.hex_82.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
import Definitions.hex_61.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFrBelow
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Definitions.hex_19.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FieldTwistConditions
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringHypAnyLevel
import Theorems.hex_b1.hex_eb.Thm_GlobalTheory_DetHT_AnyLev_pointOver_down
import Theorems.hex_5e.hex_d6.Thm_GlobalTheory_DetHT_AnyLev_isHTChange_down
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_5d.hex_e9.Thm_GlobalTheory_CovPull_below_exists
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_FrameLift_frOver_map
import Theorems.hex_40.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_ee.hex_8d.Thm_GlobalTheory_TransferCompare_allTest_framed
import Theorems.hex_8e.hex_04.Thm_GlobalTheory_TransferCompare_frBC_framed
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bf.hex_a8.Thm_P2M_Formalism_BasicNotions_Examples__GatR_isAdicComplete_e5d83f2ed8a2
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.AnyLev
open GlobalTheory.CovPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]
  [StarRing (𝓞 E)]
variable [Algebra c.F C] [Algebra d.c₂.F C] [IsAlgClosed C] [CharZero C] [Algebra ℤ_[p] C] [Algebra ℤ_[p] O]
  [IsScalarTower ℤ_[p] O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace GlobalTheory.DetHT.AnyLev
theorem _root_.solution (hO : GlobalTheory.ClsVal.Cmp.OverBase d) (hK : KA l ≤ KA d.l₂)
    (hc : ∀ a : c.F, algebraMap d.c₂.F C (d.eF a) = algebraMap c.F C a) {T : CDVR} {io : c.F →+* T.Fr}
    {io₂ : d.c₂.F →+* T.Fr} {b₂ : IntFr d.Xo₂ d.c₂ T io₂} {b : IntFr Xo c T io}
    (hb : letI := io.toAlgebra; letI := io₂.toAlgebra; FrOver d b₂.1 b.1)
    {k₂ : letI := io₂.toAlgebra; T.Fr →ₐ[d.c₂.F] C} {k : letI := io.toAlgebra; T.Fr →ₐ[c.F] C}
    (hk : letI := io.toAlgebra; letI := io₂.toAlgebra; k₂.toRingHom = k.toRingHom) {y₂ : FrPt d.Xo₂ d.c₂ C}
    (h : IsHTFrame p v O b₂ k₂ y₂) : ∃ y : FrPt Xo c C, FrOver d y₂ y ∧ IsHTFrame p v O b k y := by
  letI := io.toAlgebra
  letI := io₂.toAlgebra
  obtain ⟨-, kO, P, ψ, z₂, h1, h2, h3⟩ := h
  obtain ⟨y, hy⟩ := below_exists d hO hK hc y₂
  obtain ⟨z, hz⟩ := GlobalTheory.TransferCompare.frBC_framed Xo c T.Fr C k b.1
  have hz' : FrOver d z₂ z := GlobalTheory.FrameLift.frOver_map d (ψ := k) (ψ₂ := k₂) hk hb hz h2
  refine ⟨y, hy, GlobalTheory.TransferCompare.allTest_framed Xo c C y, kO, P, ψ ≫ d.m.φ, z, ?_, hz,
    isHTChange_down d hc hz' hy h3⟩
  rw [← hk]
  exact pointOver_down d hb.1 h1
end GlobalTheory.DetHT.AnyLev
