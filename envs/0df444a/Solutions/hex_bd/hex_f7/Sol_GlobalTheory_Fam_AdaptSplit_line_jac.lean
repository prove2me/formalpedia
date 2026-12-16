-- Prove2me | solution 1 for GlobalTheory.Fam.AdaptSplit.line_jac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:59:43.273222+00:00
-- url     : https://prove2.me/submissions/53f9564a-0e3c-4891-8900-5bcebb592cbd

import Mathlib
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfJacFrame
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfSplitW
import Definitions.hex_6f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SliceColMem
import Definitions.hex_b5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineMemLatVIff
import Definitions.hex_61.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJacFramePairing
import Definitions.hex_b8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumPrStar
import Definitions.hex_fe.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BeszPairings
import Definitions.hex_ff.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselCharacterLocalElementEqSimpleEntrySum
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointWeilCharConductorOneOfUnits
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsNormalFr
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_ad.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalComponentMeasureScalar
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_04.hex_ef.Thm_Formalism_L2_DIV_DivTied3_ofSplit
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_4f.Thm_GlobalTheory_JacFramePair_isJacFrame_pairing
import Theorems.hex_14.hex_ad.Thm_GlobalTheory_MonoSplit_xi_unit
import Theorems.hex_16.hex_0e.Thm_GlobalTheory_SplitLine_line_mem_latV_iff
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.AdaptSplit
open GlobalTheory.FinPl (latV MonoAt PrimAt ColsAt idAt intAt colMul Lat SplitPt)
open GlobalTheory.FinPl.FrameLat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (q : SplitPt D k)
namespace GlobalTheory.Fam.AdaptSplit
theorem _root_.solution (hU : q.UnitAA) {ρ : ℕ} (J : JacLev D ρ) {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} {s hh : k}
    (hs : valuation k s = 1) (hz : valuation k hh = 1) {F₀ : Frame k J.W₀.rank n} {F : Frame k J.W.rank (n ⊕ Fin c)}
    (hF : (ofSplit q).IsJacFrame J s hh F₀ F) {L : Lat J.W} (hL : IsSelfDualC J.W L) (h : IntIn q J.W F L) (i : Fin ρ)
    (a : AE D) (ha : a ∈ idAt D (· = q.v)) : colMul J.d.jX i a ∈ latV J.W L (· = q.v) ↔ a ∈ intAt D (· = q.v) := by
  obtain ⟨b, m, hb, hA, hB, hC⟩ := GlobalTheory.JacFramePair.isJacFrame_pairing D k (ofSplit q) ρ J s hh n c F₀ F hF hs hz
    (GlobalTheory.MonoSplit.xi_unit q hU) i
  exact GlobalTheory.SplitLine.line_mem_latV_iff D k q J.W L _ F _ b m hL h hb hA hB hC a ha
end GlobalTheory.Fam.AdaptSplit
