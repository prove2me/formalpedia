-- Prove2me | solution 1 for GlobalTheory.ChainTw.StepScal.top_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:40:09.027542+00:00
-- url     : https://prove2.me/submissions/d6e07433-9027-44a9-a693-262203ca21cf

import Mathlib
import Definitions.hex_0e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepExactNS
import Definitions.hex_90.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointExistsUniqueOfPosDef
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_8b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainStepScalarsOfRealisation
import Theorems.hex_36.hex_52.Thm_GlobalTheory_ChainTw_StepScal_top_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_reached_succ
import Theorems.hex_64.hex_5b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_reached_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LiftRows (Given)
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars (EigSys rowPart badPl IsLValue IsIP IsUp topStep IsUpTop reached reached_zero reached_succ StepScalar TopScalar ScalarsWith Scalars)
open GlobalTheory GlobalTheory.ChainTw
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open GlobalTheory.ChainTw.StepScal
open GlobalTheory.ChainOnto
set_option maxHeartbeats 1600000
namespace GlobalTheory.ChainTw.StepScal
theorem _root_.solution (R : RealDat D A Ks) (hN : GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.NodeGap D) (hSoft : SoftQ D) (hQ : QOfVal D)
    (hLP : LPos D) (hLF : LFull D) (hSL : StepLam D) (h : RangeX R) (hRC : RChain R h) (hNX : NormX R h)
    (hRU : RUnif R h) (hRP : RowPar R) (hIP : IPDict R) :
    ∃ r : ℝ, 0 < r ∧ ∀ (t : T) (c : EigSys D), rowPart R (badPl R t) c ≠ ⊥ →
      ∀ B, GlobalTheory.LFun.IsSysParamD D (badPl R t) D.R.r c B →
        ∃ l, IsLValue R t B D.R.m l ∧ TopScalar R t c (r * l) := by
  have hk : D.R.m - 1 < D.R.m := by have := D.R.two_le_m; omega
  obtain ⟨δ, hδ, hNXt⟩ := hNX
  obtain ⟨K, φ, v, hKU⟩ := hRU.2
  have key := top_key R hN hSoft hQ hLP hLF hSL h hRC hRU hRP hIP δ hδ hNXt K φ v hKU
  by_cases hex : ∃ (t : T) (c : EigSys D), rowPart R (badPl R t) c ≠ ⊥ ∧ ∃ B, GlobalTheory.LFun.IsSysParamD D (badPl R t) D.R.r c B
  · obtain ⟨t₀, c₀, hc₀, B₀, hB₀⟩ := hex
    have hw := (hRC t₀).1
    obtain ⟨-, ⟨ipD, ip, hm⟩, -⟩ := hSoft _ _ hw (D.R.m - 1) hk.le _ ((hRC t₀).2.1 (D.R.m - 1) hk)
    obtain ⟨-, ⟨ipD', ip', hm'⟩, -⟩ := hSoft _ _ hw D.R.m le_rfl _ (hRC t₀).2.2.1
    obtain ⟨⟨w₀, -, hadj₀⟩, hrest⟩ := key ipD ipD' hm.pure hm'.pure t₀ c₀ hc₀ B₀ hB₀
    obtain ⟨-, -, ⟨q, hq0, hq⟩, -⟩ := hrest w₀ hadj₀
    refine ⟨q / δ, div_pos hq0 hδ, fun t c hc B hB => ?_⟩
    obtain ⟨l, hl, -, hS⟩ := (key ipD ipD' hm.pure hm'.pure t c hc B hB).2 w₀ hadj₀
    exact ⟨l, hl, hS q hq⟩
  · exact ⟨1, one_pos, fun t c hc B hB => absurd ⟨t, c, hc, B, hB⟩ hex⟩
end GlobalTheory.ChainTw.StepScal
