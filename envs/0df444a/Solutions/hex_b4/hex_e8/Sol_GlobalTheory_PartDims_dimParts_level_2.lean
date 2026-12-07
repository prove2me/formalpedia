-- Prove2me | solution 2 for GlobalTheory.PartDims.dimParts_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:34:11.814137+00:00
-- url     : https://prove2.me/submissions/4c6c6bf1-122a-400c-a288-f707fe79e1a3

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameterStatement
import Definitions.hex_51.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquivStatement
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemOfCoeffRealStatement
import Definitions.hex_8b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPolynomialDegreeLeRankStatement
import Definitions.hex_0a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPolynomialCoefficientsEqStatement
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormsEqKilledByGroupAlgebraStatement
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeHeckeKilledCorrespondMatchingIsoStatement
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevelsStatement
import Definitions.hex_2f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugateStatement
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqualStatement
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrameStatement
import Definitions.hex_30.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometryStatement
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicIsometryMatchingFramesStatement
import Definitions.hex_5d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMulRight
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Theorems.hex_53.hex_a6.Thm_GlobalTheory_PartDims_finrank_twSub
import Theorems.hex_2c.hex_27.Thm_GlobalTheory_PartDims_finrank_comap
import Theorems.hex_de.hex_aa.Thm_GlobalTheory_PartDims_goodPart_le_flag
import Theorems.hex_ff.hex_ff.Thm_GlobalTheory_PartDims_finrank_parts
import Theorems.hex_db.hex_92.Thm_GlobalTheory_PartDims_range_w0C
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.PartDims
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) {s : ℕ} (hs : A.fam.Ok s) (h : R.Char F) (hX : GoodStable A.X)
    (hL : R.LLevelW F) (hD : CuspDecomp D) (hM : MultEq R) (b : Bool) : (R.toCx F).DimParts b := by
  intro i p
  have hW : R.Wat i (sg0 D A) (R.levL F b (sg0 D A)) ≤ R.Wat i (sg0 D A) R.triv :=
    goodPart_le_flag (L := R.datWp i R.triv) R.θ _ rfl rfl _ _
  have hE : R.EEat (R.levR F b) ≤ R.EEat R.triv := goodPart_le_flag (L := R.dat0 R.triv) R.θ _ rfl rfl _ _
  have e1 : (R.toCx F).Wp i p ⊓ LinearMap.range ((R.toCx F).w0C b i) = Tw.sub (twAt D.what₂.embLL A.v0)
      ((R.Wat i (sg0 D A) (R.levL F b (sg0 D A)) ⊓
        hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q
          (RealDat.polW (A := A) p.1)).comap (R.HW i (sg0 D A)).e) := by
    rw [range_w0C, hL b i (sg0 D A)]
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hW hx.1, hx.2⟩, hx.1⟩⟩
  have e2 : (R.toCx F).EEp p ⊓ (R.toCx F).EEl b = Tw.sub (twAt D.what₂.embLL A.v0)
      ((R.EEat (R.levR F b) ⊓
        hPart (R.MY 0) (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polE (A := A) p.1)).comap R.HE.e) := by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1⟩, fun hx => ⟨hx.2, hx.1⟩⟩
  rw [e1, e2]
  exact (finrank_twSub (E := (R.HW i (sg0 D A)).H) _ _).trans
    ((finrank_comap (h.models.HW i (sg0 D A)) (inf_le_left.trans (hW.trans inf_le_left))).1.trans
      ((finrank_parts hs h hX hD hM b i p).trans
        ((finrank_comap h.models.HE (inf_le_left.trans hE)).1.symm.trans (finrank_twSub (E := R.HE.H) _ _).symm)))
end GlobalTheory.PartDims
