-- Prove2me | solution 1 for GlobalTheory.ShortSpanCompare.valueLaw_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:12:40.8705+00:00
-- url     : https://prove2.me/submissions/2aa35a67-37c1-412e-a0ea-05a694f43cea

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_36.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_StandardFourierShortSpan
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Theorems.hex_75.hex_d6.Thm_GlobalTheory_ShortSpanCompare_translateFamily_iff
import Theorems.hex_e0.hex_67.Thm_GlobalTheory_ShortSpanCompare_comb_eq
import Theorems.hex_78.hex_13.Thm_GlobalTheory_ShortSpanCompare_rule_triv_iff
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_8c.hex_13.Thm_GlobalTheory_Frames_frMapUniq_refl
import Theorems.hex_20.hex_e0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RamifiedCoverPairIsomorphism_IsShortRule_unique
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9d.hex_3c.Thm_GlobalTheory_T_chartCoverF_of_sectionBaseChange
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique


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
open GlobalTheory GlobalTheory.ShortSpanCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient GlobalTheory.IndefiniteRowSideFullHecke.StandardFourierShortSpan
open GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation hiding zetaM
open GlobalTheory.IndefiniteRowSideFullHecke.RamifiedCoverPairIsomorphism hiding IsShortRule shortGen ShortInCusp
open GlobalTheory.GenusLatCompare GlobalTheory.LevelCoverCompare GlobalTheory.ShortDatumEq GlobalTheory.ShortValueCompare GlobalTheory.TransferCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c) (nab : NabV Xo c)
variable {Xo c nab}
namespace GlobalTheory.ShortSpanCompare
theorem _root_.solution (h : ValuesWellDefined Xo c nab) {n N : ℕ} {β : c.F} {a : (E →+* ℂ) × ℕ → ℕ}
    {P : MvPolynomial (LtN Dw n) c.F} (hN : (Lat.std E n).Admissible l.M N) (hβ : β ≠ 0) (hP : P ∈ harmA c a n)
    (κ : c.F) (x0 : Fin n → Dw.La) :
    ValueLaw Xo c nab N β κ x0 P ↔ RuleLaw Xo c nab N β κ (-cls l x0) a P := by
  have hT := fun x => (h n a P hP x).1
  have hS := (h n a P hP x0).2 N β hN hβ
  constructor
  · intro H
    refine ⟨⟨fun q p y => ((hT fun b => levRep (q b)).1 p.R y).exists.choose, (translateFamily_iff P _).2
      fun q p y => ((hT fun b => levRep (q b)).1 p.R y).exists.choose_spec⟩, fun W hW f => ?_⟩
    rw [translateFamily_iff] at hW
    rw [rule_triv_iff hN hβ hP]
    constructor
    · intro hf
      funext p y
      exact (H p.R y _ _ (hf p y p.R (AlgHom.id _ _) y (GlobalTheory.Frames.frMapUniq_refl y)) fun q => hW q p y).trans
        (comb_eq κ x0 W p y (AlgHom.id _ _) (AlgHom.id _ _) _ fun _ => rfl).symm
    · rintro rfl p y S _ _ φ z hz
      obtain ⟨v, hv, -⟩ := hS.1 S z
      have e := H S z v _ hv fun q => (hT _).2 _ _ φ y z hz _ (hW q p y)
      rwa [e.trans (comb_eq κ x0 W p y φ (AlgHom.id _ _) _ fun _ => rfl).symm] at hv
  · rintro ⟨⟨W, hW⟩, H⟩ S _ _ y v w hv hw
    have hf := (rule_triv_iff hN hβ hP x0 _).1 ((H W hW _).2 rfl)
    rw [translateFamily_iff] at hW
    refine Module.eq_of_localization_maximal (fun m _ => Localization.AtPrime m)
      (fun m _ => Algebra.linearMap S _) _ _ fun m _ => ?_
    obtain ⟨A, u, χ, -, -, -, ⟨z, hz, hu⟩, -⟩ :=
      GlobalTheory.T.chartCoverF_of_sectionBaseChange GlobalTheory.abelianSchemeLaws_all.1.secBaseChange E _ Dw l Xo c S y y rfl m
    exact ((hS.1 _ z).unique (hS.2 _ _ _ y z hz v hv) (hf A u _ χ z hu)).trans (comb_eq κ x0 W A u χ (locM c.F m) w
      fun q => ((hT _).1 _ z).unique ((hT _).2 _ _ _ u z hu _ (hW q A u)) ((hT _).2 _ _ _ y z hz _ (hw q)))
end GlobalTheory.ShortSpanCompare
