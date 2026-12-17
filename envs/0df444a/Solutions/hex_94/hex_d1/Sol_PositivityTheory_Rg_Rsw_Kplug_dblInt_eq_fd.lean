-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.Kplug.dblInt_eq_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:25:37.265246+00:00
-- url     : https://prove2.me/submissions/6394abd1-3465-4fd5-b15f-ec89bd285aae

import Definitions.hex_08.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_ContinuousInvariantCoefficients
import Definitions.hex_1c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteUnitaryQuotientCompactFundamentalDomainStatement
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartMemRationalIffStatement
import Definitions.hex_7e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsHeckeCharRestrictionEtaInvStatement
import Definitions.hex_9c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKillingImpliesVanishing
import Definitions.hex_b5.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_ThetaContinuation
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_a3.hex_1f.Thm_Formalism_L2_Th1_F_TaylorSigmaUniqueness_dblInt_eq
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_a6.hex_5c.Thm_GlobalTheory_Eis_DblConv_dblInt_eq
import Theorems.hex_d9.hex_8d.Thm_GlobalTheory_Eis_continuous_dblIntegrand
import Theorems.hex_ef.hex_bc.Thm_GlobalTheory_Eis_dblConv_iff
import Theorems.hex_f8.hex_47.Thm_GlobalTheory_Eis_leftInv_dblIntegrand
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Eis
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Kplug
namespace PositivityTheory.Rg.Rsw.Kplug
theorem _root_.solution {D : D7} (A : HSp D) {μ : (AE D)ˣ →* Circle} (hμ : IsHeckeChar D μ) (m : Measure (GA D A))
    [m.IsHaarMeasure] {E : GA D (dblSp A) → ℂ} {f₁ f₂ : GA D A → ℂ} (hE : Continuous E)
    (hEi : LeftInv (GQ (dblSp A)) E) (h₁ : Continuous f₁) (h₁i : LeftInv (GQ A) f₁) (h₂ : Continuous f₂)
    (h₂i : LeftInv (GQ A) f₂) {X K : Set (GA D A)} (hX : IsFundamentalDomain (GQ A) X m) (hK : IsCompact K)
    (hXK : X ⊆ K) :
    dblInt A μ m E f₁ f₂ = ∫ g in X ×ˢ X, dblIntegrand A μ E f₁ f₂ g ∂m.prod m := by
  have hi := leftInv_dblIntegrand hμ hEi h₁i h₂i
  have hc := continuous_dblIntegrand hμ hE h₁ h₂
  have hint : IntegrableOn (dblIntegrand A μ E f₁ f₂) (X ×ˢ X) (m.prod m) :=
    (hc.continuousOn.integrableOn_compact (hK.prod hK)).mono_set (Set.prod_mono hXK hXK)
  exact (((dblConv_iff hi hc.measurable hX).2 hint).dblInt_eq hX).2
end PositivityTheory.Rg.Rsw.Kplug
