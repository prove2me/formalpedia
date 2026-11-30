-- Prove2me | solution 1 for GlobalTheory.Reg.UnitBall.jz_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:30:39.945578+00:00
-- url     : https://prove2.me/submissions/291028e7-4720-4bc1-9b1f-df2f46a9618a

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.UnitBall
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {y : PtsG G la → E.Pt' la} (hs : ∀ ζ, SecPt ζ (y ζ))
variable {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀)
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω) (jz : Ω →+* h.T.Fr)
  (h2 : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), gF (X.inc u F) = 0 → h.ev (emb (xplus X E hM) la G.N (X.inc u F)) = 0)
  (h3 : ∀ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u), jz (gF (X.inc u F)) * h.ev (emb (xplus X E hM) la G.N (X.inc u F')) =
    jz (gF (X.inc u F')) * h.ev (emb (xplus X E hM) la G.N (X.inc u F)))
include h2 h3
namespace GlobalTheory.Reg.UnitBall
theorem _root_.solution {u : WeightFamilies.Wt D j} (F F' : B.Cusp j u) (hF' : h.ev (emb (xplus X E hM) la G.N (X.inc u F')) ≠ 0) :
    jz (gF (X.inc u F) / gF (X.inc u F')) =
      h.ev (emb (xplus X E hM) la G.N (X.inc u F)) / h.ev (emb (xplus X E hM) la G.N (X.inc u F')) := by
  have h0 : jz (gF (X.inc u F')) ≠ 0 := (map_ne_zero jz).2 fun e => hF' (h2 u F' e)
  rw [map_div₀, div_eq_div_iff h0 hF', h3, mul_comm]
end GlobalTheory.Reg.UnitBall
