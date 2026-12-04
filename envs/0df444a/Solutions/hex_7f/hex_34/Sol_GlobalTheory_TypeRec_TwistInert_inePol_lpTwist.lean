-- Prove2me | solution 1 for GlobalTheory.TypeRec.TwistInert.inePol_lpTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:12:03.469571+00:00
-- url     : https://prove2.me/submissions/facb42da-f2ae-4695-a60c-932111959f7a

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSplitPlace
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceEqSumLocalTracesAbovePrime
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffTendsto
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.TypeRec GlobalTheory.TypeRec.TwistInert
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Filter Topology ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
namespace GlobalTheory.TypeRec.TwistInert
theorem _root_.solution {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
    (y : GlobalTheory.WeilDeligne.WD h) (ξ : GlobalTheory.WeilDeligne.Weil h →* ℂˣ) (hξ : GlobalTheory.WeilDeligne.IsSmooth ξ)
    {σ : G E Ω} (hσ : σ ∈ Ine A) (h1 : ξ (GlobalTheory.WeilDeligne.ineIncl h ⟨σ, hσ⟩) = 1) :
    (y.lpTwist ξ hξ).inePol σ = y.inePol σ := by
  rw [GlobalTheory.WeilDeligne.WD.inePol_of_mem_Ine _ hσ, GlobalTheory.WeilDeligne.WD.inePol_of_mem_Ine _ hσ]
  obtain ⟨m, b, rfl⟩ := y.exists_rep
  rw [GlobalTheory.WeilDeligne.WD.lpTwist_mk, GlobalTheory.WeilDeligne.WD.charPol_mk, GlobalTheory.WeilDeligne.WD.charPol_mk]
  congr 1
  show ((ξ (GlobalTheory.WeilDeligne.ineIncl h ⟨σ, hσ⟩) : ℂˣ) : ℂ) • b.ρ (GlobalTheory.WeilDeligne.ineIncl h ⟨σ, hσ⟩) = _
  rw [h1, Units.val_one, one_smul]
end GlobalTheory.TypeRec.TwistInert
