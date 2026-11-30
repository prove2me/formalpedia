-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.Av.isTight_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:14:44.735679+00:00
-- url     : https://prove2.me/submissions/4887f007-4ce3-4051-bdb5-ffaf9f5700a0

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_01.hex_98.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAugmentationTheoremStatement
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Theorems.hex_e6.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_linFun_iff
import Theorems.hex_27.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_afp_iff
import Theorems.hex_0a.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_augIdeal_iff
import Theorems.hex_7d.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_sqIdeal_iff
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_hasColen_tr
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
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.Av
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {X N : Type} [AddCommGroup X] [AddCommGroup N] (e : N ≃+ X)
variable {M : Submodule R (X → C)} {M' : Submodule R (N → C)}
namespace GlobalTheory.CompanionTheory.Ar.GR.Av
theorem _root_.solution [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N]
    (v : Valuation C NNReal) (h : ∀ f, f ∈ M ↔ f ∘ e ∈ M') (p : ℕ) (hT : IsTight v p M) :
    IsTight v p M' := by
  obtain ⟨cA, cN, cO, hA, hN, hO, h1, h2⟩ := hT
  have hcard : Fintype.card N = Fintype.card X := Fintype.card_congr e.toEquiv
  refine ⟨cA, cN, cO, ?_, hasColen_tr e v h hN, ?_, by rwa [hcard], by rwa [hcard]⟩
  · obtain ⟨m, c, ⟨f⟩, hx⟩ := hA
    exact ⟨m, c, ⟨(quotTr e (linFun_iff e p) (afp_iff e h p)).symm.trans f⟩, hx⟩
  · obtain ⟨m, c, ⟨f⟩, hx⟩ := hO
    exact ⟨m, c, ⟨(quotTr e (augIdeal_iff e h) (sqIdeal_iff e (augIdeal_iff e h))).symm.trans f⟩, hx⟩
end GlobalTheory.CompanionTheory.Ar.GR.Av
