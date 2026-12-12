-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.lat_act_of_model_rf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:15:48.127687+00:00
-- url     : https://prove2.me/submissions/63daae3e-1fa9-4081-b900-d09d42b0443a

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_f1.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEigenOpDiscr
import Definitions.hex_76.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameNonarchimedeanStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_97.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagHeight
import Definitions.hex_01.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationLatticeBasis
import Definitions.hex_d4.hex_65.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RootOriginFrameComparison
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_41.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_isTanAt_iff
import Theorems.hex_da.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieEx_isTanAt_iff
import Theorems.hex_a6.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieExact_isTanAt_iff
import Theorems.hex_01.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_extends_iff
import Theorems.hex_b9.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_lat_iff
import Theorems.hex_09.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_iff
import Theorems.hex_ff.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_TorusLie_isTanAt_iff
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c4.hex_8f.Thm_GlobalTheory_ModelCompare_extends_iff
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_81.hex_ad.Thm_GlobalTheory_SS_Translates_extends_iff
import Theorems.hex_5a.hex_11.Thm_GlobalTheory_SiegelDescent_one_comp
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_81.hex_22.Thm_PositivityTheory_Xgn_QuotientUniformizationConjugate_one_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {SS : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
theorem _root_.solution (𝔐 : HodgeCpt Y SS y) (q : Cpt 𝔐.ξ) (x : 𝓞 E) (e : 𝔐.Li) (he : e ∈ 𝔐.M.lat q) :
    𝔐.ρ x e ∈ 𝔐.M.lat q := by
  have := 𝔐.t.act.hom x
  rw [GlobalTheory.CompanionTheory.Ar.LieModel.mem_lat_iff] at he ⊢
  obtain ⟨v, hv⟩ := he
  obtain ⟨ht, hpt⟩ := (GlobalTheory.CompanionTheory.Ar.LieModel.extends_iff _ _ _ _).mp hv
  refine ⟨v ≫ 𝔐.t.act.act x, (GlobalTheory.CompanionTheory.Ar.LieModel.extends_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · rw [GlobalTheory.CompanionTheory.Ar.LieTangent.isTanAt_iff] at ht ⊢
    rw [← Category.assoc, ht, CategoryTheory.MonObj.one_comp]
  · rw [𝔐.act x e, hpt, Category.assoc]
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
