-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.cov_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:46:02.625766+00:00
-- url     : https://prove2.me/submissions/f65aebd7-211c-4e02-b64f-9565d72c50ce

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_61.hex_f8.Thm_GlobalTheory_CompanionTheory_ChartBijOf_one_bij
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_2b.hex_f9.Thm_GlobalTheory_CompanionTheory_ChartBijOf_cast_res
import Theorems.hex_17.hex_07.Thm_GlobalTheory_CompanionTheory_ChartBijOf_comp_mapH
import Theorems.hex_bd.hex_4a.Thm_GlobalTheory_CompanionTheory_ChartBijOf_res_res
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_fe.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_ChartBijOf_cast_res__389d887086b6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {Q : ObjectProperty C} (hQ : Cosieve Q)
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (hL : OneLow) (hR : OneRes) {ι : Type} [DecidableEq ι] (U : ι → ObjectProperty C)
    (hD : (covSy F U hQ).Desc) (a : ℕ) (P : PM.{0} R ι) (hP : P.Ex)
    (Wp : Finset ι → ObjectProperty C) (hW : ∀ S, S.Nonempty → capU U S = Wp S)
    (V₀ : ObjectProperty C) (hV : capU U ∅ ≤ V₀) (hZ : ∀ n, Function.Bijective ((RC.res F hQ hV).mapH n))
    (hWV : ∀ S, S.Nonempty → Wp S ≤ V₀) (hWle : ∀ S T, S ⊆ T → S.Nonempty → T.Nonempty → Wp T ≤ Wp S)
    (hOne : ∀ S, S.Nonempty → ∀ j, j ≠ a → Subsingleton ((RC F (Wp S) hQ).H j))
    (E : ∀ S : Finset ι, S.Nonempty → (P.M S ≃ₗ[R] (RC F (Wp S) hQ).H a))
    (hE : ∀ (S T : Finset ι) (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) (y : P.M S),
      E T hT (P.res h y) = (RC.res F hQ (hWle S T h hS hT)).mapH a (E S hS y))
    (X : Cx.{1} R) (m : Cx.Hom X (RC F V₀ hQ) (RingHom.id R)) (hX : ∀ j, j ≠ a → Subsingleton (X.H j))
    (r : P.M ∅ ≃ₗ[R] X.H a)
    (hr : ∀ (S : Finset ι) (hS : S.Nonempty) (y : P.M ∅),
      (RC.res F hQ (hWV S hS)).mapH a (m.mapH a (r y)) = E S hS (P.res (Finset.empty_subset S) y)) (n : ℕ) :
    Function.Bijective (m.mapH n) := by
  have hO : (covSy F U hQ).One a := fun S hS j hj => by
    have := hOne S hS j hj
    exact (castH F hQ (hW S hS).symm j).toEquiv.subsingleton_congr.1 this
  have hb := one_bij hL hR (covSy F U hQ) a hD hO P hP
    (fun S hS => (E S hS).trans (castH F hQ (hW S hS).symm a))
    (fun S T h hS hT y => by
      change castH F hQ (hW T hT).symm a (E T hT (P.res h y)) = (RC.res F hQ _).mapH a (castH F hQ (hW S hS).symm a (E S hS y))
      rw [hE S T h hS hT y, cast_res F hQ (hW S hS).symm (hW T hT).symm (hWle S T h hS hT)])
    X (m.comp (RC.res F hQ hV)) hX r
    (fun S hS y => by
      change (RC.res F hQ _).mapH a ((m.comp (RC.res F hQ hV)).mapH a (r y)) = castH F hQ (hW S hS).symm a (E S hS (P.res _ y))
      rw [← hr S hS y, cast_res' F hQ (hW S hS).symm (hWV S hS) ((hW S hS).le.trans (hWV S hS)), comp_mapH, res_res F hQ hV _ ((hW S hS).le.trans (hWV S hS))]) n
  have hb' : Function.Bijective ((RC.res F hQ hV).mapH n ∘ m.mapH n) :=
    Eq.mp (congrArg Function.Bijective (funext fun x => comp_mapH m (RC.res F hQ hV) n x)) hb
  exact (Function.Bijective.of_comp_iff' (hZ n) _).1 hb'
end GlobalTheory.CompanionTheory.ChartBijOf
