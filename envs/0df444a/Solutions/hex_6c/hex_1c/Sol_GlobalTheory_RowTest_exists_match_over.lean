-- Prove2me | solution 1 for GlobalTheory.RowTest.exists_match_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:30:52.450476+00:00
-- url     : https://prove2.me/submissions/39d94bab-a3ca-41b1-aaf8-59df7d3699f7

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_db.hex_0a.Thm_GlobalTheory_ChiGrid_colY_lt
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_ChiGrid_colY_m
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_07.hex_10.Thm_GlobalTheory_FunObj_nonempty_realMatch
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual rowForm Cols)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks}
variable (ch : Choice R)
namespace GlobalTheory.RowTest
theorem _root_.solution (hL : R.toLevCh.Is A.μ0) (hch : R.IsChain) {sc : Consts} {G : GridData R.toLevCh sc} {W : G.Weil}
    (hW : W.Over R) : ∃ rm : RealMatch W, rm.Over R := by
  obtain ⟨rm⟩ := nonempty_realMatch W hL
  have key : ∀ (Y Y' : LSp D) (s s') (S S' : HSp D) Λ Λ' s₀ s₀' (f : WO S S' → ℂ), Y = ⟨S, Λ⟩ → Y' = ⟨S', Λ'⟩ → HEq s s₀ → HEq s' s₀' →
      IsVacO R.ψ R.θ S S' s₀ s₀' (Λ : Set _) (Λ' : Set _) f →
      ∃ f', IsVacO W.ψ W.θ Y.sp Y'.sp s s' (Y.lat : Set _) (Y'.lat : Set _) f' ∧ HEq f' f := by
    rintro _ _ s s' S S' Λ Λ' s₀ s₀' f rfl rfl h1 h2 h
    obtain rfl := eq_of_heq h1
    obtain rfl := eq_of_heq h2
    exact ⟨f, hW.ψ ▸ hW.θ ▸ h, HEq.rfl⟩
  have top : ∀ k, k = D.R.m → columnBlock R.toLevCh k = ⟨D.sp.X', R.ΛX⟩ ∧ HEq (W.cart (.grid 0 k)) (cart R.MX) := by
    rintro _ rfl; exact ⟨colY_m _, hW.cartX⟩
  have H : ∀ i j, ∃ f : WO (G.V (.grid i j)) (G.V (.grid i (j + 1))) → ℂ,
      (∀ t, i ≤ D.R.m → j < D.R.m → W.IsVac (.mu t i j) f) ∧
      (i = 0 → j + 1 < D.R.m → HEq f (R.vac j)) ∧ (i = 0 → j + 1 = D.R.m → HEq f R.vacX) := fun i j => by
    rcases i with _ | i
    · rcases lt_trichotomy (j + 1) D.R.m with h | h | h
      · obtain ⟨f, h1, h2⟩ := key _ _ _ _ _ _ _ _ _ _ _ (colY_lt R.toLevCh (show j < D.R.m by omega)) (colY_lt R.toLevCh h)
          (hW.cartY j (by omega)) (hW.cartY _ h) (hch.vY A.μ0 j h).1
        exact ⟨f, fun _ _ _ => h1, fun _ _ => h2, fun _ _ => by omega⟩
      · obtain rfl : j = D.R.m - 1 := by omega
        obtain ⟨f, h1, h2⟩ := key _ _ _ _ _ _ _ _ _ _ _ (colY_lt R.toLevCh (show D.R.m - 1 < D.R.m by omega)) (top _ h).1
          (hW.cartY _ (by omega)) (top _ h).2 (hch.vX A.μ0).1
        exact ⟨f, fun _ _ _ => h1, fun _ _ => by omega, fun _ _ => h2⟩
      · exact ⟨0, fun _ _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
    · exact ⟨rm.vT _ j, fun t => rm.vT_is t _ j, fun h => by omega, fun h => by omega⟩
  choose vT h1 h2 h3 using H
  exact ⟨{ rm with vT := vT, vT_is := fun t i j => h1 i j t }, fun k => h2 0 k rfl, fun k => h3 0 k rfl⟩
end GlobalTheory.RowTest
