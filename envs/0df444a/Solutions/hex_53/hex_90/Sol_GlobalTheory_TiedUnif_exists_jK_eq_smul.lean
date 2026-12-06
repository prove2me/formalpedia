-- Prove2me | solution 1 for GlobalTheory.TiedUnif.exists_jK_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:48:27.514593+00:00
-- url     : https://prove2.me/submissions/16aa3572-58ea-4c13-863c-e3e40b5d4df8

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_3d.hex_f7.Thm_Formalism_IndefR_FWT_jTop_bar
import Theorems.hex_be.hex_0f.Thm_GlobalTheory_TiedUnif_evAt_jK
import Theorems.hex_bb.hex_0f.Thm_GlobalTheory_TiedUnif_exists_smul_of_eval_eq
import Theorems.hex_4c.hex_2e.Thm_GlobalTheory_TiedUnif_jEvAt_of_nontrivial
import Theorems.hex_5b.hex_3f.Thm_GlobalTheory_TiedUnif_jEvBarAt_of_nontrivial
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Module
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
section Gen
variable {K L : Type} [Field K] [Field L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C] {n : ℕ}
  {H : Type} [AddCommGroup H] [Module ℂ H] {X : Type} [AddCommGroup X] [Module ℂ X]
end Gen
end Formalism.IndefR.FWT
end
end
section
noncomputable section
open NumberField IsDedekindDomain Module
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Top
variable (T : CoreJ D)
variable [Algebra T.Q.c.F D.what₂.LL]
variable (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
end Top
end Formalism.IndefR.FWT
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
theorem solution (t : FWTie T R κ v₀) (he : R.models_HW) (hb : BarTie t) (hu : JUnif T R κ v₀) (i : Fin D.R.m)
    (σ : D.what₂.LL →+* ℂ) : ∃ s : ℂ, s ≠ 0 ∧ ∀ f, t.jK i σ f = s • jTop T R κ v₀ i σ f := by
  by_cases hn : Subsingleton (R.HW i σ).H
  · exact ⟨1, one_ne_zero, fun f => Subsingleton.elim _ _⟩
  by_cases hσ : GoodEmb T.Q.c (res T σ)
  · obtain ⟨hV, h⟩ := jEvAt_of_nontrivial hu hσ hn
    exact exists_smul_of_eval_eq (R.HW i σ) _ (he i σ).2.2 (t.hv₀ i σ).norm (t.hv₀ i σ).norm fun f =>
      (evAt_jK t hσ h f).trans (jTop_good T R κ v₀ hσ hV h f).symm
  · obtain ⟨hV, h⟩ := jEvBarAt_of_nontrivial hu hσ hn
    obtain ⟨v, hv, h1⟩ := (hb i σ hσ hV).1 h
    obtain ⟨v', hv', h2⟩ := jTop_bar T R κ v₀ hσ hV h
    exact exists_smul_of_eval_eq (R.HW i σ) _ (he i σ).2.2 hv hv' fun f => (h1 f).trans (h2 f).symm
