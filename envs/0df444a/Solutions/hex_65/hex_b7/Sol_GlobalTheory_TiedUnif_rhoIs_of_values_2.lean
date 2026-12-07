-- Prove2me | solution 2 for GlobalTheory.TiedUnif.rhoIs_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:18.348235+00:00
-- url     : https://prove2.me/submissions/e3084e0e-9ee8-40ec-94d5-65193574a99c

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_ab.hex_5a.Thm_GlobalTheory_TiedUnif_rhoIs_of_form
import Theorems.hex_55.hex_aa.Thm_GlobalTheory_TiedUnif_jK_apply
import Theorems.hex_e1.hex_5e.Thm_GlobalTheory_TiedUnif_exists_lift_actW
import Theorems.hex_dd.hex_7b.Thm_GlobalTheory_TiedUnif_equiv_of_values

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
variable {O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)}
namespace GlobalTheory.TiedUnif
theorem _root_.solution (t : FWTie T R κ v₀) (he : R.models_HW) (hw : R.models_gW) (hr : RhoGeo t O) {i : Fin D.R.m}
    {σ : D.what₂.LL →+* ℂ} (hn : ¬ Subsingleton (R.HW i σ).H) {v : (R.MW i σ).Vec} (hv : IsUnitV v)
    {φ : T.R ((i : ℕ) + 1) → GA D (Wc D i) → ℂ} (hφ : ∀ f : Cu T κ i, evAt R i σ v (t.jK i σ f) = φ f)
    (hq : ∀ g k, IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) k →
      ∀ f ∈ T.cuspA ((i : ℕ) + 1) (wtA (κ i)) (κ i).n,
        actLev T.Q.c (O i).lev2 g f ∈ T.cuspA ((i : ℕ) + 1) (wtA (κ i)) (κ i).n ∧
        ∀ h, φ (actLev T.Q.c (O i).lev2 g f) h = σ (((R.FW i).chi g : D.what₂.LLˣ) : D.what₂.LL) * φ f (h * k)) :
    RhoIs σ ((R.FW i).j σ) (R.HW i σ).e (actW R i σ) (R.FW i).chi (R.FW i).ρ := by
  have hk : ActKeeps (κ := κ) O i := fun g f hf => by
    obtain ⟨k, hk, -⟩ := exists_lift_actW he hw hn g
    exact (hq g k hk f hf).1
  refine rhoIs_of_form (C := Cu T κ i) (R.FW i) (t.ks i) (t.e i) σ (R.HW i σ).e (actW R i σ) (R.FW i).chi (R.FW i).ρ
    fun g f => ?_
  obtain ⟨k, hk1, hk2⟩ := exists_lift_actW he hw hn g
  have h0 := (hr i).1 hk g f
  refine h0.elim fun hf h1 => ?_
  have h5 := fun h => ((congrFun (hφ ⟨_, hf⟩) h).trans ((hq g k hk1 f f.2).2 h)).trans
    (congrArg (σ (((R.FW i).chi g : D.what₂.LLˣ) : D.what₂.LL) * ·) (congrFun (hφ f) (h * k)).symm)
  have h6 := equiv_of_values he hw hv hk2 h5
  have h7 := (congrArg ((R.FW i).j σ) h1.symm).trans (jK_apply t i σ ⟨_, hf⟩).symm
  have h8 := (congrArg (R.HW i σ).e h7).trans h6
  rw [jK_apply] at h8
  exact h8
end GlobalTheory.TiedUnif
