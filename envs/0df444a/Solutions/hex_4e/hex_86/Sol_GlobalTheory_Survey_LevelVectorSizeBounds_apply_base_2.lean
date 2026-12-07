-- Prove2me | solution 2 for GlobalTheory.Survey.LevelVectorSizeBounds.apply_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:35:00.763512+00:00
-- url     : https://prove2.me/submissions/7e2b5c9d-035e-4fb9-8a1b-4916a16323e7

import Mathlib
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LiftFormsMainTerm
import Definitions.hex_91.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LevelVectorSizeBounds
import Theorems.hex_29.hex_ad.Thm_GlobalTheory_Survey_LevelVectorSizeBounds_isConjChars_base
import Theorems.hex_1d.hex_3f.Thm_GlobalTheory_Survey_LevelVectorSizeBounds_isLocal_triv
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_Survey_LevelVectorSizeBounds_isLevelVec_base
import Theorems.hex_d0.hex_5d.Thm_GlobalTheory_Survey_LevelVectorSizeBounds_chr_base
import Theorems.hex_db.hex_21.Thm_GlobalTheory_Survey_LevelVectorSizeBounds_delta_base
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c9.hex_83.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LiftFormsMainTerm_isONBasis_onb
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistedLevelValues_isEmbOverK_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.LevelVectorSizeBounds
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.Survey.LevelVectorSizeBounds
theorem _root_.solution {F : Face D A} (hA : AdelicLiftScalar R F) (h : R.Char F) (i : Fin D.R.m) (b : ℝ) (hb : Sizes D i b) (t : T)
    (ht : PrimeToHost R t) :
    ∃ th, IsLift R i (sg0 D A) (R.ωP i t) (R.ptP i t) (R.cV i) (R.ioP i) (R.νV i t) (R.fdV i t) (R.HV i t) th ∧
      ∀ ev, typePart R i (sg0 D A) t R.triv ev ≠ ⊥ →
        ∃ l : ℝ, 0 < l ∧ (∀ x ∈ typePart R i (sg0 D A) t R.triv ev, th (adjLev R.triv th x) = (l : ℂ) • x) ∧
          mainTerm D i (sg0 D A) - 8 * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Lp D b ≤ Real.log l := by
  have hσ : IsEmbOverK D (sg0 D A) (RingEquiv.refl ℂ) := by
    rw [show sg0 D A = D.what₂.embLL from sgAt_mk _ R.hv0]; exact isEmbOverK_base
  have key := hA h i b hb t ht _ _ hσ R.triv (isLocal_triv R) _ _ _ (isConjChars_base R h i t) (R.ωP i t) (h.thP.ωP i t)
    (onb (R.MW i (sg0 D A))) (fun ρ => GlobalTheory.IndefiniteRowSideFullHecke.LiftFormsMainTerm.isONBasis_onb _ ρ _ (h.models.order i ρ)) _ _ (isLevelVec_base R h i t)
    (h.thP.pt_theta i t) (R.cV i) (h.models.cV i) (R.ioP i) (by rw [delta_base R]; exact h.thP.ioP i t)
    (R.νV i t) (R.fdV i t) (h.models.νV i t) _ (R.B.L i t).pres.y (R.B.L i t).pres.reps (R.HV i t)
    (by rw [chr_base R h]; exact h.models.HV i t)
  obtain ⟨⟨th, hth⟩, h2⟩ := key
  exact ⟨th, hth, h2 th hth⟩
end GlobalTheory.Survey.LevelVectorSizeBounds
