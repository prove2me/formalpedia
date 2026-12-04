-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelKill.cone_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:21:21.339468+00:00
-- url     : https://prove2.me/submissions/43796ac9-2c63-4274-9bcf-a2bfbe993e5e

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R} {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RelKill
theorem _root_.solution (hCK : ConeKill) (hCD : CovDesc) (P : CH.Pairing F₁ F₂ F₃) (U : ι → ObjectProperty C)
    (hU : ∀ α, Cosieve (U α)) {Q : ObjectProperty C} (hQ : Cosieve Q) (a : ℕ)
    (h1 : (covSy F₂ U hQ).One a) (h2 : (covSy F₃ U hQ).One (a + 1))
    (r : CH.Cn F₁ 2) (hr : CH.d F₁ 2 r = 0) (β : ∀ α, CH.Cn ((U α).ι ⋙ F₁) 1)
    (hβ : ∀ α, CH.d _ 1 (β α) = (CH.Mor.restrict F₁ (U α).ι).pullC 2 r)
    (lam : ∀ (α : ι) (S : Finset ι), α ∈ S →
      (((covSy F₂ U hQ).K S).H a →ₗ[R] ((covSy F₃ U hQ).K S).H (a + 1)))
    (lam_nat : ∀ α {S T : Finset ι} (h : S ⊆ T) hS x, lam α T (h hS) (((covSy F₂ U hQ).res h).mapH a x) =
      ((covSy F₃ U hQ).res h).mapH _ (lam α S hS x))
    (lam_diff : ∀ α α' S hS hS' x hx hz,
      ((covSy F₃ U hQ).K S).cls (etaS P U hQ β α S hS a x - etaS P U hQ β α' S hS' a x) hz =
        lam α S hS (((covSy F₂ U hQ).K S).cls x hx) - lam α' S hS' (((covSy F₂ U hQ).K S).cls x hx))
    (n : ℕ) (x : ((covSy F₂ U hQ).K ∅).X n) (hx : ((covSy F₂ U hQ).K ∅).d n x = 0) :
    rhoS P U hQ r ∅ n x ∈ ((covSy F₃ U hQ).K ∅).B (n + 2) := by
  refine hCK R ι (covSy F₂ U hQ) (covSy F₃ U hQ) a (hCD R ι C F₂ U Q hQ hU) (hCD R ι C F₃ U Q hQ hU) h1 h2
    (rhoS P U hQ r) (etaS P U hQ β) ?_ ?_ ?_ ?_ lam lam_nat lam_diff n x hx
  · intro S n x
    refine Subtype.ext ?_
    change CH.d _ (n + 2) ((pairU P (capU U S)).cupC _ _ x.1) = (pairU P (capU U S)).cupC _ _ (CH.d _ n x.1)
    rw [CrystallineSemistableComparison.P.leibniz, CH.Mor.d_pullC, hr]
    simp
  · intro S T h n x
    rfl
  · intro α S T h hS n x
    rfl
  · intro α S hS n x
    refine Subtype.ext ?_
    change CH.d _ (n + 1) ((pairU P (capU U S)).cupC _ _ x.1) + (pairU P (capU U S)).cupC _ _ (CH.d _ n x.1) =
      (pairU P (capU U S)).cupC _ _ x.1
    rw [CrystallineSemistableComparison.P.leibniz, CH.Mor.d_pullC, hβ]
    simp
    rfl
end GlobalTheory.CompanionTheory.RelKill
