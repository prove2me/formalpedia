-- Prove2me | solution 1 for CrystallineSemistableComparison.IterG.iter_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:14:42.164817+00:00
-- url     : https://prove2.me/submissions/092fa8bc-f70a-4701-b68c-b13941153e8d

import Mathlib
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_de.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_OmMorPullIndep
import Theorems.hex_84.hex_5c.Thm_CrystallineSemistableComparison_IterG_omMor_pull_indep
import Theorems.hex_ca.hex_38.Thm_CrystallineSemistableComparison_IterG_pull_id
import Theorems.hex_b2.hex_31.Thm_CrystallineSemistableComparison_cr_pull_eq
import Theorems.hex_b5.hex_6c.Thm_CrystallineSemistableComparison_pt_id
import Theorems.hex_ab.hex_ea.Thm_CrystallineSemistableComparison_pull_pull
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.IterG
variable {O : Type} [CommRing O] {F : B.Fn O} {b : Base} {ht : b.t = 1} {κ : O →+* b.R ⧸ b.I}
namespace CrystallineSemistableComparison.IterG
theorem _root_.solution {Λ : Type} [CommRing Λ] (c : Λ →+* b.R) {φb : b.R →+* b.R} (dφ : IsDPMorphism b.γ b.γ φb)
    (P : F.ptK κ ⟶ F.ptK κ) (str : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ).obj B₀) (r : b.R),
      (P.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (φb r)))
    {σ₀ : Λ →+* Λ} (hc : ∀ a, φb (c a) = c (σ₀ a)) (j N : ℕ) (x : CH.H (B.OM (F.cr b ht κ) c) j) :
    (⇑((mor1 ht c dφ P str hc).pull j))^[N] x =
      (morN ht c dφ P str hc N).pull j x := by
  induction N generalizing x with
  | zero =>
    have h0 : ∀ a, (φb ^ 0) (c a) = c (RingHom.id Λ a) := fun _ => rfl
    refine Eq.symm ((omMor_pull_indep _ _ (RingHom.id _) _ h0 j x).trans ?_)
    refine (cr_pull_eq (B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (φb ^ 0) rfl (dpPow dφ 0) (PtN P 0)
        (strN P str 0)) (RingHom.id _) h0) (CH.Mor.id _)
      (fun T => crHom (RingHom.id _) (fun _ => rfl) (DPMorphism.id _).isDPMorphism fun h => pt_id _ h _)
      (fun _ _ => rfl) (fun _ _ => rfl) j x).trans ?_
    exact pull_id _ j x
  | succ N ih =>
    rw [Function.iterate_succ_apply, ih]
    have : RingHomCompTriple σ₀ (σ₀ ^ N) (σ₀ ^ (N + 1)) := ⟨by rw [pow_succ, RingHom.mul_def]⟩
    refine (pull_pull (σ₀ ^ (N + 1)) (mor1 ht c dφ P str hc) (morN ht c dφ P str hc N) j x).trans ?_
    exact cr_pull_eq ((mor1 ht c dφ P str hc).comp (σ'' := σ₀ ^ (N + 1)) (morN ht c dφ P str hc N))
      (morN ht c dφ P str hc (N + 1))
      (fun T => crHom (RingHom.id _) (fun r => congrArg T.i (by rw [pow_succ, RingHom.mul_def, RingHom.comp_apply]))
        (DPMorphism.id _).isDPMorphism fun h => pt_id _ h _)
      (fun _ _ => rfl) (fun _ _ => rfl) j x
end CrystallineSemistableComparison.IterG
