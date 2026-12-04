-- Prove2me | solution 1 for CrystallineSemistableComparison.IterG.gen_mu_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:54:10.660478+00:00
-- url     : https://prove2.me/submissions/ea1ebd49-f40d-43b6-8d21-352e374fc6fb

import Mathlib
import Definitions.hex_de.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_OmMorPullIndep
import Definitions.hex_4c.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_GenMuNu
import Theorems.hex_c5.hex_4a.Thm_CrystallineSemistableComparison_IterG_comp_eq
import Theorems.hex_8e.hex_48.Thm_CrystallineSemistableComparison_IterG_iter_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
variable {O : Type} [CommRing O] {F : B.Fn O} {b : Base} {ht : b.t = 1} {κ κ' : O →+* b.R ⧸ b.I}
namespace CrystallineSemistableComparison.IterG
theorem _root_.solution {Λ : Type} [CommRing Λ] (c : Λ →+* b.R) {φb : b.R →+* b.R} (dφ : IsDPMorphism b.γ b.γ φb)
    (P : F.ptK κ ⟶ F.ptK κ) (str : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ).obj B₀) (r : b.R),
      (P.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (φb r)))
    {σ₀ : Λ →+* Λ} (hc : ∀ a, φb (c a) = c (σ₀ a)) (N : ℕ) (d₁ : IsDPMorphism b.γ b.γ (RingHom.id b.R))
    (Pi : F.ptK κ ⟶ F.ptK κ') (si) (hi : ∀ a, RingHom.id b.R (c a) = c (RingHom.id Λ a)) (d₂ : IsDPMorphism b.γ b.γ (φb ^ N))
    (Po : F.ptK κ' ⟶ F.ptK κ) (so) (ho : ∀ a, (φb ^ N) (c a) = c ((σ₀ ^ N) a))
    (hpt : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ).obj B₀), (Po.app B₀ (Pi.app B₀ y)).1.2 = ((PtN P N).app B₀ y).1.2)
    (j : ℕ) (x : CH.H (B.OM (F.cr b ht κ) c) j) :
    (B.omMor (c := c) (c' := c) (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (RingHom.id b.R) rfl d₁ Pi si) (RingHom.id Λ) hi).pull j
      ((B.omMor (c := c) (c' := c) (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (φb ^ N) rfl d₂ Po so) (σ₀ ^ N) ho).pull j x) =
      (⇑((B.omMor (c := c) (c' := c) (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) φb rfl dφ P str) σ₀ hc).pull j))^[N] x := by
  have h1 := comp_eq (ht := ht) c Pi d₁ si hi d₂ Po so (PtN P N) (strN P str N) ho hpt j x
  have h2 := iter_pull (ht := ht) c dφ P str hc j N x
  exact h1.trans h2.symm
end CrystallineSemistableComparison.IterG
