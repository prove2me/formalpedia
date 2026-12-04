-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.locMod_o
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:34:08.111301+00:00
-- url     : https://prove2.me/submissions/9065fd7b-ce66-45c5-a8ac-c194dcbb5e74

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_6e.hex_86.Thm_GlobalTheory_CompanionTheory_NlZar_map_surj
import Theorems.hex_b2.hex_c5.Thm_GlobalTheory_CompanionTheory_NlZar_map_ker
import Theorems.hex_9d.hex_de.Thm_GlobalTheory_CompanionTheory_NlZar_unit_locO
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
variable {Q : ObjectProperty (Thick (nlFun γ p X q κ))} {hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), Q T → Q (locN T a)}
namespace GlobalTheory.CompanionTheory.NlZar
theorem _root_.solution (T' : Q.FullSubcategory) {m : ℕ} (f : Fin m → T'.obj.B) (hf : Ideal.span (Set.range f) = ⊤) :
    Nonempty (CrystallineSemistableComparison.B.LocMod (CH.modF (sP Q).A) T' (fun S => locO hl T' (∏ k ∈ S, f k))
      (fun S => locOHom hl T' (∏ k ∈ S, f k))) :=
  ⟨(modAct (sP Q).A).locMod T' f hf _ _ (fun S k hk => unit_locO T' f S k hk)
    (fun S y => by
      obtain ⟨n, x, -, e⟩ := map_surj (∏ k ∈ S, f k) (⊤ : Ideal T'.obj.B) y (by
        rw [Ideal.map_top]; trivial)
      exact ⟨n, x, e⟩)
    (fun S x hx => by
      let x' : T'.obj.B := x
      obtain ⟨n, hn⟩ := map_ker (∏ k ∈ S, f k) (⊥ : Ideal T'.obj.B) x' (by
        have h0 : algebraMap T'.obj.B (Localization.Away (∏ k ∈ S, f k)) x' = 0 := hx
        rw [h0]; exact Ideal.zero_mem _)
      have hz : (∏ k ∈ S, f k) ^ n * x' = 0 := (Ideal.mem_bot).1 hn
      exact ⟨n, hz⟩)⟩
end GlobalTheory.CompanionTheory.NlZar
