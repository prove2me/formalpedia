-- Prove2me | solution 1 for GlobalTheory.SecGlue.Red.isRed_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T20:37:26.603475+00:00
-- url     : https://prove2.me/submissions/c85cb3e4-15d4-4447-8955-8fbed6ff3325

import Mathlib
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombIn
import Definitions.hex_94.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapEqOfRed
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_SecGlue_Red_spMap_comp
import Theorems.hex_ba.hex_e1.Thm_GlobalTheory_SecGlue_Red_redPsi_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecGlue GlobalTheory.SecGlue.Red
variable {R R₀ : Type} [CommRing R] [CommRing R₀]
namespace GlobalTheory.SecGlue.Red
theorem _root_.solution (π : R →+* R₀) (hπ : Function.Surjective π) {Y : Scheme.{0}}
    (g₀ : Sp R₀ ⟶ Y) {S S' : Type} [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']
    (σ : S →+* S') (hσ : σ.comp (algebraMap R S) = algebraMap R S') {u : Sp S ⟶ Y}
    (hu : IsRed π hπ g₀ S u) : IsRed π hπ g₀ S' (spMap σ ≫ u) := by
  have hle : redI π S ≤ (redI π S').comap σ := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap, ← RingHom.comp_apply σ, hσ]
    exact Ideal.mem_map_of_mem _ hx
  have h1 : (Ideal.Quotient.mk (redI π S')).comp σ =
      (Ideal.quotientMap (redI π S') σ hle).comp (Ideal.Quotient.mk (redI π S)) :=
    (Ideal.quotientMap_comp_mk hle).symm
  have h2 : (Ideal.quotientMap (redI π S') σ hle).comp (redPsi π hπ S) = redPsi π hπ S' := by
    apply RingHom.ext; intro y; obtain ⟨x, rfl⟩ := hπ y
    rw [RingHom.comp_apply, ← RingHom.comp_apply (redPsi π hπ S), redPsi_comp,
      ← RingHom.comp_apply (redPsi π hπ S'), redPsi_comp, RingHom.comp_apply, RingHom.comp_apply,
      Ideal.quotientMap_mk, ← RingHom.comp_apply σ, hσ]
  unfold IsRed at *
  rw [← Category.assoc, ← spMap_comp, h1, spMap_comp, Category.assoc, hu, ← Category.assoc,
    ← spMap_comp, h2]
end GlobalTheory.SecGlue.Red
