-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Formal.IsoThick.fibre_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:08:53.799672+00:00
-- url     : https://prove2.me/submissions/de4e07d4-c200-419b-bc8b-b907d1dcd9b0

import Mathlib
import Definitions.hex_6d.hex_1e.Def_PositivityTheory_PublishedTheorems_TowerLemmas_FormalTowerLemmas_Imports
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_55.hex_5f.Def_PositivityTheory_PublishedTheorems_UnitKilling_UnitAnnihilation_UnitAnnihilators_ExistsUnitKillsOfIdempotent
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings
import Theorems.hex_4c.hex_46.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_over_pullback_fst
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Formal GlobalTheory.CompanionTheory.Formal.IsoThick
namespace GlobalTheory.CompanionTheory.Formal.IsoThick
theorem _root_.solution {R : Type} [CommRing R] (I : Ideal R)
    (X C : Over (Spec (CommRingCat.of R))) (p : C ⟶ X)
    (hiso : IsIso ((Over.pullback (thick R I 0)).map p).left) (c₁ c₂ : C.left)
    (h12 : p.left c₁ = p.left c₂) (hI : I ≤ (X.hom (p.left c₁)).asIdeal) : c₁ = c₂ := by
  have hsurj : Function.Surjective (Ideal.Quotient.mk (I ^ (0 + 1))) := Ideal.Quotient.mk_surjective
  haveI : IsClosedImmersion (thick R I 0) := IsClosedImmersion.spec_of_surjective _ hsurj
  obtain ⟨y, hy⟩ : ∃ y, thick R I 0 y = X.hom (p.left c₁) := by
    have : X.hom (p.left c₁) ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I ^ (0 + 1)))) := by
      rw [_root_.range_comap_of_surjective _ _ hsurj, Ideal.mk_ker]
      exact (PrimeSpectrum.mem_zeroLocus _ _).2 (by simpa using hI)
    exact this
  have hC : ∀ c, C.hom c = X.hom (p.left c) := fun c => by
    rw [← Over.w p]; rfl
  obtain ⟨z₁, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := C.hom) (g := thick R I 0)
    c₁ y (by rw [hC, hy])
  obtain ⟨z₂, hz₂, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := C.hom) (g := thick R I 0)
    c₂ y (by rw [hC, hy, h12])
  let P0 := ((Over.pullback (thick R I 0)).map p).left
  have hfst : ∀ z, pullback.fst X.hom (thick R I 0) (P0 z) =
      p.left (pullback.fst C.hom (thick R I 0) z) := fun z => by
    have := over_pullback_fst (thick R I 0) p
    exact congrArg (fun f => f z) this
  have hinj1 : Function.Injective (pullback.fst X.hom (thick R I 0)) :=
    (pullback.fst X.hom (thick R I 0)).isEmbedding.injective
  have hinj2 : Function.Injective P0 := P0.isEmbedding.injective
  have : z₁ = z₂ := hinj2 (hinj1 (by rw [hfst, hfst, hz₁, hz₂, h12]))
  rw [← hz₁, ← hz₂, this]
end GlobalTheory.CompanionTheory.Formal.IsoThick
