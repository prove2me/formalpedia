-- Prove2me | solution 2 for GlobalTheory.VB.nonempty_basis_of_localizedModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:00.775493+00:00
-- url     : https://prove2.me/submissions/c2cadb27-bfa8-4307-9e95-238a1c3cf009

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory GlobalTheory.VB
namespace GlobalTheory.VB
theorem _root_.solution {R M N ι : Type*} (B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module B N]
    [IsScalarTower R B N] (S : Submonoid R) [IsLocalization S B] (f : M →ₗ[R] N)
    [IsLocalizedModule S f] (b : Module.Basis ι (Localization S) (LocalizedModule S M)) :
    Nonempty (Module.Basis ι B N) := by
  let e : Localization S ≃ₐ[R] B := IsLocalization.algEquiv S _ _
  let : Module (Localization S) N := Module.compHom N e.toRingEquiv.toRingHom
  have hs (a : Localization S) (n : N) : a • n = e a • n := rfl
  have : IsScalarTower R (Localization S) N := ⟨fun r a n => by
    rw [hs, hs, map_smul, smul_assoc]⟩
  let φ := (IsLocalizedModule.iso S f).extendScalarsOfIsLocalization S (Localization S)
  exact ⟨(b.map φ).mapCoeffs e.toRingEquiv fun _ _ => rfl⟩
end GlobalTheory.VB
