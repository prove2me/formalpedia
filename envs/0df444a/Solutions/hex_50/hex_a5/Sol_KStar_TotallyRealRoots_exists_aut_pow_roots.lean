-- Prove2me | solution 1 for KStar.TotallyRealRoots.exists_aut_pow_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:48.847862+00:00
-- url     : https://prove2.me/submissions/65378827-44c6-430e-915c-0b7bb38c02d3

import Definitions.hex_c5.hex_e4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDefs
import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
namespace KStar.TotallyRealRoots
theorem _root_.solution (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic ℚ Ω] {M : ℕ} [NeZero M] (a : (ZMod M)ˣ) :
    ∃ g : Ω ≃ₐ[ℚ] Ω, ∀ ζ : Ω, ζ ^ M = 1 → g ζ = ζ ^ (a : ZMod M).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω M
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  have : Normal ℚ Ω := IsAlgClosure.normal ℚ Ω
  have hc : IsCyclotomicExtension {M} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField (IntermediateField.adjoin ℚ {ζ}) := IsCyclotomicExtension.numberField {M} ℚ _
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod M (IntermediateField.adjoin ℚ {ζ})).symm a
  refine ⟨σ.liftNormal Ω, fun η hη => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
  let z : IntermediateField.adjoin ℚ {ζ} := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hz : z ^ M = 1 := Subtype.ext (by simpa [z] using hζ.pow_eq_one)
  have h1 := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq M _ σ hz
  have h2 := AlgEquiv.liftNormal_commutes σ Ω z
  have h3 : σ.liftNormal Ω ζ = ζ ^ (a : ZMod M).val := by
    have : algebraMap _ Ω z = ζ := rfl
    rw [this, h1, map_pow, this] at h2
    rwa [MulEquiv.apply_symm_apply] at h2
  rw [map_pow, h3, ← pow_mul, ← pow_mul, mul_comm]
end KStar.TotallyRealRoots
