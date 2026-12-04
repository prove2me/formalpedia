-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_sUnitsOf_of_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:43.153625+00:00
-- url     : https://prove2.me/submissions/86dc05b1-400f-4c8e-afb7-7ef6338267e1

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F : Type u} [Field F] [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable [IsGalois F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (E : Type u) [Field E] [Algebra F E] {n : ℕ} (hn : n ≠ 0)
    {β : Eˣ} (hβ : β ^ n ∈ sUnitsOf S E) : β ∈ sUnitsOf S E := by
  refine ⟨IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_, IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_⟩
  · rw [← Units.val_pow_eq_pow_val]
    exact hβ.1
  · rw [← Units.val_pow_eq_pow_val, inv_pow]
    exact hβ.2
end GroundTheory.ProfCoh
