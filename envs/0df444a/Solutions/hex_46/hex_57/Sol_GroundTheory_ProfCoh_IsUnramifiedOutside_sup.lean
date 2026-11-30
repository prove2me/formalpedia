-- Prove2me | solution 1 for GroundTheory.ProfCoh.IsUnramifiedOutside.sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T01:56:42.959415+00:00
-- url     : https://prove2.me/submissions/922c29cc-e0bb-4fa0-af83-099962a90915

import Mathlib
import Definitions.hex_30.hex_92.Def_GroundTheory_ProfiniteCohomology_GaloisModules_FixedField
import Definitions.hex_fd.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_MaxUnramifiedOutside
import Definitions.hex_c1.hex_1f.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Ramification
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Theorems.hex_dc.hex_ed.Thm_GroundTheory_ProfCoh_isUnramifiedIn_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain
open scoped Pointwise
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable [IsGalois F Ω]
namespace GroundTheory.ProfCoh
namespace IsUnramifiedOutside
theorem _root_.solution {S : Set (HeightOneSpectrum (𝓞 F))} {E₁ E₂ : IntermediateField F Ω}
    [FiniteDimensional F E₁] [FiniteDimensional F E₂] (h₁ : IsUnramifiedOutside S E₁)
    (h₂ : IsUnramifiedOutside S E₂) : IsUnramifiedOutside S (E₁ ⊔ E₂) :=
  fun v hv => isUnramifiedIn_sup v (h₁ v hv) (h₂ v hv)
end IsUnramifiedOutside
end GroundTheory.ProfCoh
