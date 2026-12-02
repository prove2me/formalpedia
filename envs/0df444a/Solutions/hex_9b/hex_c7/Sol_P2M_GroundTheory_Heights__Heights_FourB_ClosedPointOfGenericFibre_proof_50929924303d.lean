-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_proof_50929924303d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:21:05.272515+00:00
-- url     : https://prove2.me/submissions/61a29f52-025f-4e63-b0e9-70461c573b78

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsClosedPointGenericFibre
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Definitions.hex_11.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PClosedPointOfGenericFibre
import Theorems.hex_d0.hex_90.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_exists_of_height_le_6123e376443c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open IsDedekindDomain NumberField
namespace GroundTheory.Heights₂.Heights.FourB
namespace ClosedPointOfGenericFibre
theorem _root_.solution : ClosedPointOfGenericFibre.Statement := by
  intro F _ _ R _ _ _ _ _ M g ⟨hM, hg⟩
  have hinj : Function.Injective (algebraMap (𝓞 F) R) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    have h1 : (1 : R) ∈ Submodule.torsion (𝓞 F) R :=
      (Submodule.mem_torsion_iff (1 : R)).mpr
        ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩, by rw [Submonoid.smul_def, Algebra.smul_def, hc, zero_mul]⟩
    rw [Module.Flat.torsion_eq_bot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing (𝓞 F) R
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hM.ne_top)
  exact ClosedPointOfGenericFibre.exists_of_height_le F n R hinj M g hM hg hn.symm.le
end ClosedPointOfGenericFibre
end GroundTheory.Heights₂.Heights.FourB
