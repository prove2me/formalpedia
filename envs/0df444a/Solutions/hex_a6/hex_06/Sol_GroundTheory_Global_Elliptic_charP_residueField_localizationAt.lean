-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.charP_residueField_localizationAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:23.863519+00:00
-- url     : https://prove2.me/submissions/81f0943b-a8fb-4511-a3cd-e9b7ed7c0d69

import Mathlib
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Definitions.hex_e8.hex_e9.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesLocal
import Definitions.hex_6b.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_BadPrimesFinite
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Theorems.hex_49.hex_66.Thm_GroundTheory_Global_Elliptic_algebraMap_mem_maximalIdeal_localizationAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain IsLocalRing Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {L : Type*} [Field L] [NumberField L] (𝔓 : HeightOneSpectrum (𝓞 L))
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hmem : (p : 𝓞 L) ∈ 𝔓.asIdeal) :
    CharP (ResidueField (localizationAt L 𝔓)) p := by
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h := (algebraMap_mem_maximalIdeal_localizationAt_iff 𝔓 p).2 hmem
  rw [map_natCast] at h
  rw [← map_natCast (IsLocalRing.residue (localizationAt L 𝔓)), residue_eq_zero_iff]
  exact h
end GroundTheory.Global.Elliptic
