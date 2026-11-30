-- Prove2me | solution 1 for GlobalTheory.RayChar.map_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:39:13.48153+00:00
-- url     : https://prove2.me/submissions/c44630b5-9e8a-420f-a4a0-b6877a00905f

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Theorems.hex_c0.hex_03.Thm_GlobalTheory_RayChar_idl_unit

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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayChar
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Mem.Chr GlobalTheory.Mem.UnitIndex GlobalTheory.Idele WithZero
variable {E : Type} [Field E] [NumberField E]
variable {A : Type} [CommGroup A]
variable {𝔪 : Ideal (𝓞 E)} {f : idealsPrimeTo 𝔪 →* A} {ψ : Ideles E →* A}
namespace GlobalTheory.RayChar
theorem _root_.solution (h1 : ∀ a : congrIdl 𝔪, ψ a = f (idlPrime 𝔪 a)) {a : Ideles E} (hu : a ∈ unitIdl E)
    (hc : a ∈ congrIdl 𝔪) : ψ a = 1 := by
  rw [h1 ⟨a, hc⟩, show idlPrime 𝔪 ⟨a, hc⟩ = 1 from Subtype.ext (idl_unit hu), map_one]
end GlobalTheory.RayChar
