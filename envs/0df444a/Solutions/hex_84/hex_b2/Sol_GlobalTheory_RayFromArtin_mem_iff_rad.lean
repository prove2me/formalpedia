-- Prove2me | solution 1 for GlobalTheory.RayFromArtin.mem_iff_rad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:20:32.355235+00:00
-- url     : https://prove2.me/submissions/289dee6f-e1a8-49ae-b862-da653743aede

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare GlobalTheory.Mem.Chr GlobalTheory.Mem.LocTriv
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayFromArtin
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.RayFromArtin
theorem _root_.solution {𝔪 : Ideal (𝓞 K)} (hm : 𝔪 ≠ ⊥) (a : 𝓞 K) :
    a ∈ 𝔪 ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (a : K) ≤ rad 𝔪 v :=
  Iff.trans ⟨FractionalIdeal.mem_coeIdeal_of_mem _, fun h => by
      obtain ⟨b, hb, e⟩ := (FractionalIdeal.mem_coeIdeal _).1 h
      rwa [← RingOfIntegers.ext e]⟩
    (GlobalTheory.Idele.mem_iff_valuation_le (FractionalIdeal.coeIdeal_ne_zero.2 hm) _)
end GlobalTheory.RayFromArtin
