-- Prove2me | solution 1 for GlobalTheory.RayChar.map_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:39:11.107223+00:00
-- url     : https://prove2.me/submissions/d17bfdac-8e57-4546-b16b-db5809da43f0

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Theorems.hex_58.hex_2c.Thm_GlobalTheory_RayChar_cmp_local_self
import Theorems.hex_8f.hex_cc.Thm_GlobalTheory_RayChar_cmp_local_ne
import Theorems.hex_5c.hex_d9.Thm_GlobalTheory_RayChar_idl_eq
import Theorems.hex_bb.hex_a5.Thm_GlobalTheory_RayChar_local_mem_congrIdl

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
theorem _root_.solution (h1 : ∀ a : congrIdl 𝔪, ψ a = f (idlPrime 𝔪 a)) {v : HeightOneSpectrum (𝓞 E)}
    (hv : ¬ v.asIdeal ∣ 𝔪) {u : (v.adicCompletion E)ˣ} (hu : IsUnifAt v u) :
    ψ (localIdele E v u) = f (primeElt 𝔪 v hv) := by
  rw [h1 ⟨_, local_mem_congrIdl hv u⟩]
  refine congrArg f (Subtype.ext (idl_eq fun w => ?_))
  show Valued.v (cmp (localIdele E v u) w) = exp (-FractionalIdeal.count E w (v.asIdeal : FractionalIdeal (𝓞 E)⁰ E))
  by_cases h : w = v
  · subst h; rw [cmp_local_self, FractionalIdeal.count_self]; exact hu
  · rw [cmp_local_ne h, map_one, FractionalIdeal.count_maximal_coprime E w (Ne.symm h)]; rfl
end GlobalTheory.RayChar
