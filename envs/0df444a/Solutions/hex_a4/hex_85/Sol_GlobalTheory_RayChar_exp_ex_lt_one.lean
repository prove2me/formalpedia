-- Prove2me | solution 1 for GlobalTheory.RayChar.exp_ex_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:25.327641+00:00
-- url     : https://prove2.me/submissions/02b8597e-c7e4-404b-b747-c44b045c3e6a

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Theorems.hex_c2.hex_92.Thm_GlobalTheory_RayChar_ex_eq_zero_iff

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
namespace GlobalTheory.RayChar
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} (hm : 𝔪 ≠ ⊥) {v : HeightOneSpectrum (𝓞 E)} (hv : v.asIdeal ∣ 𝔪) :
    exp (-ex 𝔪 v) < 1 := by
  have h1 : 0 ≤ ex 𝔪 v := FractionalIdeal.count_coe_nonneg E v 𝔪
  have h2 : ex 𝔪 v ≠ 0 := fun h => (ex_eq_zero_iff hm v).1 h hv
  rw [← exp_zero, exp_lt_exp]
  omega
end GlobalTheory.RayChar
