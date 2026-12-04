-- Prove2me | solution 1 for GlobalTheory.Mem.ReadTwist.plc_under_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:09:48.177279+00:00
-- url     : https://prove2.me/submissions/b483ebf7-ffe2-4060-a4eb-21cbe5a344ae

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_7e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPowUnitsOfUnderEq
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Theorems.hex_29.hex_23.Thm_GlobalTheory_Mem_ReadTwist_plc_dvd_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadTwist
open Formalism.L2.DIV GlobalTheory.Mem.LocTriv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.ReadTwist
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime) :
    Formalism.EigenvalueLevelCeiling.plc (P.under (𝓞 F)) = p ↔ (p : 𝓞 E) ∈ P.asIdeal := by
  have h1 : (p : 𝓞 E) ∈ P.asIdeal ↔ (p : 𝓞 F) ∈ (P.under (𝓞 F)).asIdeal := by
    rw [← map_natCast (algebraMap (𝓞 F) (𝓞 E))]
    rfl
  rw [h1, ← plc_dvd_iff, Nat.dvd_prime hp]
  refine ⟨Or.inr, fun h => h.resolve_left fun e => ?_⟩
  have h2 := (plc_dvd_iff (P.under (𝓞 F)) 1).1 (by rw [e])
  rw [Nat.cast_one] at h2
  exact (P.under (𝓞 F)).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
end GlobalTheory.Mem.ReadTwist
