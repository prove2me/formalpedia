-- Prove2me | solution 1 for UpperTheory.V.Pa.unrBare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:17:00.798672+00:00
-- url     : https://prove2.me/submissions/3b337423-05a5-459b-b24e-0f5b6ad37b54

import Definitions.hex_a1.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_IsDualPair
import Definitions.hex_57.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ZhatFin
import Definitions.hex_33.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_DecZhat
import Definitions.hex_9d.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryCriterion
import Definitions.hex_4a.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEquality
import Definitions.hex_b1.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_UnrBare
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_be.hex_30.Thm_UpperTheory_Reformulated_B_RootEquality_unrBare


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (A : ValuationSubring Ω) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (C : Type) [CommGroup C] [Finite C] (χ : ReciprocityTheory.Gal.Dec (F := F) A →* C), Formalism.ConjugateSelfDual.IsPlaceOver A v →
    IsOpen (χ.ker : Set (ReciprocityTheory.Gal.Dec (F := F) A)) → (Nat.card C).Coprime l →
    UnrCount l (ReciprocityTheory.Gal.Dec (F := F) A) ((ReciprocityTheory.Gal.Ine A).subgroupOf (ReciprocityTheory.Gal.Dec A) ⊓ χ.ker) :=
  _root_.UpperTheory.Reformulated.B.RootEquality.unrBare
end UpperTheory.V.Pa
