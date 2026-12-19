-- Prove2me | solution 1 for UpperTheory.Gal.projectedFormsSystemPart.glueN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:57:03.606491+00:00
-- url     : https://prove2.me/submissions/7e53de1f-eab1-4bcd-94f6-8800e363663b

import Definitions.hex_97.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_WeakOfAtt
import Definitions.hex_40.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_NormAbsPowUnif
import Definitions.hex_9d.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_WinUnl
import Definitions.hex_78.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ClassicalityIrreducibleArith
import Definitions.hex_95.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_IrrArithPointsAutomorphicAway
import Theorems.hex_b5.hex_72.Thm_UpperTheory_Gal_projectedFormsSystemPart_witA_of
import Theorems.hex_7c.hex_59.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_winOf
import Theorems.hex_0b.hex_3d.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_winUnl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.W UpperTheory.V.Af UpperTheory.GalN.V UpperTheory.V.Z.Win UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open UpperTheory.V.HV (Coef)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.projectedFormsSystemPart
variable {F Ω : Type} [Field F] [NumberField F] [IsCMField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
variable {u u' : Plc (Lp F)} {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)}
namespace UpperTheory.Gal.projectedFormsSystemPart
theorem _root_.solution (hn : 1 ≤ n) (hu : u ≠ u') (h : AutOffN u ι r) (h' : AutOffN u' ι r) :
    AutCsd0 ι r ∧ (Continuous r → WitA ι r) :=
  ⟨h.1, fun hc => witA_of UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.winOf winUnl hn hu (h.2 hc) (h'.2 hc)⟩
end UpperTheory.Gal.projectedFormsSystemPart
