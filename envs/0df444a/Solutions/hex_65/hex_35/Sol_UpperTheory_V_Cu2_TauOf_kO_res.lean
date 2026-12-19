-- Prove2me | solution 1 for UpperTheory.V.Cu2.TauOf.kO_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T16:06:07.336162+00:00
-- url     : https://prove2.me/submissions/2859670e-2692-4283-9af2-34d393b98df9

import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_3b.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ScNorm
import Definitions.hex_81.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IntegralityOfNormCoefficients
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_00.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowN
import Definitions.hex_ab.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PTauOf
import Theorems.hex_e9.hex_6e.Thm_UpperTheory_V_Cu2_TauOf_res_inj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_83.hex_e5.Thm_Formalism_MainNotions_G_CountingStatementReduction_res_inj
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_MemLoc_FrobLaws_res_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu2
open UpperTheory.V.Cu2.TauOf
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]
variable (K' : IntermediateField ℚ Ω) (κ : G K' Ω →* (Qbar l)ˣ) (c : Coef l) (hc : ∀ h, (κ h : Qbar l) ∈ c.O)
namespace UpperTheory.V.Cu2.TauOf
theorem _root_.solution (x : G K' Ω) : ((kO K' κ c hc (resQ K' x) : c.O) : Qbar l) = κ x := by
  have h : ∃ y, resQ K' y = resQ K' x := ⟨x, rfl⟩
  unfold kO
  rw [dif_pos h]
  show (κ h.choose : Qbar l) = κ x
  rw [res_inj K' h.choose_spec]
end UpperTheory.V.Cu2.TauOf
