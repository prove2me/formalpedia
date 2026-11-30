-- Prove2me | solution 1 for GlobalTheory.NoInvPairing.no_pairing_smaller_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:15:30.826679+00:00
-- url     : https://prove2.me/submissions/9345846d-5ce1-476c-a4fc-bcbfb4582cbd

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_61.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSource
import Theorems.hex_81.hex_83.Thm_P2M_GlobalTheory_NoInvPairing_eq_zero_of_noIntw__870288ddb510
import Theorems.hex_f4.hex_bf.Thm_GlobalTheory_NoInvPairing_admissible_discreteSeries_harishChandraModule
import Theorems.hex_22.hex_0a.Thm_GlobalTheory_NoInvPairing_lamA_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NoInvPairing
variable {p q r s : ℕ} {T₂ : GrpData r s}
variable (R : DSRep T₂)
namespace GlobalTheory.NoInvPairing
theorem _root_.solution : ∀ X : ProvA, admQ5 X → ArchimedeanRallisFifth X → ∀ (t : ℕ) (al be ga de : List ℚ), DataAR t al be ga de → (∀ e ∈ al ++ be ++ ga ++ de, ((t : ℚ) + 3) / 2 ≤ |e|) → ∀ i : ℕ, 1 ≤ i → i ≤ al.length + be.length → i ≤ ga.length + de.length → ∀ b : Pol (al.length + be.length - i) (ga.length + de.length - i) _ _ →ₗ[ℂ] (X.ds _ _ (lamA' t al be ga de)).HK.V →ₛₗ[starRingEnd ℂ] ℂ, (∀ Z ∈ upq _ _, ∀ P y, b (fockAct2 _ _ _ _ Z P) y + b P ((X.ds _ _ (lamA' t al be ga de)).HK.act Z y) = 0) → b = 0 := by
  intro X hUnit hAR5 t al be ga de hD hbig i hi1 hip hiq b hb
  have ht : 1 ≤ t := hD.1.1
  have hadm := admissible_discreteSeries_harishChandraModule X hUnit _ _ (by omega) (lamA' t al be ga de)
  have hv := hAR5.1 t al be ga de hD
  refine eq_zero_of_noIntw' (X.ds _ _ (lamA' t al be ga de)) (X.fock _ _ _ _) hadm ?_ b hb
  intro M f hf
  refine hv (Or.inl ?_) i hi1 hip hiq M f hf
  rintro ⟨a, ha⟩
  have h := hbig _ (lamA_mem al be ga de a)
  rw [ha] at h
  have hpos : (0 : ℚ) ≤ ((t : ℚ) + 1) / 2 := by positivity
  rw [abs_of_nonneg hpos] at h
  linarith
end GlobalTheory.NoInvPairing
