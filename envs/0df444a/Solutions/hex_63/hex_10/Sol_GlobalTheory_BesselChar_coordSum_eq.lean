-- Prove2me | solution 1 for GlobalTheory.BesselChar.coordSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:06:29.321563+00:00
-- url     : https://prove2.me/submissions/b9185561-307c-4c2a-9bb6-462e437a7d3e

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {R : Type} [CommRing R] {n ρ : ℕ}
namespace GlobalTheory.BesselChar
theorem _root_.solution (c : Fin ρ → R) {L : Matrix (Fin ρ) (Fin n) R} {E : Matrix (Fin n) (Fin ρ) R} {z : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} {T : Matrix (Fin ρ) (Fin ρ) R} {b : Fin ρ → R} (hL : L * E = 1)
    (h1 : M * E = E + E * T) (h2 : M *ᵥ z = z + E *ᵥ b) : coordSum c L E z M = superSum c T b := by
  have e1 : L * (M - 1) * E = T := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, h1, Matrix.one_mul, add_sub_cancel_left, ← Matrix.mul_assoc, hL,
      Matrix.one_mul]
  have e2 : (L * (M - 1)) *ᵥ z = b := by
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, h2, Matrix.one_mulVec, add_sub_cancel_left, Matrix.mulVec_mulVec,
      hL, Matrix.one_mulVec]
  rw [coordSum, e1, e2]
end GlobalTheory.BesselChar
