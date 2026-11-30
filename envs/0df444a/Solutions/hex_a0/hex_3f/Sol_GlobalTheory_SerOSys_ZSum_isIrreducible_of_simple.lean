-- Prove2me | solution 1 for GlobalTheory.SerOSys.ZSum.isIrreducible_of_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:56:35.219097+00:00
-- url     : https://prove2.me/submissions/c1ad49ce-ed6e-4f71-8bf2-e92e6c2c6754

import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_fc.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharIdem
import Definitions.hex_0d.hex_45.Def_Formalism_PadicSubsetSums_StableGradedCounts_CentralIdempotentsSumOne
import Definitions.hex_27.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Simple
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepIsoOfSimpleOfCentralIdempotentEq
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSimpleModuleOfFinrankEnd
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Theorems.hex_f9.hex_b9.Thm_GlobalTheory_AbsIrrDescent_isIrreducible_of_norm_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.NT GlobalTheory.SerOSys
open Polynomial CategoryTheory
open GlobalTheory GlobalTheory.SerOSys GlobalTheory.SerOSys.ZSum
variable {Γ : Type} [Group Γ] [Fintype Γ]
namespace GlobalTheory.SerOSys.ZSum
theorem _root_.solution (τ : FDRep ℂ Γ) (h : Simple τ) : Representation.IsIrreducible τ.ρ := by
  haveI := h
  have hc : (Nat.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : Invertible (Nat.card Γ : ℂ) := invertibleOfNonzero hc
  apply GlobalTheory.AbsIrrDescent.isIrreducible_of_norm_one
  have hs := FDRep.char_orthonormal τ τ
  rw [if_pos ⟨Iso.refl _⟩, inv_mul_eq_one₀ hc] at hs
  exact hs.symm
end GlobalTheory.SerOSys.ZSum
