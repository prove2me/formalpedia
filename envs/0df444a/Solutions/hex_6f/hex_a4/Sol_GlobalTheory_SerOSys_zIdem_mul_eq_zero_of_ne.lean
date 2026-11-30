-- Prove2me | solution 1 for GlobalTheory.SerOSys.zIdem_mul_eq_zero_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:26:59.407132+00:00
-- url     : https://prove2.me/submissions/9563a145-b65c-43fb-86a0-661dd86c2a46

import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_38.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoBlockEqZeroIff
import Definitions.hex_e2.hex_5e.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRCentralIdemOrthogonal
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_0b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SimpleRepCentralIdempotentMulEqZeroOfNe
import Theorems.hex_4a.hex_56.Thm_GlobalTheory_SerOSys_nontrivial_of_simpleRep
import Theorems.hex_8d.hex_89.Thm_GlobalTheory_SerOSys_invariant_eq_bot_or_top_of_simple
import Theorems.hex_26.hex_13.Thm_GlobalTheory_SerOSys_zIdem_eq_of_linearEquiv
import Theorems.hex_d5.hex_e3.Thm_GlobalTheory_SerOSys_zIdem_eq_centralIdem
import Theorems.hex_61.hex_83.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_central_idempotents_orthogonal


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
noncomputable section
open GlobalTheory GlobalTheory.SerOSys
namespace GlobalTheory.SerOSys
theorem _root_.solution : ∀ {Γ : Type} [Group Γ] [Fintype Γ] (τ τ' : FDRep ℂ Γ),
    Simple τ → Simple τ' → zIdem τ ≠ zIdem τ' → zIdem τ * zIdem τ' = 0 := by
  intro Γ _ _ τ τ' hτ hτ' hne
  haveI := nontrivial_of_simpleRep τ hτ
  haveI := nontrivial_of_simpleRep τ' hτ'
  rw [zIdem_eq_centralIdem, zIdem_eq_centralIdem]
  exact Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.central_idempotents_orthogonal Γ τ τ' τ.ρ τ'.ρ
    (invariant_eq_bot_or_top_of_simple τ) (invariant_eq_bot_or_top_of_simple τ')
    (by rintro ⟨φ, hφ⟩; exact hne (zIdem_eq_of_linearEquiv τ τ' φ hφ))
end GlobalTheory.SerOSys
