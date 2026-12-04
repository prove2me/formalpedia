-- Prove2me | solution 1 for GlobalTheory.IntTate.ax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:36:04.497872+00:00
-- url     : https://prove2.me/submissions/73fc7305-cf12-48de-9ff5-028f60f84eea

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
import Theorems.hex_21.hex_a0.Thm_GlobalTheory_IntTate_mem_sp_of_adjoin
import Theorems.hex_e2.hex_0f.Thm_GroundTheory_PAdicHodge_ax_lemma


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.IntTate
theorem _root_.solution (z x : PadicAlgCl l) (r : ℝ)
    (h : ∀ σ : PadicAlgCl l ≃ₐ[W] PadicAlgCl l, σ z = z → ‖σ x - x‖ ≤ r) :
    ∃ y ∈ sp W z fun _ => True, ‖x - y‖ ≤ GroundTheory.PAdicHodge.axConstant l * r := by
  obtain ⟨y, hy, hxy⟩ := GroundTheory.PAdicHodge.ax_lemma (K := (IntermediateField.adjoin W {z}).restrictScalars ℚ_[l]) x (r := r)
    (fun τ => h { τ.toRingEquiv with
      commutes' := fun k => τ.commutes ⟨k, (IntermediateField.adjoin W {z}).algebraMap_mem k⟩ }
      (τ.commutes ⟨z, IntermediateField.mem_adjoin_simple_self W z⟩))
  exact ⟨y, mem_sp_of_adjoin z y hy, hxy⟩
end GlobalTheory.IntTate
