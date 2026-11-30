-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.dm_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:58:43.402603+00:00
-- url     : https://prove2.me/submissions/8db19656-855a-4be6-8917-4b138fefb131

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Theorems.hex_1a.hex_d5.Thm_GlobalTheory_FinGL_Mir_eig_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {P : Subgroup (GL (Fin n) F)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ P V) {ψ : AddChar F ℂ}
omit [Fintype F]
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution {H H' : Subgroup (GL (Fin n) F)} {f f' : GL (Fin n) F → F} (h : ∀ u, u ∈ H ↔ u ∈ H')
    (hf : ∀ u ∈ H, f u = f' u) : dm π ψ H f = dm π ψ H' f' := by
  unfold dm
  rw [eig_congr π (S := (H.subgroupOf P : Set P)) (S' := (H'.subgroupOf P : Set P)) (χ := fun p => ψ (f p)) (χ' := fun p => ψ (f' p)) (fun g => h g)
    (fun g hg => by rw [hf g hg])]
end GlobalTheory.FinGL.Mir
