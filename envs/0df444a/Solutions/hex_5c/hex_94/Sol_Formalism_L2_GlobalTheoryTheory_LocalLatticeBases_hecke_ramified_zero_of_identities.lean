-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.hecke_ramified_zero_of_identities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:31:05.888761+00:00
-- url     : https://prove2.me/submissions/baa3a041-8f57-4035-ad2e-7a0b3628b32c

import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionExtendsFromClasses
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_3f.hex_fc.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfLevelZeroIdentities
import Theorems.hex_b5.hex_c3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_norm_commutes_hecke_level_zero
import Theorems.hex_2d.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_trace_zero_of_norm_zero_level_zero
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_D_op_preserves_forms_level_zero
import Theorems.hex_b3.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_U_D_of_D_U_on_finite_dim
import Theorems.hex_d2.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_U_op_preserves_forms_level_zero
import Theorems.hex_4d.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_mem_ramified_forms_iff
import Theorems.hex_aa.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_forms_finite_dimensional
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
variable (D : D7) (u : D.what₂.Word)
variable {D u}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (hT : (D.mem u).A.T ≠ 0) (hc : DiamondCommutesLevelZero D u)
    (ht : TraceDiamondInvariantLevelZero D u) (h6 : DUFormulaLevelZero D u) : HeckeRamifiedLevelZero D u := by
  intro v φ hφ
  have hU : ∀ ψ ∈ MramI D u 0, Uop D u 0 v ψ ∈ MramI D u 0 := by
    intro ψ hψ; rw [mem_ramified_forms_iff] at hψ ⊢
    refine ⟨U_op_preserves_forms_level_zero Tf v ψ hψ.1, fun v' => ?_⟩
    rw [(norm_commutes_hecke_level_zero hc v v' ψ hψ.1).1, hψ.2 v', map_zero]
  have hD : ∀ ψ ∈ MramI D u 0, Dop D u 0 v ψ ∈ MramI D u 0 := by
    intro ψ hψ; rw [mem_ramified_forms_iff] at hψ ⊢
    refine ⟨D_op_preserves_forms_level_zero Tf v ψ hψ.1, fun v' => ?_⟩
    rw [(norm_commutes_hecke_level_zero hc v v' ψ hψ.1).2, hψ.2 v', map_zero]
  have hDU : ∀ ψ ∈ MramI D u 0, Dop D u 0 v (Uop D u 0 v ψ) = ((D.mem u).A.T : ℂ) ^ (D.R.N 0 - 1) • ψ := by
    intro ψ hψ
    have hψ' := (mem_ramified_forms_iff D u ψ).1 hψ
    rw [h6 v ψ hψ'.1, hψ'.2 v, trace_zero_of_norm_zero_level_zero ht v ψ hψ'.1 (hψ'.2 v), smul_zero, sub_zero, add_zero]
  have := ramified_forms_finite_dimensional D u 0
  have hc0 : ((D.mem u).A.T : ℂ) ^ (D.R.N 0 - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hT)
  exact ⟨hU φ hφ, hD φ hφ, U_D_of_D_U_on_finite_dim (MramI D u 0) (Uop D u 0 v) (Dop D u 0 v) _ hc0 hU hDU φ hφ⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
