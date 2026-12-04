-- Prove2me | solution 1 for Formalism.L2.Th1.F2.lambda_conj_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:18:16.189153+00:00
-- url     : https://prove2.me/submissions/deefc007-92ad-4bba-9b7f-707ebc87daa9

import Definitions.hex_61.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_IsLatClosure
import Definitions.hex_3b.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsInitialThetaValue
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Theorems.hex_89.hex_b7.Thm_Formalism_L2_Th1_F2_is_lattice_smul_holds
import Theorems.hex_a8.hex_98.Thm_Formalism_L2_Th1_F2_has_cm_smul_holds
import Theorems.hex_0d.hex_2a.Thm_Formalism_L2_Th1_F2_lattice_ideal_lattice_holds
import Theorems.hex_6e.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_discr_lamOf
import Theorems.hex_4b.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_finrank_K
import Theorems.hex_71.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_jL_mem
import Theorems.hex_6d.hex_04.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_lamConj_eq
import Theorems.hex_0d.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_lamOf_eq
import Theorems.hex_ee.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_sqrt_sq
import Theorems.hex_bc.hex_31.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_brcc_discr_one_ne
import Theorems.hex_53.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_brcc_jL_delta
import Theorems.hex_80.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_discriminant_mod_four
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open NumberField Polynomial
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
namespace Formalism.L2.Th1.F2
theorem _root_.solution : LamConjLat := by
  intro D hU hC cc hcc δ hδ M _ hM ρ
  obtain ⟨𝔟, h𝔟, hρ⟩ := (hC cc hcc.1 M (br_jL_mem D cc hcc δ hδ M hM)).1 ρ
  have hjM : IntegralLatticeDensity.jL (TaylorLogMetric.lamOf D cc δ) ∈ M := by
    rw [← brcc_jL_delta D cc hcc δ hδ]; exact br_jL_mem D cc hcc δ hδ M hM
  have hj : ρ ⟨IntegralLatticeDensity.jL (TaylorLogMetric.lamOf D cc δ), hjM⟩ = IntegralLatticeDensity.jL (latI (brPhi D) 𝔟 1) := by
    rw [← br_lamOf_eq, ← hρ]; congr 2; exact (brcc_jL_delta D cc hcc δ hδ).symm
  obtain ⟨c, hc0, hlc, -⟩ := br_lamConj_eq hU M ρ (TaylorLogMetric.lamOf D cc δ) (latI (brPhi D) 𝔟 1) hM.2.1 hM.2.2
    (br_discr_lamOf D cc hcc δ hδ) (brcc_discr_one_ne D 𝔟 h𝔟) hjM hj
  obtain ⟨h1, h2⟩ := lattice_ideal_lattice_holds D.host.K D.host.d (discriminant_mod_four D) ⟨D.host.sqrtMinusD, br_sqrt_mem D⟩
    (br_sqrt_sq D) (br_finrank_K D) (brPhi D) 𝔟 1 h𝔟 one_ne_zero
  rw [hlc]
  exact ⟨is_lattice_smul_holds _ c hc0 h1, has_cm_smul_holds _ _ c h2⟩
end Formalism.L2.Th1.F2
