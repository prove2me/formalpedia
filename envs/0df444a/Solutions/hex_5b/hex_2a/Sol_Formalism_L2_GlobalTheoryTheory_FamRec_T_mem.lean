-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.T_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:40:15.444657+00:00
-- url     : https://prove2.me/submissions/3454f3f0-e304-403c-9925-dfd7974cd110

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_fa.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_exists_pl_over
import Theorems.hex_d5.hex_e9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_SOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
theorem solution (u : D.what₂.Word) : (D.mem u).A.T ∈ (SOf L).image LChain2.prBelow := by
  obtain ⟨z, hz⟩ := exists_pl_over D.what₂.LL _ (D.mem u).A.T_prime
  refine Finset.mem_image.2 ⟨z, (mem_SOf L z).2 ?_, hz⟩
  rw [hz]
  exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩)
