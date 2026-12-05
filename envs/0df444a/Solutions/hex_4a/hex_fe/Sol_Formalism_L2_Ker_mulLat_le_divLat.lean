-- Prove2me | solution 1 for Formalism.L2.Ker.mulLat_le_divLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:45.205892+00:00
-- url     : https://prove2.me/submissions/0da2717a-a3f0-4feb-a121-97684f4fb8f5

import Definitions.hex_9b.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_EntryG
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_69.hex_49.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_EntryG
import Theorems.hex_f8.hex_0f.Thm_Formalism_L2_AtG_EntryG_isEntryG_zero
import Theorems.hex_af.hex_77.Thm_Formalism_L2_Ker_mem_divLat
import Theorems.hex_90.hex_04.Thm_Formalism_L2_Ker_mem_mulLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
open Formalism.L2.AlgTh (KerStd SplitS)
open Formalism.L2.AtG.EntryG (IsEntryG Term isEntryG_zero)
open Formalism.DivisionValues (vw)
variable {E : Type} [Field E] [NumberField E] {H M : Type} [AddCommGroup H] [Module (𝓞 E) H] [AddCommMonoid M]
namespace Formalism.L2.Ker
theorem _root_.solution (c d : ℕ) (M : Submodule (𝓞 E) H) : mulLat c M ≤ divLat d M := by
  intro w hw
  obtain ⟨y, hy, rfl⟩ := (mem_mulLat c M w).1 hw
  exact (mem_divLat d M _).2 (M.smul_mem _ (M.smul_mem _ hy))
end Formalism.L2.Ker
