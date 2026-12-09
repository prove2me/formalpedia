-- Prove2me | solution 1 for Formalism.L2.Ker.hq_LLz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:41:35.063478+00:00
-- url     : https://prove2.me/submissions/6b44ec6f-0c01-4bfb-ac52-b5b99c02bf71

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_d4.hex_2c.Thm_Formalism_L2_Col_mem_btG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
namespace Formalism.L2.Ker
theorem _root_.solution {k : Type} [CommRing k] {n r d : ℕ} {M : GL (Fin n) k} (hM : M ∈ HQ k n r d) :
    LLz r (M : Matrix (Fin n) (Fin n) k) := by
  intro i j hi hj
  refine (mem_btG.1 hM) i j ?_
  rw [coarse_of_lt hj, coarse_of_le hi]
  omega
end Formalism.L2.Ker
