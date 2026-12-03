-- Prove2me | solution 1 for Formalism.L2.Col.mem_of_smul_mem_of_add_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:01:24.437294+00:00
-- url     : https://prove2.me/submissions/185e8b4e-4178-4d13-9f4e-e8db767fbed6

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
namespace Formalism.L2.Col
theorem _root_.solution {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {A : Submodule R V} {x : V} {a b : R}
    (hab : a + b = 1) (ha : a • x ∈ A) (hb : b • x ∈ A) : x ∈ A := by
  have : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
  rw [this]
  exact A.add_mem ha hb
end Formalism.L2.Col
