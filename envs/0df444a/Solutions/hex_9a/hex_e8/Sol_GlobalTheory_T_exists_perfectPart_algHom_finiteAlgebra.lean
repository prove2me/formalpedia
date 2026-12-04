-- Prove2me | solution 1 for GlobalTheory.T.exists_perfectPart_algHom_finiteAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:04:56.784173+00:00
-- url     : https://prove2.me/submissions/422a5887-385f-44fd-8008-c24913bc49b0

import Mathlib
import Definitions.hex_06.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectPartAlgHomFiniteAlgebra
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_07.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectPartAlgHomFiniteAlgebraStatement
import Theorems.hex_e9.hex_32.Thm_GlobalTheory_exists_perfectPart_algHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A], ∃ π : A →ₐ[k] A, ((∀ a : A, IsNilpotent (a - π a)) ∧ ∀ a : A, ∃ b : A, π a = π b ^ p) := by
  first | exact @GlobalTheory.exists_perfectPart_algHom | (intros; apply GlobalTheory.exists_perfectPart_algHom <;> all_goals assumption)
