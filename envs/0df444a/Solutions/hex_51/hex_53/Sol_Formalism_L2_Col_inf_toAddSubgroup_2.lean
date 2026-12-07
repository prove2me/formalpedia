-- Prove2me | solution 2 for Formalism.L2.Col.inf_toAddSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:06:52.798347+00:00
-- url     : https://prove2.me/submissions/402b4304-72bb-462d-9fc2-4baff597c6cb

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem solution {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (p q : Submodule R V) :
    (p ⊓ q).toAddSubgroup = p.toAddSubgroup ⊓ q.toAddSubgroup := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
