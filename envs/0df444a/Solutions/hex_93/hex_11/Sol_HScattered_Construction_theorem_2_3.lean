-- Prove2me | solution 1 for HScattered.Construction.theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:38:40.715636+00:00
-- url     : https://prove2.me/submissions/d01bdd20-90da-49f0-91ee-e4c5ca8e8612

import Mathlib
import Definitions.hex_eb.hex_46.Def_HScattered_Construction_IsHScattered
import Definitions.hex_a6.hex_be.Def_HScattered_Construction_DefinesSubgeometry
import Theorems.hex_fc.hex_fe.Thm_HScattered_Delsarte_theorem_2_3
namespace HScattered.Construction

/-- Theorem 2.3 (arXiv:1906.10590v2, p. 4): an h-scattered `𝔽_q`-subspace `U` of the
r-dimensional `𝔽_{qⁿ}`-space `V` either has dimension `r`, defines a subgeometry of
`PG(V, 𝔽_{qⁿ})` and is (r − 1)-scattered, or satisfies `dim_{𝔽_q} U ≤ rn/(h + 1)`
(stated as `(h + 1) · dim_{𝔽_q} U ≤ r · n`). -/
theorem _root_.solution {F K V : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V]
    [Fintype F] [Fintype K] [FiniteDimensional K V]
    (h : ℕ) (U : Submodule F V) (hU : HScattered.Bound.IsHScattered F K h U) :
    (Module.finrank F U = Module.finrank K V ∧ DefinesSubgeometry F K U ∧
        HScattered.Bound.IsHScattered F K (Module.finrank K V - 1) U) ∨
      (h + 1) * Module.finrank F U ≤ Module.finrank K V * Module.finrank F K := by
  first
  | exact (HScattered.Delsarte.theorem_2_3 h U hU)
  | (intros; exact (HScattered.Delsarte.theorem_2_3 h U hU))
  | (apply HScattered.Delsarte.theorem_2_3 <;> first | assumption | infer_instance)

end HScattered.Construction
