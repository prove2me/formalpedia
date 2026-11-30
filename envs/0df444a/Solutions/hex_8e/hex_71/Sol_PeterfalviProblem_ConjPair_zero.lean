-- Prove2me | solution 1 for PeterfalviProblem.ConjPair.zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:38:02.83132+00:00
-- url     : https://prove2.me/submissions/5cac8990-106c-400d-b56f-deec59190585

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.ConjPair
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.ConjPair
theorem _root_.solution (data : Witness p q G) (e : ℕ) : ConjPair data e 0 0 := by
  intro v hv hv0
  have h0 : layerFieldHom data 1 (Multiplicative.ofAdd ((0 : GaloisField p q) * v ^ e)) = 1 := by
    have harg : Multiplicative.ofAdd ((0 : GaloisField p q) * v ^ e) = 1 := by
      rw [zero_mul]
      exact ofAdd_zero
    rw [harg]
    exact map_one _
  rw [h0, mul_one]
  exact mul_inv_cancel _
end PeterfalviProblem.ConjPair
