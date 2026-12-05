-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.etale_quotient_radical_of_domain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:19.461188+00:00
-- url     : https://prove2.me/submissions/cf26b9ed-56e2-4fbb-b628-4b38676b79da

import Mathlib
import Definitions.hex_b9.hex_3c.Def_WeilConjectures_TraceFormula_FinitenessRadGenPerfHeavy
import Theorems.hex_5b.hex_8a.Thm_WeilConjectures_TraceFormula_Finiteness_etale_of_isReduced_algebraicClosure_tensor
import Theorems.hex_eb.hex_74.Thm_Algebra_isReduced_tensorProduct_of_perfectField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.etale_quotient_radical_of_domain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

variable (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra k[X] F]
  [IsScalarTower k k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]

section Domain

variable (D : Type) [CommRing D] [IsDomain D] [Algebra k D] [Algebra k[X] D]
  [IsScalarTower k k[X] D] [Algebra.FiniteType k[X] D]

omit [Field F] [Algebra k F] [Algebra k[X] F] [IsScalarTower k k[X] F] [Algebra (RatFunc k) F]
  [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [Algebra.IsSeparable (RatFunc k) F] in

/-- The reduced boundary is étale over a perfect field -/
theorem _root_.solution [PerfectField k] (g : k[X]) (hg : g ≠ 0) :
    Algebra.Etale k (integralClosure k[X] D ⧸
      (Ideal.span {algebraMap k[X] (integralClosure k[X] D) g}).radical) := by
  have := finite_integralClosure_of_domain k D
  have : Module.Finite k (integralClosure k[X] D ⧸
      (Ideal.span {algebraMap k[X] (integralClosure k[X] D) g}).radical) :=
    finite_quotient_of_finite k (integralClosure k[X] D) g hg _
      (Ideal.le_radical (Ideal.subset_span rfl))
  have : IsReduced (integralClosure k[X] D ⧸
      (Ideal.span {algebraMap k[X] (integralClosure k[X] D) g}).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have := Algebra.isReduced_tensorProduct_of_perfectField k (integralClosure k[X] D ⧸
      (Ideal.span {algebraMap k[X] (integralClosure k[X] D) g}).radical) (AlgebraicClosure k)
  exact etale_of_isReduced_algebraicClosure_tensor k _

end Domain

end WeilConjectures.TraceFormula.Finiteness
end

end
