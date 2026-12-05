-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.etale_of_isReduced_algebraicClosure_tensor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:16.628124+00:00
-- url     : https://prove2.me/submissions/534b1d3e-6d05-4436-ab2d-a5febfcd7b9d

import Mathlib
import Theorems.hex_32.hex_03.Thm_WeilConjectures_TraceFormula_Finiteness_etale_of_injective_of_isSeparable

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.etale_of_isReduced_algebraicClosure_tensor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

attribute [local instance] Ideal.Quotient.field Algebra.TensorProduct.rightAlgebra in

/-- A finite algebra that stays reduced over the algebraic closure is étale -/
theorem _root_.solution (K L : Type*) [Field K] [CommRing L]
    [Algebra K L] [Module.Finite K L] [IsReduced (AlgebraicClosure K ⊗[K] L)] :
    Algebra.Etale K L := by
  have hE : Algebra.Etale (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L) :=
    etale_of_injective_of_isSeparable (AlgHom.id _ _) Function.injective_id
      fun _ M _ ↦ by
        have : Algebra.IsAlgebraic (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L ⧸ M) :=
          Algebra.IsIntegral.isAlgebraic
        exact Algebra.IsSeparable.isSeparable _ _
  have h1 : Subsingleton (AlgebraicClosure K ⊗[K] Ω[L⁄K]) :=
    (KaehlerDifferential.tensorKaehlerEquivBase K (AlgebraicClosure K) L
      (AlgebraicClosure K ⊗[K] L)).subsingleton_congr.2 inferInstance
  have : Subsingleton Ω[L⁄K] :=
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right K (AlgebraicClosure K)).1 h1
  have : Algebra.FormallyUnramified K L := ⟨this⟩
  exact ⟨Algebra.FormallyEtale.of_formallyUnramified_of_field K L,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
