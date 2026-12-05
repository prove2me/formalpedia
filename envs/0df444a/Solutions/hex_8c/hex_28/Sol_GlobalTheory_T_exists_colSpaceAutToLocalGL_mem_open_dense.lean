-- Prove2me | solution 1 for GlobalTheory.T.exists_colSpaceAutToLocalGL_mem_open_dense
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:55:29.77386+00:00
-- url     : https://prove2.me/submissions/35105d61-8ef9-4c69-8787-b0ca6cc6c7ec

import Mathlib
import Definitions.hex_0c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsColSpaceAutToLocalGLMemOpenDense
import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_b0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsColSpaceAutToLocalGLMemOpenDenseStatement
import Theorems.hex_3a.hex_c7.Thm_GlobalTheory_denseGL_completion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
set_option maxHeartbeats 1000000
theorem solution : ∀ {E k : Type} [Field E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k), DenseRange ι → ∀ {A : Type} [Fintype A] [DecidableEq A] {M : ℕ} (e : A ≃ Fin M) (y : GL A k) (V : Set (GL A k)), IsOpen V → y ∈ V → ∃ x : Sp E M ≃ₗ[E] Sp E M, locHom ι e x ∈ V := by
  first | exact @GlobalTheory.denseGL_completion | exact GlobalTheory.denseGL_completion | (intros; apply GlobalTheory.denseGL_completion <;> assumption)
