-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.ker_eq_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:27:58.970474+00:00
-- url     : https://prove2.me/submissions/a1733e9f-1553-4062-b9e3-6b62bb41b84d

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution {M N H W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup W] [Module ℂ W] (f : M →ₗ[ℂ] N) (g : H →ₗ[ℂ] W) (a : M →ₗ[ℂ] H) (b : N →ₗ[ℂ] W) (hb : Function.Injective b)
    (h : ∀ x, b (f x) = g (a x)) : LinearMap.ker f = (LinearMap.ker g).comap a := by
  ext x
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, ← h, map_eq_zero_iff _ hb]
end GlobalTheory.Mem.LiftForms
