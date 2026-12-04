-- Prove2me | solution 1 for GlobalTheory.EquivariantEuclideanComplex.orth_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:15:36.163323+00:00
-- url     : https://prove2.me/submissions/18b7f953-fe9f-4b4c-82b4-c06f1c133e7a

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_d4.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_RationalTransitionKernel
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.EquivariantEuclideanComplex
open Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Cx GlobalTheory.IndefiniteRowSideFullHecke.RationalTransitionKernel
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] {F : DefFam K G Pl0 T J}
variable (X : CxData F.amb) {fc : DefSub F.amb → DefFace F.base} (cr : Crd F.amb fc) (b : Bool)
  (P : Subgroup G) (ψ : P →* Kˣ)
namespace GlobalTheory.EquivariantEuclideanComplex
theorem _root_.solution {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {S : Set A} {f : A}
    (hf : ∀ p ∈ S, ⟪p, f⟫_ℂ = 0) : ∀ p ∈ Submodule.span ℂ S, ⟪p, f⟫_ℂ = 0 := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem x hx => exact hf x hx
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
end GlobalTheory.EquivariantEuclideanComplex
