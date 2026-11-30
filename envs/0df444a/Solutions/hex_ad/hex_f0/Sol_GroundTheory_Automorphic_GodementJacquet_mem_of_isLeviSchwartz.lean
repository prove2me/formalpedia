-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.mem_of_isLeviSchwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:34.409398+00:00
-- url     : https://prove2.me/submissions/d10cc59a-d1aa-43b9-934f-1186240402d9

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Theorems.hex_cc.hex_2b.Thm_GroundTheory_Automorphic_GodementJacquet_neg_le_blockOrd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {Ψ : Matrix (Fin n) (Fin n) F → ℂ} {A : ℕ}
    (hsupp : ∀ X : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) → Ψ X ≠ 0 →
      ∀ i j, (uniformizer F : F) ^ A * X i j ∈ 𝒪[F])
    {m : levi F n β} (hm : Ψ ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) ≠ 0) :
    m ∈ {m : levi F n β | ∀ b, -((blockSize β b : ℤ) * A) ≤ blockOrd F b m} :=
  fun _ => neg_le_blockOrd fun i j _ => hsupp _ (mem_levi.1 m.2) hm i j
end GroundTheory.Automorphic.GodementJacquet
