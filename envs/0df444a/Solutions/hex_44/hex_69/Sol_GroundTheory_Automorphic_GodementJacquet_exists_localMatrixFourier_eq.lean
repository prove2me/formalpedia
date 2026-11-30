-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_localMatrixFourier_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:51.103041+00:00
-- url     : https://prove2.me/submissions/9d5352bf-d8bb-4a0d-a294-1af0c6315de0

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Theorems.hex_20.hex_98.Thm_GroundTheory_Automorphic_GJMatrix_localMatrixFourier_localMatrixFourier


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    {Φ' : Matrix (Fin n) (Fin n) F → ℂ} (hΦ' : IsSchwartzBruhat Φ') :
    ∃ Φ : Matrix (Fin n) (Fin n) F → ℂ, IsSchwartzBruhat Φ ∧ localMatrixFourier ψ Φ = Φ' := by
  have hΘ : IsSchwartzBruhat (fun X : Matrix (Fin n) (Fin n) F => Φ' (-X)) :=
    ⟨hΦ'.1.comp_continuous continuous_neg, hΦ'.2.comp_homeomorph (Homeomorph.neg _)⟩
  refine ⟨localMatrixFourier ψ (fun X => Φ' (-X)), hΘ.localMatrixFourier hψ hψ1, ?_⟩
  funext X
  rw [localMatrixFourier_localMatrixFourier hψ hψ1 hΘ, neg_neg]
end GroundTheory.Automorphic.GodementJacquet
