-- Prove2me | solution 1 for GlobalTheory.JointHarm.MultiOp.commute_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:56:34.691031+00:00
-- url     : https://prove2.me/submissions/b8f7f0a9-ed04-46c0-b1e6-1a3a37b08c5b

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOperatorLowestWeightHolomorphicKTypeStatement
import Definitions.hex_25.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeLeSmoothVectorsStatement
import Definitions.hex_23.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFamilyLowLieAction
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MultiOp
variable {n : ℕ}
variable {ι : Type} {P : Type} [AddCommGroup P] [Module ℂ P] {ε : ι → Fin n → Bool}
namespace GlobalTheory.JointHarm.MultiOp
theorem _root_.solution {ϖ : (ι → Matrix (Fin n) (Fin n) ℂ) → Module.End ℂ P} {τ : ι} {A X : Module.End ℂ P}
    (hA : ∀ k ∈ Formalism.REAL.Kset (ε τ), Commute A (ϖ (Pi.mulSingle τ k)))
    (hX : X ∈ Submodule.span ℂ ((fun g => ϖ (Pi.mulSingle τ g)) '' Formalism.REAL.Kset (ε τ))) : Commute A X := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact hA g hg
  | zero => exact Commute.zero_right A
  | add x y _ _ hx hy => exact hx.add_right hy
  | smul c x _ hx => exact hx.smul_right c
end GlobalTheory.JointHarm.MultiOp
