-- Prove2me | solution 1 for P2M_GlobalTheory_TypeAsm_CovTrans_measurable_mkUJ__a5465e453c72
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:43.012784+00:00
-- url     : https://prove2.me/submissions/f15a05b0-9561-49d3-8ecf-a447c45d8af9

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
variable {D : D7} {X : HidaSetting D} (C : Choice X 1)
namespace GlobalTheory.TypeAsm.CovTrans
theorem _root_.solution {n m : ℕ} (ε : Fin n → Bool) (Q : Matrix (Fin n) (Fin m) ℂ) (Qi : Matrix (Fin m) (Fin n) ℂ) :
    Measurable (fun y : (Fin m → Fin m → ℂ) => mkUJ' ε (Q * Matrix.of y * Qi)) := by
  set S : Set (Fin m → Fin m → ℂ) := {y | Formalism.REAL.inUJ ε (Q * Matrix.of y * Qi)} with hS
  have hm : Continuous (fun y : (Fin m → Fin m → ℂ) => Q * Matrix.of y * Qi) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hSc : IsClosed S := by
    unfold Formalism.REAL.inUJ at hS
    rw [hS]
    exact isClosed_eq ((hm.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hm) continuous_const
  have hf : Continuous (fun y : S => mkUJ (ε := ε) (Q * Matrix.of (y : Fin m → Fin m → ℂ) * Qi) y.2) := by
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    refine ⟨hm.comp continuous_subtype_val, ?_⟩
    exact ((continuous_const.matrix_mul (hm.comp continuous_subtype_val).matrix_conjTranspose).matrix_mul
      continuous_const)
  have e : (fun y : (Fin m → Fin m → ℂ) => mkUJ' ε (Q * Matrix.of y * Qi)) =
      fun y => if hy : y ∈ S then mkUJ (ε := ε) (Q * Matrix.of y * Qi) hy else (fun _ : (Sᶜ : Set _) => (1 : Formalism.REAL.UJ ε)) ⟨y, hy⟩ := by
    funext y; rfl
  rw [e]
  exact Measurable.dite hf.measurable measurable_const hSc.measurableSet
end GlobalTheory.TypeAsm.CovTrans
