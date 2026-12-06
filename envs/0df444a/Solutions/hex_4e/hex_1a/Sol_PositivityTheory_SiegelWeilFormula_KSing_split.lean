-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KSing.split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:55:15.194727+00:00
-- url     : https://prove2.me/submissions/1d7bd817-477e-43e6-9b8f-3e720331e6f6

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose
import Definitions.hex_f5.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_MatrixEqFrameConjugate
import Theorems.hex_d8.hex_e8.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_comm_of
import Theorems.hex_d6.hex_16.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_mul
import Theorems.hex_bb.hex_99.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_one
import Theorems.hex_d2.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_form_w
import Theorems.hex_a5.hex_1a.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_inFrame_mul
import Theorems.hex_51.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_inFrame_one
import Theorems.hex_d1.hex_d6.Thm_PositivityTheory_SiegelWeilFormula_Krd_dZ_inv_mul
import Theorems.hex_bb.hex_d8.Thm_PositivityTheory_SiegelWeilFormula_Krd_inG_conj
import Theorems.hex_dd.hex_61.Thm_PositivityTheory_SiegelWeilFormula_Krd_zeta_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
set_option linter.unusedSectionVars false
open UnitaryGroupBasics
theorem solution (d : SD σ) (R : RD d) (w : InfinitePlace F) (g : d.G) :
    ∃ (y : GR d.n) (x : d.G), g = R.ι w y * x ∧ ∀ y' : GR d.n, x * R.ι w y' = R.ι w y' * x := by
  have hζ0 := Krd.zeta_ne R.hζ
  obtain ⟨M, hM⟩ : ∃ M, M = d.cw w (inFrame d.b g) := ⟨_, rfl⟩
  have hY := Krd.inG_conj R.hζ M (hM ▸ form_w d R w g)
  obtain ⟨y, hy⟩ : ∃ y : GR d.n, mR y = dZ d.n R.ζ * M * dZ d.n R.ζ⁻¹ := ⟨mkGR _ hY, rfl⟩
  refine ⟨y, (R.ι w y)⁻¹ * g, (mul_inv_cancel_left _ _).symm, fun y' => ?_⟩
  have hyw : d.cw w (inFrame d.b (R.ι w y)) = M := by
    have h := R.at_w w y
    rw [hy] at h
    calc d.cw w (inFrame d.b (R.ι w y))
        = dZ d.n R.ζ⁻¹ * (dZ d.n R.ζ * d.cw w (inFrame d.b (R.ι w y))) := by
          rw [← Matrix.mul_assoc, Krd.dZ_inv_mul hζ0, Matrix.one_mul]
      _ = dZ d.n R.ζ⁻¹ * (dZ d.n R.ζ * M * dZ d.n R.ζ⁻¹ * dZ d.n R.ζ) := by rw [h]
      _ = M := by
          simp only [Matrix.mul_assoc]
          rw [Krd.dZ_inv_mul hζ0, Matrix.mul_one, ← Matrix.mul_assoc, Krd.dZ_inv_mul hζ0, Matrix.one_mul]
  refine comm_of d w _ _ ?_ (fun w' h => R.off_w w w' y' h) (R.off_f w y')
  have e1 : inFrame d.b (R.ι w y)⁻¹ * inFrame d.b (R.ι w y) = 1 := by
    rw [← inFrame_mul, inv_mul_cancel, inFrame_one]
  rw [inFrame_mul, cw_mul, ← hM, ← hyw, ← cw_mul, e1, cw_one]
