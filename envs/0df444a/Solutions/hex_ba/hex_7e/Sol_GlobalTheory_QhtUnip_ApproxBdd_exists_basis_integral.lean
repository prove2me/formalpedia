-- Prove2me | solution 1 for GlobalTheory.QhtUnip.ApproxBdd.exists_basis_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:30:36.091878+00:00
-- url     : https://prove2.me/submissions/2f28d800-9646-452d-ab3b-1fad93d17e9d

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_fe.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesModGlobalElements
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.ApproxBdd
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.QhtUnip.ApproxBdd
theorem _root_.solution :
    ∃ b : Module.Basis (Fin (Module.finrank F E)) F E, ∀ i, IsIntegral ℤ (b i) := by
  let b0 := Module.finBasis F E
  have h : ∀ i, ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ (m • b0 i) := fun i => by
    obtain ⟨m, hm, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
      (Algebra.IsAlgebraic.isAlgebraic (b0 i))).exists_integral_multiple
    exact ⟨m, hm, hi⟩
  choose m hm hi using h
  refine ⟨b0.isUnitSMul (w := fun i => (m i : F)) fun i => ?_, fun i => ?_⟩
  · exact isUnit_iff_ne_zero.2 (by exact_mod_cast hm i)
  · rw [Module.Basis.isUnitSMul_apply, Int.cast_smul_eq_zsmul]
    exact hi i
end GlobalTheory.QhtUnip.ApproxBdd
