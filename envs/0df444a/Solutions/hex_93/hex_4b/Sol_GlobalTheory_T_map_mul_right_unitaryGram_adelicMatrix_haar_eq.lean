-- Prove2me | solution 1 for GlobalTheory.T.map_mul_right_unitaryGram_adelicMatrix_haar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T13:57:10.236739+00:00
-- url     : https://prove2.me/submissions/b703d888-ed52-4c80-9ae2-aa2650ad6bdb

import Mathlib
import Definitions.hex_74.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryGramAdelicMatrixHaarEq
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_d6.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryGramAdelicMatrixHaarEqStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_3f.hex_0c.Thm_GlobalTheory_mul_unitary_map_haar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (N m : ℕ) (K : Matrix (Fin N) (Fin N) D.host.E), (∀ a b, D.sp.cm.sig (K b a) = K a b) → K.det ≠ 0 → ∀ (g : HA (AF D.host.F) D.sp.cm.sig K) (μ : Measure (Mx D m N)), μ.IsAddHaarMeasure → μ.map (fun x : Mx D m N => (HMul.hMul (x : Matrix (Fin m) (Fin N) (AE D)) ((HA.mat (AF D.host.F) D.sp.cm.sig K g).1 : Matrix (Fin N) (Fin N) (AE D)) : Mx D m N)) = μ := by
  first | exact @GlobalTheory.mul_unitary_map_haar | exact GlobalTheory.mul_unitary_map_haar | (intros; apply GlobalTheory.mul_unitary_map_haar <;> assumption)
end _root_.GlobalTheory.T
