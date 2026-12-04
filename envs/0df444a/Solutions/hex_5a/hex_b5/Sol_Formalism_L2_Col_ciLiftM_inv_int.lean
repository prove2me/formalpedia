-- Prove2me | solution 1 for Formalism.L2.Col.ciLiftM_inv_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:51:50.998723+00:00
-- url     : https://prove2.me/submissions/a7819f99-1eb3-4124-904d-51b95467a67a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_f5.hex_41.Thm_Formalism_L2_Col_ciLiftO_det_notMem
import Theorems.hex_3c.hex_79.Thm_Formalism_L2_Col_ciLiftM_det
import Theorems.hex_ab.hex_2f.Thm_Formalism_L2_Col_ciLiftM_det_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (M : GL (Fin n) (𝓞 E ⧸ P.asIdeal)) (i j : Fin n) : IntAt P ((ciLiftM P M.1)⁻¹ i j) := by
  have hne : algebraMap (𝓞 E) E (ciLiftO P M.1).det ≠ 0 := by
    rw [← ciLiftM_det]
    exact ciLiftM_det_ne M
  have hd : IntAt P ((ciLiftM P M.1).det)⁻¹ := by
    rw [ciLiftM_det]
    refine ⟨1, (ciLiftO P M.1).det, ciLiftO_det_notMem M, ?_⟩
    rw [map_one]
    exact mul_inv_cancel₀ hne
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine hd.mul ?_
  rw [ciLiftM, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact IntAt.coe P _
end Formalism.L2.Col
