-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.near_opT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:53:28.093161+00:00
-- url     : https://prove2.me/submissions/b4921ee3-6b72-4eb1-aba9-647a1d939d61

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_f7.hex_b1.Thm_GlobalTheory_HWL_MatDecompl_NearM_mono
import Theorems.hex_8e.hex_29.Thm_GlobalTheory_HWL_MatDecompl_NearM_cancel
import Theorems.hex_46.hex_15.Thm_GlobalTheory_HWL_MatDecompl_NearM_mul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_81.hex_20.Thm_GlobalTheory_Decompl_Near_cancel
import Theorems.hex_a5.hex_e0.Thm_GlobalTheory_Decompl_Near_mono
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
namespace GlobalTheory.HWL.MatDecompl
theorem _root_.solution {τ : A} (hτ : ι τ = t) (ht : IsUnit t) (hp : 2 ≤ p) {φ : R →+* R}
    (h3 : ∀ m x, Near ι p t m x → Near ι p t (p * m) (φ x)) {K : ℕ} {X Y : Matrix n n R}
    (hX : NearM ι p t 0 (t ^ K • X)) (hY : NearM ι p t 0 (t ^ K • Y)) (k : ℕ) (Z : Matrix n n R)
    (hZ : NearM ι p t (k + (2 * K + 1)) Z) :
    NearM ι p t (k + 1 + (2 * K + 1)) (opT φ X Y Z) := by
  have h : NearM ι p t (p * (k + (2 * K + 1))) (φ.mapMatrix Z) := fun i j => h3 _ _ (hZ i j)
  have := (hX.mul h).mul hY
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add] at this
  exact NearM.cancel ht (k := K + K) (this.mono hτ (by nlinarith))
end GlobalTheory.HWL.MatDecompl
