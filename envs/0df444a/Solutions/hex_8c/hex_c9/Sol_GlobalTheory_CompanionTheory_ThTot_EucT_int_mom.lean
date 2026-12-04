-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTot.EucT.int_mom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:30:48.226861+00:00
-- url     : https://prove2.me/submissions/dc80a054-7c4a-4e99-b469-601131e7b620

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_86.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal
import Theorems.hex_94.hex_f0.Thm_GlobalTheory_CompanionTheory_ThTot_EucT_integrable_gauss
import Theorems.hex_67.hex_cf.Thm_GlobalTheory_CompanionTheory_ThTot_EucT_pow_abs_le
import Theorems.hex_e1.hex_18.Thm_GlobalTheory_CompanionTheory_ThTot_EucT_abs_le_op
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.EucT
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
namespace GlobalTheory.CompanionTheory.ThTot.EucT
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (lam : Measure Z) [lam.IsAddHaarMeasure]
    (f : Z → E) (hf : Continuous f) (K a : ℝ) (ha : 0 < a) (hK : 0 ≤ K)
    (hb : ∀ z, ‖f z‖ ≤ K * Real.exp (-a * ‖z‖ ^ 2)) (ℓ : Z →L[ℝ] ℝ) (n : ℕ) :
    Integrable (fun z => (ℓ z) ^ n • f z) lam := by
  have hi := (integrable_gauss lam a ‖ℓ‖ ha).const_mul (K * (n.factorial : ℝ))
  refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  have h1 : |ℓ z| ^ n ≤ (n.factorial : ℝ) * Real.exp (‖ℓ‖ * ‖z‖) :=
    (pow_abs_le _ n).trans (by gcongr; exact abs_le_op ℓ z)
  calc |ℓ z| ^ n * ‖f z‖ ≤ ((n.factorial : ℝ) * Real.exp (‖ℓ‖ * ‖z‖)) * (K * Real.exp (-a * ‖z‖ ^ 2)) := by
        gcongr
        exact hb z
    _ = K * (n.factorial : ℝ) * Real.exp (‖ℓ‖ * ‖z‖ - a * ‖z‖ ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul_eq_neg_mul]; ring
end GlobalTheory.CompanionTheory.ThTot.EucT
