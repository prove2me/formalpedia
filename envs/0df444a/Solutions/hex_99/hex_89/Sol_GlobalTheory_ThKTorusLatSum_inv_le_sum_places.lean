-- Prove2me | solution 1 for GlobalTheory.ThKTorusLatSum.inv_le_sum_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:25:38.017869+00:00
-- url     : https://prove2.me/submissions/0c038e03-ec61-4c41-912d-9a67ce729300

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_52.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBound
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_ThKTorusLatSum_exists_one_le_place
import Theorems.hex_8b.hex_05.Thm_GlobalTheory_ThKTorusLatSum_place_natCast_mul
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorusLatSum
open mixedEmbedding
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThKTorusLatSum
theorem _root_.solution (m : ℕ) (hm : 1 ≤ m) (x : F) (hint : IsIntegral ℤ ((m : F) * x)) (h0 : x ≠ 0) :
    (m : ℝ)⁻¹ ≤ ∑ w : InfinitePlace F, w x := by
  have hm0 : (m : F) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  obtain ⟨w, hw⟩ := exists_one_le_place _ hint (mul_ne_zero hm0 h0)
  rw [place_natCast_mul, mul_comm] at hw
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  calc (m : ℝ)⁻¹ ≤ w x := by rw [inv_le_iff_one_le_mul₀ hmpos]; exact hw
    _ ≤ _ := Finset.single_le_sum (f := fun w : InfinitePlace F => w x) (fun w _ => apply_nonneg w x) (Finset.mem_univ w)
end GlobalTheory.ThKTorusLatSum
