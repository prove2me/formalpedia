-- Prove2me | solution 1 for GroundTheory.Global.finiteModule_rpow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:57.520979+00:00
-- url     : https://prove2.me/submissions/e091ee3a-ca43-4f2c-a8a6-51a8024190b0

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Theorems.hex_c0.hex_1b.Thm_GroundTheory_Global_absNorm_asIdeal_pos
import Theorems.hex_5e.hex_c8.Thm_GroundTheory_Global_norm_finite_eq_rpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero
namespace GroundTheory.Global
theorem _root_.solution (x : IdeleGroup K) (σ : ℝ) :
    finiteModule x ^ σ = zetaWeight σ (ordFinsupp K x) := by
  classical
  have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦ ‖(x : 𝔸[K]).2 v‖) ⊆
      ((ordFinsupp K x).support : Set _) := by
    intro v hv
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    apply hv
    change ord v x = 0 at h
    show ‖(x : 𝔸[K]).2 v‖ = 1
    rw [norm_finite_eq_rpow, h, Int.cast_zero, neg_zero, Real.rpow_zero]
  rw [finiteModule, finprod_eq_prod_of_mulSupport_subset _ hsub, zetaWeight, Finsupp.prod,
    ← Real.finsetProd_rpow _ _ (fun v _ ↦ norm_nonneg _)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [norm_finite_eq_rpow, ← Real.rpow_mul (absNorm_asIdeal_pos v).le]
  change _ = _ ^ (-(σ * (ord v x : ℝ)))
  congr 1
  ring
end GroundTheory.Global
