-- Prove2me | solution 1 for GroundTheory.Global.zetaWeight_eq_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:07.464757+00:00
-- url     : https://prove2.me/submissions/a8ec0821-df7f-45e4-aaa8-a4f35f167339

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite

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
theorem _root_.solution {σ : ℝ} {k : HeightOneSpectrum (𝓞 K) →₀ ℤ} (hk : ∀ v, 0 ≤ k v) :
    zetaWeight σ k = ((Ideal.absNorm (idealOfExponents k) : ℝ) ^ σ)⁻¹ := by
  rw [idealOfExponents, Finsupp.prod, map_prod, Nat.cast_prod, zetaWeight, Finsupp.prod,
    ← Real.finsetProd_rpow _ _ (fun v _ ↦ Nat.cast_nonneg _), ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hkv : (((k v).toNat : ℕ) : ℝ) = (k v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hk v)
  rw [map_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_neg (Nat.cast_nonneg _), hkv]
  congr 1
  ring
end GroundTheory.Global
