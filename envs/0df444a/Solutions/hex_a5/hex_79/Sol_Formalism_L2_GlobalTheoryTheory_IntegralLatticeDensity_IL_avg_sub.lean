-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.avg_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:07:10.804713+00:00
-- url     : https://prove2.me/submissions/92448c8b-f178-43ba-8c4a-da5af1f677ee

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_ab.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_unionFd_fd
import Theorems.hex_f6.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_lint_unionFd
import Theorems.hex_5c.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_vol_unionFd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
theorem _root_.solution {M La : AddSubgroup (VC D N N')} [Countable La] [Countable M] (hle : M ≤ La)
    [Finite (La ⧸ M.addSubgroupOf La)] {s t : Set (VC D N N')}
    (hs : IsAddFundamentalDomain La s volume) (ht : IsAddFundamentalDomain M t volume)
    (f : VC D N N' → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfc : Continuous f)
    (hper : ∀ g ∈ La, ∀ x, f (x + g) = f x) :
    ⨍ x in t, f x = ⨍ x in s, f x := by
  haveI := Fintype.ofFinite (La ⧸ M.addSubgroupOf La)
  set k := Fintype.card (La ⧸ M.addSubgroupOf La)
  have hk : k ≠ 0 := Fintype.card_ne_zero
  have ht' := unionFd_fd hle hs
  have hperL : ∀ g : La, ∀ x, ENNReal.ofReal (f (g +ᵥ x)) = ENNReal.ofReal (f x) := by
    intro g x; rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm, hper g g.2]
  have hperM : ∀ g : M, ∀ x, ENNReal.ofReal (f (g +ᵥ x)) = ENNReal.ofReal (f x) := by
    intro g x; rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm, hper g (hle g.2)]
  have hint : ∀ u : Set (VC D N N'), ∫ x in u, f x = (∫⁻ x in u, ENNReal.ofReal (f x)).toReal := by
    intro u
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hfc.aestronglyMeasurable
  have hL : ∫⁻ x in t, ENNReal.ofReal (f x) = (k : ℝ≥0∞) * ∫⁻ x in s, ENNReal.ofReal (f x) := by
    rw [ht.setLIntegral_eq ht' _ hperM, lint_unionFd hs _ hperL]
  have hV : volume t = (k : ℝ≥0∞) * volume s := by
    rw [ht.measure_eq ht', vol_unionFd hs]
  rw [setAverage_eq, setAverage_eq, hint, hint, hL, Measure.real, Measure.real, hV,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, smul_eq_mul, smul_eq_mul]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mul_inv]
  field_simp
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
