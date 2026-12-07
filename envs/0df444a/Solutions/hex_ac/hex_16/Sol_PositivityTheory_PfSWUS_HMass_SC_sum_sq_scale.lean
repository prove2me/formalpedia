-- Prove2me | solution 1 for PositivityTheory.PfSWUS.HMass.SC.sum_sq_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:50:47.573145+00:00
-- url     : https://prove2.me/submissions/d708ef16-eadc-47fb-8c0e-38c61f658888

import Definitions.hex_c2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_OneVecBinaryMassOf
import Definitions.hex_03.hex_e6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteFieldQuadraticFormPointCount
import Definitions.hex_04.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SharpCount
import Theorems.hex_e6.hex_2b.Thm_PositivityTheory_PfSWUS_HMass_SC_sum_sq_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HMass PositivityTheory.PfSWUS.HMass.SC
open GlobalTheory.CompanionTheory.SW.QuadricCount
variable {k : Type} [Field k] [Fintype k] [DecidableEq k]
namespace PositivityTheory.PfSWUS.HMass.SC
theorem _root_.solution (hF : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (a t : k) (ha : a ≠ 0)
    (ht : t ≠ 0) :
    ∑ y : k, ψ (t * a * y ^ 2) = (quadraticChar k t : ℂ) * ∑ y : k, ψ (a * y ^ 2) := by
  rw [sum_sq_eq hF ψ hψ (t * a) (mul_ne_zero ht ha), sum_sq_eq hF ψ hψ a ha, Finset.mul_sum]
  have hsq : (quadraticChar k t : ℂ) * quadraticChar k t = 1 := by
    have := quadraticChar_sq_one ht
    rw [sq] at this
    exact_mod_cast this
  refine Fintype.sum_equiv (Equiv.mulLeft₀ t ht) _ _ (fun u => ?_)
  show (quadraticChar k u : ℂ) * ψ (t * a * u) =
    (quadraticChar k t : ℂ) * ((quadraticChar k (t * u) : ℂ) * ψ (a * (t * u)))
  have hm : quadraticChar k (t * u) = quadraticChar k t * quadraticChar k u := map_mul _ _ _
  rw [show a * (t * u) = t * a * u by ring, hm]
  push_cast
  linear_combination (-(quadraticChar k u : ℂ) * ψ (t * a * u)) * hsq
end PositivityTheory.PfSWUS.HMass.SC
