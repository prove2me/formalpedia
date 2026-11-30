-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.wtot_finW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:32:44.165483+00:00
-- url     : https://prove2.me/submissions/c92ce15a-c7f2-4410-b476-77a4b2980954

import Definitions.hex_43.hex_59.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_LatDefs
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_30.hex_45.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_DerivativeKillsDegreeZero
import Theorems.hex_ba.hex_0f.Thm_Formalism_InvariantFactorPaths_L4_wtot_monomial
import Theorems.hex_fc.hex_dd.Thm_Formalism_InvariantFactorPaths_L4_wtX_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.GM.DimensionMonotonicity Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K s : ℕ}
variable (LL : Letters (K + 1)) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (c : ℤ)
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (hs : 1 ≤ s) (hv : LL.vec (Fin.last K) = true) (k0 : Fin q) (hk0 : K + 1 ≤ J k0)
    (hc : M k0 = ((c : ℤ) : WithTop ℤ))
    (G : GlW ℚ_[p] (MvPolynomial (Fin (K + 1) × Fin (s + 1)) ℚ_[p]) (s + 1))
    (hcomp : ∀ μ x m, coeff m (G.comp μ x) = if wtX LL c m = μ then coeff m x else 0) :
    G.FinW (Wtot p LL J M (Fin.last s)) := by
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-dEarly LL) (2 * dEarly LL + c), ?_⟩
  intro x hx μ hμ
  by_contra hne
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hne)
  have h1 := hcomp μ x m
  have hcm : coeff m (G.comp μ x) ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  by_cases hw : wtX LL c m = μ
  · rw [if_pos hw] at h1
    have hmx : m ∈ x.support := MvPolynomial.mem_support_iff.2 (by rwa [h1] at hcm)
    obtain ⟨o, ho, hmd⟩ := wtot_monomial LL J M c hs hv k0 hk0 hc x hx m hmx
    apply hμ
    rw [Fintype.mem_piFinset]
    intro i
    have r := wtX_range LL c hv m o ho hmd i
    rw [hw] at r
    exact Finset.mem_Icc.2 r
  · rw [if_neg hw] at h1
    exact hcm h1
end Formalism.InvariantFactorPaths.L4
