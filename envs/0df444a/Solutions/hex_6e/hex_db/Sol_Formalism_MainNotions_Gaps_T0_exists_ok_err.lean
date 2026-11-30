-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.exists_ok_err
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:25:05.408886+00:00
-- url     : https://prove2.me/submissions/cf6999d3-7473-4254-9b9f-1671419c618f

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Theorems.hex_42.hex_89.Thm_Formalism_MainNotions_Gaps_T0_triv_ok
import Theorems.hex_ba.hex_22.Thm_Formalism_MainNotions_Gaps_T0_triv_err

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T e : ℕ)
    (la : HeightOneSpectrum (𝓞 B.KO)) (hL : InLat X ka la S wL wF T)
    (hle : ThW X S ka wL wF T la ≤ MW X ka la) :
    ∃ L : LocDat X ka la, L.Ok S wL wF T e ∧ ∀ c : ℝ, L.err T c =
      ((Module.length (X.Ol la)
        (↥(MW X ka la) ⧸ (ThW X S ka wL wF T la).comap (MW X ka la).subtype)).toNat : ℝ) := by

  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.Ol la)
  exact ⟨trivDat X S ka wL wF T la ϖ, triv_ok X S ka wL wF T e la ϖ hϖ hL hle,
    fun c => triv_err X S ka wL wF T la ϖ c⟩
end Formalism.MainNotions.Gaps.T0
