-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pol_indep_820440fd1a6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T04:50:18.271001+00:00
-- url     : https://prove2.me/submissions/091059a0-8145-49bc-a849-0bb20f7d5dea

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Theorems.hex_b8.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_specAll_pivotMinor_c91c9c018f7c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
theorem _root_.solution (F : Type) [Field F] (Ψ : Type) (n : ℕ) :
    AlgebraicIndependent F (fun q : PivotIdxLe Ψ n => pivotMinor (genMatPol F Ψ n q.1) q.2.1 q.2.2.1) := by
  refine AlgebraicIndependent.of_comp (aeval (specAll F Ψ n)) ?_
  have hfun : ⇑(aeval (specAll F Ψ n)) ∘
        (fun q : PivotIdxLe Ψ n => pivotMinor (genMatPol F Ψ n q.1) q.2.1 q.2.2.1) =
      ⇑(IsScalarTower.toAlgHom F (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n)) ∘
        ((X : Ψ × Fin n × Fin n → MvPolynomial (Ψ × Fin n × Fin n) F) ∘
          fun q : PivotIdxLe Ψ n => (q.1, Fin.castLE (Nat.sub_le n 1) q.2.1, q.2.2.1)) := by
    funext q
    exact specAll_pivotMinor F Ψ n q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [hfun]
  refine AlgebraicIndependent.map' ?_ (IsFractionRing.injective _ _)
  refine (algebraicIndependent_X _ F).comp _ ?_
  rintro ⟨τ, a, b, hb⟩ ⟨τ', a', b', hb'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have h1' : a = a' := Fin.ext (by simpa using congrArg Fin.val h1)
  subst h0 h1' h2
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
