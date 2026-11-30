-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.qcoreLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T13:37:14.144857+00:00
-- url     : https://prove2.me/submissions/dbcca5e6-d4e1-43de-a649-4c19e8da7436

import Definitions.hex_9a.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreH
import Definitions.hex_33.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QuotShiftPf
import Definitions.hex_3c.hex_58.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_FreeQuotPf
import Definitions.hex_a2.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_LocalLengthAverage
import Definitions.hex_53.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreLocalPf
import Theorems.hex_75.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_LocalLengthAverage_average
import Theorems.hex_a6.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_LocalLengthAverage_lenW_bound
import Theorems.hex_7c.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_LocalQuotientRank_detCT_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open NumberField IsDedekindDomain Module
namespace ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
theorem _root_.solution : QCoreLocalStatement := by
  intro hLD hQL K K₁ V _ _ _ _ _ _ _ _ _ _ M hM hspan W θ hθ c hc be s hbe hs hint
  refine ⟨LocalQuotientRank.detCT_ne_zero (M := M) (hM := hM) (hspan := hspan) (W := W)
    (θ := θ) (hθ := hθ) (c := c) (hc := hc), ?_⟩
  intro la
  obtain ⟨ℓ, hℓ, hle⟩ := LocalLengthAverage.average (la := la)
    (L := lenLa la (QuotMW M W ⧸ Submodule.span (𝓞 K)
      (Set.range fun j => (Submodule.Quotient.mk (θ j) : QuotMW M W))))
    (D := detCT c θ) (t := fun w => ∑ i, s i w)
    (ρ := Module.finrank (𝓞 K) (QuotMW M W)) (B := be la) (by
      intro w hw

      obtain ⟨n, hn, hnle⟩ := LocalLengthAverage.lenW_bound (hL := hQL) (M := M) (hM := hM)
        (hspan := hspan) (W := W) (θ := θ) (hθ := hθ) (c := c) (hc := hc) (w := w)
        (s := fun i => s i w) (β := (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) * be la)
        (hint := fun i m hm hne => hint la w hw i m hm hne)
      refine ⟨n, ?_, ?_⟩
      · rw [← hLD K K₁ V M hM hspan W θ la w hw]
        exact hn
      · simpa only using hnle)
  refine ⟨ℓ, hℓ, ?_⟩
  simpa only [nnFun] using hle
end ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
