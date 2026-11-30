-- Prove2me | solution 1 for GlobalTheory.CM.Test.existsUnique_isCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:53:42.043986+00:00
-- url     : https://prove2.me/submissions/f706f982-b6b6-4e2c-aecd-b9b12055140b

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Theorems.hex_9b.hex_6e.Thm_GlobalTheory_PureType_exists_tangent_over
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CM.Test
theorem _root_.solution {P : Out.PolAV (Sp (𝓞 K))} (F : GenFib P) {u : epsR (𝓞 K) ⟶ P.A} (hu : IsTangent u) :
    ∃! c, F.IsCoord u c := by
  unfold GenFib.IsCoord
  have hfib : F.P₀.g = P.g ∧ IsGrpPullback F.P₀.A P.A (spMap (algebraMap (𝓞 K) K)) F.φ ∧
      LBIso (P.L.pull F.φ) F.P₀.L := F.fib
  obtain ⟨-, hpb, -⟩ := hfib
  have hpb' : IsPullback F.φ F.P₀.A.hom P.A.hom (spMap (algebraMap (𝓞 K) K)) := hpb.1
  obtain ⟨v', hv', hvo⟩ := GlobalTheory.PureType.exists_tangent_over (algebraMap (𝓞 K) K) hpb hu
  have huniq : ∀ w : epsR K ⟶ F.P₀.A, IsVecOver (algebraMap (𝓞 K) K) F.φ u w → w = v' := by
    intro w hw
    apply Over.OverMorphism.ext
    apply hpb'.hom_ext
    · exact Eq.trans hw hvo.symm
    · rw [Over.w w, Over.w v']
  have hb : (∀ i, IsTangent (F.v i)) ∧ ∀ w, IsTangent w → ∃! c, IsLieComb c F.v w := F.basis
  obtain ⟨c, hc, hcu⟩ := hb.2 v' hv'
  refine ⟨c, ⟨hu, v', hvo, hc⟩, ?_⟩
  rintro c' ⟨-, w, hw, hc'⟩
  rw [huniq w hw] at hc'
  exact hcu c' hc'
end GlobalTheory.CM.Test
