-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_chartRes_surjective_353a2beed5a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:08:56.355211+00:00
-- url     : https://prove2.me/submissions/91b7e2d5-a84e-420e-a32d-42dea23bbec5

import Mathlib
import Definitions.hex_43.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfParts
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts modVec resImage residue ResField)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
variable (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]
variable (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
include hc
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
theorem _root_.solution (c₁ : ∀ k, ι k) (hv : ∀ k, modVec S y c p ⟨k, c₁ k⟩ ≠ 0) :
    Function.Surjective (chartRes y c p hc c₁ hv) := by
  have hle : chartRingOver S (modVec S y c p) c₁ ≤
      (resAlg y c p c₁ (chart_le y c p hc c₁ hv)).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨q, rfl⟩
    exact (AlgHom.mem_range _).mpr ⟨⟨_, ratio_mem y c₁ q⟩, resAlg_ratio y c p hc c₁ hv q⟩
  rintro ⟨t, ht⟩
  obtain ⟨a, ha⟩ := (AlgHom.mem_range _).mp (hle ht)
  exact ⟨a, Subtype.ext ha⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
