-- Prove2me | solution 1 for GlobalTheory.LatJet.jetBC_of_grothendieckDeformation_abelianDeRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:47:02.480358+00:00
-- url     : https://prove2.me/submissions/c457c72d-40f6-4a19-b7f0-f22fff4f4938

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_28.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingComplexEmbeddingStatement
import Definitions.hex_fb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackFirstStatement
import Definitions.hex_87.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackSecondStatement
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBaseChangeOfDeformation
import Theorems.hex_9b.hex_df.Thm_GlobalTheory_LatJet_family_bc
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_04.hex_40.Thm_GlobalTheory_T_jet_ring_complex_embedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult DividedPowers GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatJet
namespace GlobalTheory.LatJet
theorem _root_.solution : GlobalTheory.Published.GrothendieckDeformation → GlobalTheory.Published.AbelianDeRham → JetBC := by
  intro _ H E _ _ _ I _ 𝔠 φ L R _ _ _ σ n J J' X₀ δ₀ N Y T hT
  obtain ⟨p, m, hp, hδ, hN⟩ := hT
  obtain ⟨τ, hτ, hτdp⟩ := GlobalTheory.T.jet_ring_complex_embedding σ J J'
  obtain ⟨Y', q, hq, hδ'⟩ := family_bc H σ J J' Y hp m hδ hN τ hτ hτdp
  exact ⟨Y', τ, q, hτ, hq, hδ'⟩
end GlobalTheory.LatJet
