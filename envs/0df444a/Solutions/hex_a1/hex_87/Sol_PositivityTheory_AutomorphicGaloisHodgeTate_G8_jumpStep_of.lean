-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.jumpStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:31:24.794296+00:00
-- url     : https://prove2.me/submissions/5e11aa75-e6c6-42be-b086-f936667655da

import Definitions.hex_36.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_Leaves
import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open UpperTheory.Gal.Int.Geo GlobalTheory.WeilDeligne GlobalTheory.HeckeGal
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution (hJ : JumpCore) (hC : CrysStep) : JumpStep := by
  intro E Ω _ _ _ _ _ l _ ι H θ hN dd ρ hc hP w hw hG P AI hT A hA O _ _ _ Bw hj τ LL' τ' hτ
  obtain ⟨ρ₀, hM, hGr⟩ := id hP
  obtain ⟨C, hO, -⟩ := id hG
  obtain ⟨J, h1, h2⟩ := hJ E Ω l ι H θ hN dd ρ₀ ρ hM hGr w hG P AI hT A hA O Bw hj
    (hC E Ω l H θ hN dd ρ hc hP w hw C hO P AI hT A hA O Bw hj) τ LL' τ' hτ
  exact ⟨J, h1, fun j ⟨b, hb, ho⟩ => hb ▸ h2 b ho⟩
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
