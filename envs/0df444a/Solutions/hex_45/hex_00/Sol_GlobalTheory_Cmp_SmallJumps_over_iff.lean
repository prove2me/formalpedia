-- Prove2me | solution 1 for GlobalTheory.Cmp.SmallJumps.over_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:04:25.941518+00:00
-- url     : https://prove2.me/submissions/1990d882-d2da-41da-8f8e-d27e30fb69a9

import Mathlib
import Definitions.hex_79.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BlockSumMultiplicities
import Definitions.hex_90.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineAtPlaces
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Theorems.hex_01.hex_24.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CrystallineAtPlaces_embLL_sigmaOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cmp GlobalTheory.Cmp.SmallJumps
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.FrobeniusOrbits GlobalTheory.HTW Module
open GlobalTheory.IndefiniteRowSideFullHecke
variable (D : D7)
variable (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
namespace GlobalTheory.Cmp.SmallJumps
theorem _root_.solution (τ : BlockSumMultiplicities.Emb D i w hw) (g : D.R.GG) :
    BlockSumMultiplicities.Over D i w hw τ g ↔ CrystallineAtPlaces.Reads D i w hw τ g := by
  refine forall_congr' fun x => ⟨?_, fun h => ⟨_, h.symm, CrystallineAtPlaces.embLL_sigmaOf g x⟩⟩
  rintro ⟨y, h1, h2⟩
  have : y = D.embE (D.host.sigmaOf g x) :=
    D.what₂.embLL.injective (h2.trans (CrystallineAtPlaces.embLL_sigmaOf g x).symm)
  rw [← this, h1]
end GlobalTheory.Cmp.SmallJumps
