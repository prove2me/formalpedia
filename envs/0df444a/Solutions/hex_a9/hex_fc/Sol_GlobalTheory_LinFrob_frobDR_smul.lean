-- Prove2me | solution 1 for GlobalTheory.LinFrob.frobDR_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T15:18:58.127697+00:00
-- url     : https://prove2.me/submissions/4aac3b33-a50e-4aca-9664-864cc3b879ce

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_52.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasicoherentHomFromAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_91.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackDeRhamMapExists
import Theorems.hex_2d.hex_fd.Thm_GlobalTheory_ConjSeq_frobR_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.DeRham GlobalTheory.DeRhamSheaf
open GlobalTheory GlobalTheory.LinFrob
open GlobalTheory.Twist GlobalTheory.ConjSeq
namespace GlobalTheory.LinFrob
theorem _root_.solution (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (hR : (p : R) = 0)
    {A : Over (Sp R)} [GrpObj A] (r : R) (c : primDR A) :
    frobDR p R hR A (r • c) = r ^ p • frobDR p R hR A c := by
  rw [LinearMap.map_smulₛₗ, frobR_apply]
end GlobalTheory.LinFrob
