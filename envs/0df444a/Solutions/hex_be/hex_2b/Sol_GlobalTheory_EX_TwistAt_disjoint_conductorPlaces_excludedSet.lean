-- Prove2me | solution 1 for GlobalTheory.EX.TwistAt.disjoint_conductorPlaces_excludedSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:59:55.716367+00:00
-- url     : https://prove2.me/submissions/4680a3cf-5e86-46fe-8fa6-3466579b7fb0

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointConductorPlacesExcludedSet
import Theorems.hex_3a.hex_a1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodPairSystems_TwGoodAt_goodTw
import Theorems.hex_49.hex_05.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodPairSystems_TwistedPlaceSettings_inW1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.EX
namespace TwistAt
theorem _root_.solution {L : SizeData₂ D} {nch : NChoice D} {xd : ThData D} {v0 : HeightOneSpectrum (𝓞 D.host.F)}
    {rep : ClassGroup (𝓞 D.host.K) → Ideal (𝓞 D.host.K)} (h : TwistAt L nch xd v0 rep) {w : D.what₂.places.Pl}
    (hw : D.what₂.muAt w ≠ D.what₂.mu0) : D.ntw.NonzeroIndexPlace (nch.twI w) ∧ Disjoint (nch.Q w) (D.ntw.S0 (nch.twI w)) := by
  classical
  obtain ⟨⟨N0, hN⟩, hall⟩ := h.2.1
  have hg := hall N0 hN
  obtain ⟨S, hS⟩ := hg.goodTw hw
  exact ⟨hg.1.1.inW1 hw, (Finset.disjoint_union_right.1 hS.1.2.1).1⟩
end TwistAt
end GlobalTheory.EX
