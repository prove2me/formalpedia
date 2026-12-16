-- Prove2me | solution 2 for GlobalTheory.TwU.BaseComp.star_int
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:24:29.995959+00:00
-- url     : https://prove2.me/submissions/91b4c701-4f78-4130-ae4e-f0251e4fc875

import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_85.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeLatticeEqCompanionOfAdelicRep
import Definitions.hex_83.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLOneEqDual
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_5d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeTrueColumnBaseLatticeEqStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.BaseComp
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
theorem _root_.solution (r : 𝓞 E) : ∃ s : 𝓞 E, (s : E) = star (r : E) := by
  have hr : IsIntegral ℤ (r : E) := NumberField.RingOfIntegers.isIntegral_coe r
  refine ⟨⟨star (r : E), ?_⟩, rfl⟩
  exact hr.map (starRingEnd E).toIntAlgHom
