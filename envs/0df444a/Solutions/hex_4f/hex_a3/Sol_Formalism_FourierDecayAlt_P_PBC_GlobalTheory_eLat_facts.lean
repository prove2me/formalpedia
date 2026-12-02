-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.GlobalTheory.eLat_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:32.007752+00:00
-- url     : https://prove2.me/submissions/edcbd7c0-344c-40e8-9af8-3a348bcd6a4a

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_b3.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstNormRealNonneg
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_30.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCBlk
import Theorems.hex_61.hex_31.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_frame_facts
import Theorems.hex_eb.hex_09.Thm_Formalism_FourierDecayAlt_P_Cx2_frame_facts
import Theorems.hex_7c.hex_54.Thm_Formalism_FourierDecayAlt_P_euclidean_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC Formalism.FourierDecayAlt.P.PBC.GlobalTheory
open Formalism.FourierDecayAlt Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace Formalism.FourierDecayAlt.P.PBC.GlobalTheory
theorem _root_.solution (g : ℕ) (hg : 0 < g) (ν : ℤ) (s : ℕ) :
    ∃ _ : DiscreteTopology (J.eLat E (S6.perLat E g ν s) 1), IsZLattice ℝ (J.eLat E (S6.perLat E g ν s) 1) := by
  obtain ⟨hd, hs⟩ := frame_facts (E := E) g hg ν s
  obtain ⟨hd', hs', -⟩ := Formalism.FourierDecayAlt.P.euclidean_frame E _ 1 hd hs
  exact ⟨hd', ⟨hs'⟩⟩
end Formalism.FourierDecayAlt.P.PBC.GlobalTheory
