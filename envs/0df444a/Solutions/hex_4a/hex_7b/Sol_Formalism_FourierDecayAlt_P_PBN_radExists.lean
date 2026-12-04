-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBN.radExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:31:25.764022+00:00
-- url     : https://prove2.me/submissions/4135d466-d28b-469a-9a9c-14d6fc774e96

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_ae.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbJConvCpt
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Theorems.hex_78.hex_5b.Thm_Formalism_FourierDecayAlt_P5_radJFExists
import Theorems.hex_47.hex_66.Thm_Formalism_FourierDecayAlt_P_TLB_nice_of_cpt
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBN
theorem _root_.solution {P : M.Par} (p : KB.Pl P Wp Wq) {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hF : KB.CptCoef p.T.base F) : ∃ Φ, Top.IsRadOf P p.T.base Φ F := by
  obtain ⟨ε, hε, hn⟩ := Formalism.FourierDecayAlt.P.TLB.nice_of_cpt hF
  obtain ⟨Φ, hΦ⟩ := Formalism.FourierDecayAlt.P5.radJFExists Wp Wq P p.T.base.z p.T.base.z' p.T.base.π p.T.base.π' p.T.base F
    p.hP rfl rfl rfl rfl ⟨hn.2.1, ε, hε, hn.2.2⟩
  exact ⟨Φ, hΦ⟩
end Formalism.FourierDecayAlt.P.PBN
