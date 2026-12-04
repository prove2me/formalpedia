-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLB.wCell_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:13:35.390147+00:00
-- url     : https://prove2.me/submissions/4e2edd10-2ad8-454e-9f34-259db9ea13b1

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5a.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFacts
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_a6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVpic
import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Theorems.hex_53.hex_52.Thm_Formalism_FourierDecayAlt_P5_Rad_glev0
import Theorems.hex_7f.hex_9a.Thm_Formalism_FourierDecayAlt_P5_Rad_wCell_mem_omPlus
import Theorems.hex_97.hex_06.Thm_Formalism_FourierDecayAlt_P_CapelliUnderIntegral_glev0
import Theorems.hex_39.hex_ed.Thm_Formalism_FourierDecayAlt_P_CellSmoothness_glev0
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_5d.hex_53.Thm_Formalism_FourierDecayAlt_P_JFxB_glev0
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_04.hex_64.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_glev0
import Theorems.hex_cc.hex_c7.Thm_Formalism_FourierDecayAlt_P_Qx3_wlist_glev
import Theorems.hex_55.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx4_glev0
import Theorems.hex_2c.hex_86.Thm_Formalism_FourierDecayAlt_P_WordKeyIdentity_glev0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLB
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TLB
theorem _root_.solution {Pa : M.Par} (Bs : B.RealPlaceData Pa.k Pa.r Wp Wq) {x : (Fin Pa.r → ℂ) × Q.Mx Pa.k Pa.r}
    (hx : x ∈ Q.DomR Pa.k Pa.r Bs.z Bs.z') :
    Q.wCell Pa.k Pa.r (Fin.last Pa.r) x.1 * x.2 ∈ JF.Om Pa.k Pa.r Bs.z Bs.z' := by
  refine ⟨?_, P5.Rad.wCell_mem_omPlus Bs.z_mem Bs.z'_mem hx.1 hx.2.1 hx.2.2⟩
  have h1 : Q.wCell Pa.k Pa.r (Fin.last Pa.r) x.1 ∈ Q.Glev Pa.k Pa.r 0 := by
    unfold Q.wCell
    exact Qx3.wlist_glev hx.1 _
  exact (Qx5.Glev_mul h1 (Qx4.glev0 hx.2.1.1)).1
end Formalism.FourierDecayAlt.P.TLB
