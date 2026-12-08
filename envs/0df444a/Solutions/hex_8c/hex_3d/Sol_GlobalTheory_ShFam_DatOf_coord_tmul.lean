-- Prove2me | solution 1 for GlobalTheory.ShFam.DatOf.coord_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T17:07:42.91807+00:00
-- url     : https://prove2.me/submissions/9a3c8ef0-1a20-4382-a7db-5d71576f8b8b

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_82.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemBase
import Theorems.hex_65.hex_32.Thm_Formalism_L2_Pj_DatLin_theta_tmul
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.DatOf
open NumberField Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.Pj.DatLin
open scoped TensorProduct Pointwise nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ComplexConjugate Matrix
attribute [local instance] Classical.propDecidable
attribute [local semireducible] coord

namespace GlobalTheory.ShFam.DatOf
theorem _root_.solution (D : D7) (S : HSpace D.host.E) (x : ℝ) (v : lat D S) :
    coord D S (x ⊗ₜ v) = fun (τ : cmTypeOfSqrt D) i => (x : ℂ) * (τ : D.host.E →+* ℂ) (S.frame.repr v i) :=
  theta_tmul _ _ _ x v
end GlobalTheory.ShFam.DatOf
