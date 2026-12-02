-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchimedeanUnitaryEquiv_proof_25d4b4cbb279
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T14:36:05.223573+00:00
-- url     : https://prove2.me/submissions/72593b60-1bfc-4057-bd76-a9931a1540de

import Mathlib
import Definitions.hex_81.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicSplit
import Definitions.hex_92.hex_7b.Def_GroundTheory_HeightsAndTheta_Theta_RealPlace
import Definitions.hex_a6.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchimedeanUnitaryEquiv
import Theorems.hex_51.hex_77.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_infiniteUnitaryEquiv_hermitianDiagonal_037a228d918b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField NumberField.InfinitePlace GroundTheory.Automorphic GroundTheory.Heights₂.Theta Module Matrix
  Topology TensorProduct NumberField.InfinitePlace.Completion
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] tensorTopology isModuleTopology_tensor isTopologicalRing_tensor
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W] [Module E W]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
namespace ArchimedeanUnitaryEquiv
theorem _root_.solution (h : HermitianForm F E W) (v : Basis ι E W) :
    ArchimedeanUnitaryEquiv.Statement h v :=
  ⟨infiniteUnitaryEquiv h v, infiniteUnitaryEquiv_hermitianDiagonal h v⟩
end ArchimedeanUnitaryEquiv
end GroundTheory.Heights₂.Heights.FiniteCovolume
