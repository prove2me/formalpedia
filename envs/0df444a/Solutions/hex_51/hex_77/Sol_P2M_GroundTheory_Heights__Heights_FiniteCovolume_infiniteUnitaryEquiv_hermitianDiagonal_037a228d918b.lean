-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_infiniteUnitaryEquiv_hermitianDiagonal_037a228d918b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T14:34:52.119169+00:00
-- url     : https://prove2.me/submissions/86b8a26e-a0bc-4acc-9ebe-547a830309e8

import Mathlib
import Definitions.hex_81.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicSplit
import Definitions.hex_92.hex_7b.Def_GroundTheory_HeightsAndTheta_Theta_RealPlace
import Definitions.hex_a6.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchimedeanUnitaryEquiv
import Theorems.hex_e0.hex_16.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_hermitianDiagonal_fst_16ec1b55fa34
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution (h : HermitianForm F E W) (v : Basis ι E W)
    (γ : h.unitaryGroup) :
    infiniteUnitaryEquiv h v (adeleSplit h v (hermitianDiagonal h v γ)).1 = archEmbed h v γ := by
  apply Subtype.ext
  funext w
  apply Units.ext
  ext i j
  have hx := adeleSplit_hermitianDiagonal_fst h v γ i j
  change completionTensorEquiv ((placeAboveEquiv (F := F) (E := E)).symm w)
      (tensorMap E (Pi.evalAlgHom F (fun u : InfinitePlace F => u.Completion)
          ((placeAboveEquiv (F := F) (E := E)).symm w))
        (tensorMap E (infiniteAdeleRingEquivPi F : InfiniteAdeleRing F →ₐ[F] _)
          ((((adeleSplit h v (hermitianDiagonal h v γ)).1 : GL ι (InfiniteAdeleRing F ⊗[F] E)) :
            Matrix ι ι (InfiniteAdeleRing F ⊗[F] E)) i j))) =
    w.embedding (((unitaryGroupEquivMatrix h v γ : GL ι E) : Matrix ι ι E) i j)
  rw [hx, tensorMap_tmul, tensorMap_tmul, map_one, map_one,
    ← Algebra.TensorProduct.includeRight_apply, completionTensorEquiv_includeRight,
    ← placeAboveEquiv_apply, Equiv.apply_symm_apply]
end GroundTheory.Heights₂.Heights.FiniteCovolume
