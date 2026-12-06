-- Prove2me | solution 2 for GlobalTheory.TorCompact.continuous_swapE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:34.801071+00:00
-- url     : https://prove2.me/submissions/7d51e11f-45cf-491a-8aa8-587ea4497e0a

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneSmallMultiplesByCocompactSubgroup
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAlgebraAdelicLatticeProof
import Definitions.hex_3d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FieldAdelicUnitTranslateBoundedOfSmallMultiples
import Definitions.hex_b7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneBoundedOfUnitBoundedOfAdelicLattice
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolume
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
namespace GlobalTheory.TorCompact
theorem _root_.solution (P : PPol σ r) :
    @Continuous _ _ (Formalism.BasicNotions.tensTopL (F := F) (E := Fld P) (AF F)) (topTens (F := F) (E := Fld P) (AF F))
      (swapE P) := by
  letI : Algebra (AF F) (Fld P ⊗[F] AF F) := Algebra.TensorProduct.rightAlgebra
  letI : TopologicalSpace (Fld P ⊗[F] AF F) := Formalism.BasicNotions.tensTopL (F := F) (E := Fld P) (AF F)
  haveI : IsModuleTopology (AF F) (Fld P ⊗[F] AF F) := ⟨rfl⟩
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] Fld P) := ⟨rfl⟩
  haveI : ContinuousAdd (AF F ⊗[F] Fld P) := ModuleTopology.continuousAdd (AF F) (AF F ⊗[F] Fld P)
  haveI : ContinuousSMul (AF F) (AF F ⊗[F] Fld P) := ModuleTopology.continuousSMul (AF F) (AF F ⊗[F] Fld P)
  let f : (Fld P ⊗[F] AF F) →ₗ[AF F] (AF F ⊗[F] Fld P) :=
    { toFun := swapE P
      map_add' := map_add _
      map_smul' := fun c u => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1 }
  exact IsModuleTopology.continuous_of_linearMap f
end GlobalTheory.TorCompact
