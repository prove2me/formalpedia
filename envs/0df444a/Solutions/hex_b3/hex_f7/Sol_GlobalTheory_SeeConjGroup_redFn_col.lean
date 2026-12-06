-- Prove2me | solution 1 for GlobalTheory.SeeConjGroup.redFn_col
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:00:00.898987+00:00
-- url     : https://prove2.me/submissions/97a77277-e917-4fa3-95de-8a6ff9977e91

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueCoordinatesInFrameLinearStabiliserStatement
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_7b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionMemUnipSymOfFlagCongruences
import Theorems.hex_02.hex_39.Thm_GlobalTheory_T_residueCoordinatesInFrame_linear_stabiliser

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeeConjGroup
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
theorem solution {β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} {Λ : Submodule (𝓞 E) (Fin n → E)}
    (hβ : IsFrame β Λ) (PP : Pl E) (M : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hM : M ∈ St β)
    (w : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) (j : Fin n) (hw : w ∈ Formalism.L2.Herm.hatL (F := F) Λ)
    (hwr : redV β PP w = Pi.single j 1) (A : Set (Fin n))
    (hmem : (M.val - 1) *ᵥ w ∈ Formalism.L2.Herm.hatL (F := F) Λ ∧
      redV β PP ((M.val - 1) *ᵥ w) ∈ Submodule.pi {q | q ∉ A} (fun _ => (⊥ : Submodule (kP PP) (kP PP)))) :
    ∀ q, q ∉ A → ((redFn β PP M : GL (Fin n) (kP PP)) : Matrix (Fin n) (Fin n) (kP PP)) q j = if q = j then 1 else 0 := by
  obtain ⟨hadd, -, hMv⟩ := GlobalTheory.T.residueCoordinatesInFrame_linear_stabiliser β Λ hβ PP
  intro q hq
  have e1 : (M.val - 1) *ᵥ w + w = (M : Matrix (Fin n) (Fin n) _) *ᵥ w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
  have e2 := hMv M hM w hw
  rw [← e1, hadd _ hmem.1 _ hw, hwr, Matrix.mulVec_single_one] at e2
  have e3 := congrFun e2 q
  have h0 : redV β PP ((M.val - 1) *ᵥ w) q = 0 := by
    have := (Submodule.mem_pi.1 hmem.2) q hq
    simpa using this
  rw [Pi.add_apply, h0, zero_add, Pi.single_apply] at e3
  exact e3.symm
