-- Prove2me | solution 1 for GlobalTheory.SplitStabFrame.unitary_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:33:12.708125+00:00
-- url     : https://prove2.me/submissions/669f39c3-e405-4050-8e4b-b48540d64c5b

import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatP
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdelicMemSelfDualFrameStabilizerOfSplitSup
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
namespace GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Ring
open Formalism.UG
variable {A : Type} [CommRing A]
private theorem portHelper45903216060f (σ : A →+* A) {a b c : Type} [Fintype b] (M : Matrix a b A) (N : Matrix b c A) :
    cT σ (M * N) = cT σ N * cT σ M := by
  unfold cT
  rw [Matrix.map_mul, Matrix.transpose_mul]
end Ring
end GlobalTheory.StdFrames
end
end


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
namespace GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Ring
open Formalism.UG
variable {A : Type} [CommRing A]
private theorem portHelpereb7a2f466134 (σ : A →+* A) {a : Type} [DecidableEq a] : cT σ (1 : Matrix a a A) = 1 := by
  unfold cT
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
end Ring
end GlobalTheory.StdFrames
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.BadPlace
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SplitStabFrame
open GlobalTheory.StdFrames GlobalTheory.IdemSupport GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices
variable {D : D7}

theorem solution {n : ℕ} {J : Matrix (Fin n) (Fin n) (Ef D)} (Y : GL (Fin n) (Ef D))
    (hY : Formalism.UG.cT (sg D) Y.val * J * Y.val = J) :
    Formalism.UG.cT (sg D) (Y⁻¹).val * J * (Y⁻¹).val = J := by
  calc Formalism.UG.cT (sg D) (Y⁻¹).val * J * (Y⁻¹).val
        = Formalism.UG.cT (sg D) (Y⁻¹).val * (Formalism.UG.cT (sg D) Y.val * J * Y.val) * (Y⁻¹).val := by rw [hY]
    _ = Formalism.UG.cT (sg D) (Y.val * (Y⁻¹).val) * J * (Y.val * (Y⁻¹).val) := by
        rw [GlobalTheory.StdFrames.portHelper45903216060f]; simp only [Matrix.mul_assoc]
    _ = J := by rw [Units.mul_inv, GlobalTheory.StdFrames.portHelpereb7a2f466134, Matrix.one_mul, Matrix.mul_one]
