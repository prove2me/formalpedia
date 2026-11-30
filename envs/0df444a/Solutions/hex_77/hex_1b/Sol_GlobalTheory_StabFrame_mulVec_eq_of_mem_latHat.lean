-- Prove2me | solution 1 for GlobalTheory.StabFrame.mulVec_eq_of_mem_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:14.623136+00:00
-- url     : https://prove2.me/submissions/28b7c95b-b76b-4018-91fa-daec768b5aa0

import Mathlib
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_67.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatHatStabiliserIffComplementFrameRel
import Theorems.hex_4e.hex_16.Thm_GlobalTheory_StabFrame_map_mulVec_tmul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers GlobalTheory.Mem.Vol GlobalTheory.Mem.VolExists
open scoped ENNReal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.StabFrame
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable [NumberField F]
namespace GlobalTheory.StabFrame
theorem _root_.solution {n : ℕ} (C : Matrix (Fin n) (Fin n) E) {S : Set (Fin n → E)}
    (h : ∀ z ∈ S, C *ᵥ z = z) {y : Fin n → Af F ⊗[F] E} (hy : y ∈ latHat F E S) :
    C.map (inclR (F := F) (Af F)) *ᵥ y = y := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, z, hz, rfl⟩ := hy
    rw [map_mulVec_tmul, h z hz]
  | zero => rw [Matrix.mulVec_zero]
  | add y z _ _ hy hz => rw [Matrix.mulVec_add, hy, hz]
  | neg y _ hy => rw [Matrix.mulVec_neg, hy]
end GlobalTheory.StabFrame
