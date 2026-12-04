-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KerUniq.isCompact_preimage_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:36:42.643779+00:00
-- url     : https://prove2.me/submissions/00fefe02-bffb-4b6e-84e5-5e59a4d06e88

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_c7.hex_69.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ContinuousIteratedFDerivPartial
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Theorems.hex_58.hex_9d.Thm_GlobalTheory_CompanionTheory_KerUniq_continuousOn_inv
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerUniq
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] msK
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_27
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_28
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_29
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_31
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_33
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_36
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_37
namespace GlobalTheory.CompanionTheory.KerUniq
theorem _root_.solution {C : Set (Mat n)} (hC : IsCompact C) (hs : C ⊆ GLs n) :
    IsCompact {y : G n | y.val ∈ C} := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let φ : C → G n := fun c => Matrix.GeneralLinearGroup.mkOfDetNeZero c.1 (hs c.2)
  have hφ : Continuous φ := by
    rw [Units.continuous_iff]
    refine ⟨continuous_subtype_val, ?_⟩
    have : Continuous fun c : C => (c.1)⁻¹ :=
      continuousOn_iff_continuous_restrict.1 (continuousOn_inv.mono hs)
    refine this.congr fun c => ?_
    exact (Matrix.coe_units_inv (φ c)).symm
  have he : {y : G n | y.val ∈ C} = Set.range φ := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨y.val, hy⟩, Units.ext rfl⟩
    · rintro ⟨c, rfl⟩
      exact c.2
  rw [he]
  exact isCompact_range hφ
end GlobalTheory.CompanionTheory.KerUniq
