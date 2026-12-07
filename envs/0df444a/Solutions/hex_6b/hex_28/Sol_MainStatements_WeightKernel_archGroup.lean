-- Prove2me | solution 1 for MainStatements.WeightKernel.archGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:34:03.060819+00:00
-- url     : https://prove2.me/submissions/0f66ce20-5a3c-4e7b-baed-9e09157101fa

import Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
import Definitions.hex_c1.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PArchGroup
import Theorems.hex_c7.hex_70.Thm_P2M_MainStatements_WeightKernel_PArchGroup_cT_star__fb667ffa9975
import Theorems.hex_2f.hex_7c.Thm_MainStatements_WeightKernel_PArchGroup_isUnit_of_form
import Theorems.hex_f1.hex_7e.Thm_MainStatements_WeightKernel_PArchGroup_isClosed_form
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_d7.hex_7b.Thm_GlobalTheory_Orb_isEmbedding_archMat
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel
open PArchGroup
namespace MainStatements.WeightKernel
theorem _root_.solution : ArchGroup := by
  intro D V w τ
  have h := isCMExt_host D
  have hu : IsUnit V.gram.det := GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.gram_det_isUnit V
  have hJ : IsUnit (V.gram.map τ.1).det := by
    rw [show V.gram.map τ.1 = τ.1.mapMatrix V.gram from rfl, ← RingHom.map_det]
    exact hu.map _
  have hr : ∀ M, M ∈ Set.range (archMat D.sp.cm.sig V.gram τ) ↔ Mᴴ * V.gram.map τ.1 * M = V.gram.map τ.1 := by
    intro M
    constructor
    · rintro ⟨g, rfl⟩
      rw [archMat_eq_archEquiv V.gram h τ g, ← cT_star']
      exact (archEquiv V.gram h τ g).2
    · intro hM
      have hU := isUnit_of_form hJ hM
      have hmem : hU.unit ∈ Formalism.UG.UJ (starRingEnd ℂ) (V.gram.map τ.1) := by
        change Formalism.UG.cT (starRingEnd ℂ) (hU.unit : Matrix (Fin _) (Fin _) ℂ) * V.gram.map τ.1 *
          (hU.unit : Matrix (Fin _) (Fin _) ℂ) = V.gram.map τ.1
        rw [cT_star', IsUnit.unit_spec]
        exact hM
      refine ⟨(archEquiv V.gram h τ).symm ⟨hU.unit, hmem⟩, ?_⟩
      rw [archMat_eq_archEquiv V.gram h τ, MulEquiv.apply_symm_apply]
      exact IsUnit.unit_spec hU
  refine ⟨hJ, ⟨isEmbedding_archMat V.gram h τ, ?_⟩, hr⟩
  have : Set.range (matCoord (archMat D.sp.cm.sig V.gram τ)) =
      {M : Matrix (Fin _) (Fin _) ℂ | Mᴴ * V.gram.map τ.1 * M = V.gram.map τ.1} := by
    ext M
    exact hr M
  rw [this]
  exact isClosed_form _
end MainStatements.WeightKernel
