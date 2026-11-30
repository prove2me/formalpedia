-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.splitCount_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:26:41.838847+00:00
-- url     : https://prove2.me/submissions/9e9fc56b-8072-4fe4-9d74-16ba60f69507

import Mathlib
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
import Definitions.hex_86.hex_38.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensSplit
import Definitions.hex_72.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (hO : OSplit) (hC : CoordData) (hB : CountBij) : SplitCount := by
  intro F E _ _ _ _ _ _ _ M hF hc0 ⟨e, he⟩ V _ _ H Λ hΛ ϖ hϖ ι _ _ G₀ hG1 hG2 hG3 _
  obtain ⟨π, Ph, hπ⟩ := hC F E M hF hc0 e he V H Λ hΛ
  obtain ⟨Gm, hGm, heq⟩ := hB F E M hF hc0 e he (hO F E M.L hF e) V H Λ π Ph hπ ϖ hϖ ι G₀ hG1 hG2 hG3
  obtain ⟨-, -, hu, -⟩ := hπ
  refine ⟨Ph.map (IsLocalRing.residue 𝒪[F]), Gm, ?_, hGm, heq⟩
  have hdet : (Ph.map (IsLocalRing.residue 𝒪[F])).det = IsLocalRing.residue 𝒪[F] Ph.det :=
    (RingHom.map_det _ _).symm
  rw [hdet]
  exact hu.map _
end PI.UnitaryGroupMassFormula.CntFormula
