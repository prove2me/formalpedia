-- Prove2me | solution 1 for RootFieldNumerics.PC.Pc_io
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:14:52.975162+00:00
-- url     : https://prove2.me/submissions/aec1485c-f09f-4582-98c4-bad0e470c751

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
import Definitions.hex_4f.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianRestrictionOrthonormalCoordsStatement
import Definitions.hex_65.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenusEqCardMulSignatureStatement
import Definitions.hex_60.hex_88.Def_Development_WeilBound_CoreStatements_FlagImmersions_IpZeroRight
import Theorems.hex_93.hex_d5.Thm_RootFieldNumerics_PC_Pc_apply
import Theorems.hex_31.hex_8b.Thm_ReciprocityTheory_AnForm_A_PshLap_Pc_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open RootFieldNumerics RootFieldNumerics.PC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable (b : Module.Basis (Fin (2 * g)) ℤ Λ)
namespace RootFieldNumerics.PC
theorem _root_.solution (R : RiemLat E g Λ) (a : Λ) : Pc b R (io b a) = R.P a := by
  conv_rhs => rw [← b.sum_repr a]
  rw [Pc_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, io, Int.cast_smul_eq_zsmul]
end RootFieldNumerics.PC
