-- Prove2me | solution 1 for GlobalTheory.FlagZ.Univ.Uniq.low_le_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:11.357638+00:00
-- url     : https://prove2.me/submissions/fafdb502-c928-4b63-a6e9-b3b06ab54f53

import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_f4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftUnique
import Theorems.hex_57.hex_be.Thm_GlobalTheory_FlagZ_Univ_Uniq_sum_mem_low
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_FlagZ_Univ_Uniq_span_eq_low
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule pullbackSections)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open Matrix
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ GlobalTheory.FlagZ.Univ.Uniq
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M] {N : ℕ}
namespace GlobalTheory.FlagZ.Univ.Uniq
theorem _root_.solution (b : Module.Basis (Fin N) A M) {g h : GL (Fin N) A}
    (H : ∀ i j : Fin N, j < i → (g⁻¹ * h).1 i j = 0) (l : ℕ) : low b h l ≤ low b g l := by
  rw [← span_eq_low b h, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  exact (sum_mem_low b g l _).2 fun i hi => H i j (show (j : ℕ) < i by omega)
end GlobalTheory.FlagZ.Univ.Uniq
