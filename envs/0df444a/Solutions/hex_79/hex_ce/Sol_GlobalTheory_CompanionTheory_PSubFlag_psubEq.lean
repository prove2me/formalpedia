-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PSubFlag.psubEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:41:02.991256+00:00
-- url     : https://prove2.me/submissions/aca707af-0c4e-4a58-a660-df9689a21518

import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Theorems.hex_38.hex_37.Thm_GlobalTheory_CompanionTheory_PSubFlag_isoFlag
import Theorems.hex_96.hex_0f.Thm_GlobalTheory_CompanionTheory_PSubFlag_keeps_of_stable
import Theorems.hex_bc.hex_69.Thm_GlobalTheory_CompanionTheory_PSubFlag_stable_of_keeps
import Theorems.hex_d0.hex_18.Thm_GlobalTheory_CompanionTheory_PSubFlag_flagN_fix
import Theorems.hex_cc.hex_96.Thm_GlobalTheory_CompanionTheory_PSubFlag_flagN_stable_Wm
import Theorems.hex_2f.hex_df.Thm_GlobalTheory_CompanionTheory_PSubFlag_flagM_stable_Vm
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_CompanionTheory_PSubFlag_flagM_stable_Wm
import Theorems.hex_17.hex_b7.Thm_GlobalTheory_RealIwasawa_exists_unip_mul_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PSubFlag
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.PSubFlag
theorem _root_.solution : PSubEq := by
  intro n ε A hA g
  constructor
  · intro hg
    have hp : ∀ i, ∀ y ∈ W A i, uMat g *ᵥ y ∈ W A i := by
      intro i y hy
      fin_cases i
      · have : y = 0 := (Submodule.mem_bot ℂ).1 hy
        rw [this, Matrix.mulVec_zero]
        exact zero_mem _
      · exact stable_of_keeps hg.1 y hy
    obtain ⟨m, hm, hu⟩ := GlobalTheory.RealIwasawa.exists_unip_mul_levi (isoFlag hA) g hp
    exact ⟨g * m⁻¹, hu, m, hm, by group⟩
  · rintro ⟨u, hu, m, hm, rfl⟩
    refine ⟨?_, ?_⟩
    · exact keeps_mul (keeps_of_stable u fun y hy => by rw [flagN_fix hu hy]; exact hy)
        (keeps_of_stable m fun y hy => flagM_stable_Vm hm hy)
    · exact keeps_mul (keeps_of_stable u fun y hy => flagN_stable_Wm hA hu hy)
        (keeps_of_stable m fun y hy => flagM_stable_Wm hA hm hy)
end GlobalTheory.CompanionTheory.PSubFlag
