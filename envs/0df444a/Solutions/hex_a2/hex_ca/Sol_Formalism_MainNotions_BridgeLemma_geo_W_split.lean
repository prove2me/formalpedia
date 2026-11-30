-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_W_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:34:44.035367+00:00
-- url     : https://prove2.me/submissions/049ab8e7-39f9-4aff-864d-e5c6f6f944b1

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
import Theorems.hex_ce.hex_19.Thm_Formalism_MainNotions_BridgeLemma_geo_e_mem_Xa
import Theorems.hex_52.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_geo_castLE_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {j : ℕ} (hj : j ≤ r + 1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : FlagG S r T) (A : Matrix (Fin j) (Fin j) E) (hA : StrictUp A) (a : Fin j) (i : Fin r)
    (hi : a.val = i.val + 1) :
    ∃ y ∈ F.Xa i.val, ∑ b, A b a • F.fvec (Fin.castLE hj b) =
      A ⟨i.val, by have := a.isLt; omega⟩ a • F.e i + y := by
  have hi0 : i.val < j := by have := a.isLt; omega
  refine ⟨∑ b ∈ Finset.univ.erase (⟨i.val, hi0⟩ : Fin j), A b a • F.fvec (Fin.castLE hj b), ?_, ?_⟩
  · refine sum_mem fun b hb => ?_
    have hne : b ≠ ⟨i.val, hi0⟩ := Finset.ne_of_mem_erase hb
    by_cases hba : a ≤ b
    · rw [hA b a hba, zero_smul]
      exact Submodule.zero_mem _
    · have hba' : b.val < a.val := Fin.lt_def.1 (not_le.1 hba)
      have hbv : b.val ≠ i.val := fun h => hne (Fin.ext h)
      have hbi : b.val < i.val := by omega
      have hbr : b.val < r := by have := i.isLt; omega
      rw [geo_castLE_eq hj b hbr, geo_fvec_cast]
      exact Submodule.smul_mem _ _ (geo_e_mem_Xa F ⟨b.val, hbr⟩ i.val hbi)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i.val, hi0⟩ : Fin j)),
      geo_castLE_eq hj ⟨i.val, hi0⟩ i.isLt, geo_fvec_cast]
end Formalism.MainNotions.BridgeLemma
