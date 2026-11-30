-- Prove2me | solution 1 for PIW.MassDataColumns.eq_hEmb_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:45:27.215413+00:00
-- url     : https://prove2.me/submissions/f16282bf-1290-4e66-9f52-609dbcd65791

import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
import Theorems.hex_b3.hex_32.Thm_PIW_MassDataColumns_hEmb_col_frame
import Theorems.hex_ab.hex_55.Thm_PIW_MassDataColumns_hEmb_row_frame
import Theorems.hex_33.hex_04.Thm_PIW_MassDataColumns_hEmb_ww

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
variable {A : Type} [CommRing A] {r k : ℕ}
namespace PIW.MassDataColumns
theorem _root_.solution (M N : Matrix (Idx r k) (Idx r k) A) (hNM : N * M = 1)
    (hc : ∀ s, ¬ IsW s → ∀ t, M t s = (1 : Matrix (Idx r k) (Idx r k) A) t s)
    (hr : ∀ s, ¬ IsW s → ∀ t, N s t = (1 : Matrix (Idx r k) (Idx r k) A) s t) :
    M = hEmb r (fun i j => M (wI i) (wI j)) := by
  ext t s
  by_cases hs : IsW s
  · obtain ⟨j, rfl⟩ := hs
    by_cases ht : IsW t
    · obtain ⟨i, rfl⟩ := ht
      exact (hEmb_ww (fun i j => M (wI i) (wI j)) i j).symm
    · refine Eq.trans ?_ (hEmb_row_frame _ t ht _).symm
      have h1 := congrFun (congrFun hNM t) (wI j)
      rw [Matrix.mul_apply] at h1
      have h2 : ∑ x, N t x * M x (wI j) = M t (wI j) := by
        rw [Finset.sum_eq_single t]
        · rw [hr t ht t, Matrix.one_apply_eq, one_mul]
        · intro b _ hb
          rw [hr t ht b, Matrix.one_apply_ne (Ne.symm hb), zero_mul]
        · intro h; exact absurd (Finset.mem_univ t) h
      exact h2.symm.trans h1
  · exact (hc s hs t).trans (hEmb_col_frame _ s hs t).symm
end PIW.MassDataColumns
