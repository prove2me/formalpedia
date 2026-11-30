-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.NfX.nf2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:44:45.139744+00:00
-- url     : https://prove2.me/submissions/e8531906-2f2c-47c9-8e94-c5a6aa8331fc

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_11.hex_2d.Thm_PositivityTheory_Rg_Ming_NfX_E_mul
import Theorems.hex_e5.hex_c6.Thm_P2M_PositivityTheory_Rg_Ming_NfX_what__d6ca4a61d902
import Theorems.hex_37.hex_75.Thm_PositivityTheory_Rg_Ming_NfX_bd_mul
import Theorems.hex_bc.hex_65.Thm_PositivityTheory_Rg_Ming_NfX_bd_sub
import Theorems.hex_5a.hex_e0.Thm_PositivityTheory_Rg_Ming_NfX_bd_E
import Theorems.hex_ac.hex_86.Thm_PositivityTheory_Rg_Ming_NfX_bd_one
import Theorems.hex_0b.hex_14.Thm_PositivityTheory_Rg_Ming_NfX_bd_KO
import Theorems.hex_3f.hex_c8.Thm_PositivityTheory_Rg_Ming_NfX_mem_KO
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {n r j : ℕ} (x : Matrix (Fin n) (Fin r) k) (hx : x.rank = j) (c : kˣ)
    (hc : valuation k (c : k) < 1) (hb : ∀ i l, valuation k (x i l - E k n r j i l) ≤ valuation k (c : k)) :
    ∃ h ∈ KO k (Fin n), ∃ g ∈ KO k (Fin r), x = h.val * E k n r j * g.val := by
  have hn : j ≤ n := hx ▸ (by simpa using x.rank_le_card_height)
  have hr : j ≤ r := hx ▸ (by simpa using x.rank_le_card_width)
  have Enr_rn : E k n r j * E k r n j = E k n n j := E_mul hr
  have Ern_nr : E k r n j * E k n r j = E k r r j := E_mul hn
  have Enn_nr : E k n n j * E k n r j = E k n r j := E_mul hn
  have Enr_rr : E k n r j * E k r r j = E k n r j := E_mul hr
  have Err_rn : E k r r j * E k r n j = E k r n j := E_mul hr
  have hE1 : ∀ {a b : ℕ}, Bd (1 : ValueGroupWithZero k) (E k a b j) := fun {a b} => bd_E
  have hx' : Bd (valuation k (c : k)) (x - E k n r j) := fun i l => by
    rw [Matrix.sub_apply]
    exact hb i l
  have hh1 : x * E k r n j + (1 - E k n n j) - 1 = (x - E k n r j) * E k r n j := by
    rw [Matrix.sub_mul, Enr_rn]
    abel
  obtain ⟨H, hHK, hH⟩ := mem_KO hc (x * E k r n j + (1 - E k n n j)) (by
    rw [hh1]
    simpa using bd_mul hx' hE1)
  have hxE : x * E k r r j = H.val * E k n r j := by
    rw [hH, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Ern_nr, Enn_nr,
      sub_self, add_zero]
  obtain ⟨y, hy⟩ : ∃ y, y = (H⁻¹).val * x := ⟨_, rfl⟩
  have hyE : y * E k r r j = E k n r j := by
    rw [hy, Matrix.mul_assoc, hxE, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hyEn : y * E k r n j = E k n n j := by
    rw [← Err_rn, ← Matrix.mul_assoc, hyE, Enr_rn]
  have hcr : LinearMap.range (E k n n j).mulVecLin ≤ LinearMap.range y.mulVecLin := by
    rw [← hyEn, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hyr : y.rank ≤ j := by
    rw [hy]
    exact (rank_mul_le_right _ _).trans hx.le
  have hrows : E k n n j * y = y := what₂ hn y hyr hcr
  have hsplit : (x - E k n r j) * (1 - E k r r j) = x - x * E k r r j := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one, Enr_rr]
    abel
  have hyd : y - E k n r j = (H⁻¹).val * ((x - E k n r j) * (1 - E k r r j)) := by
    rw [hsplit, Matrix.mul_sub, ← Matrix.mul_assoc, ← hy, hyE]
  have hinv : H⁻¹ ∈ KO k (Fin n) := (KO k (Fin n)).inv_mem hHK
  have hyb : Bd (valuation k (c : k)) (y - E k n r j) := by
    rw [hyd]
    simpa using bd_mul (bd_KO hinv) (bd_mul hx' (bd_sub bd_one hE1))
  have hg1 : E k r n j * y + (1 - E k r r j) - 1 = E k r n j * (y - E k n r j) := by
    rw [Matrix.mul_sub, Ern_nr]
    abel
  obtain ⟨G, hGK, hG⟩ := mem_KO hc (E k r n j * y + (1 - E k r r j)) (by
    rw [hg1]
    simpa using bd_mul hE1 hyb)
  refine ⟨H, hHK, G, hGK, ?_⟩
  calc x = H.val * y := by rw [hy, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    _ = H.val * (E k n r j * G.val) := by
      rw [hG, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Enr_rn, hrows,
        Enr_rr, sub_self, add_zero]
    _ = H.val * E k n r j * G.val := (Matrix.mul_assoc _ _ _).symm
end PositivityTheory.Rg.Ming.NfX
