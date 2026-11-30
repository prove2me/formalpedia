-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_le_HHZ_a5b4462bf2dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:38:03.993651+00:00
-- url     : https://prove2.me/submissions/461f59b8-4a35-4629-a7dc-5c1d4182dbc3

import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
import Definitions.hex_cc.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsKB
import Theorems.hex_38.hex_a7.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_eq_9d8e036ab0fe
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_05.hex_eb.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_absDl_nonneg_2529ce5e192f
import Theorems.hex_da.hex_cb.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_m_cast_b6714ea5d572
import Theorems.hex_cb.hex_9e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_prod_5734c57ceb91
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed
import Theorems.hex_9a.hex_94.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rpow_pow_7d3f75c3e74b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (hrd : 0 < D.host.rdE) (hr : 1 ≤ D.R.rS) {c : ℝ} (hc1 : 1 ≤ c) (Z : GramM D) :
    ∏ τ, max 1 (absDl D Z D.R.rS τ ^ 2) ≤ HHZ D large₂.sc.b c Z := by
  have hb := d_two_le_b D large₂
  have hb0 : 0 < large₂.sc.b := by linarith
  set H2 : ℝ := large₂.sc.b ^ (c * (D.R.m : ℝ) ^ 2) with hH2
  have hH21 : 1 ≤ H2 := Real.one_le_rpow (by linarith) (by positivity)
  have hm2 : (2 : ℝ) ≤ D.R.m := by
    rw [rows_m_cast]; have : (0 : ℝ) ≤ D.R.rS := by positivity
    linarith
  have each : ∀ τ, max 1 (absDl D Z D.R.rS τ ^ 2) ≤ (H2 * max 1 (absDl D Z D.R.rS τ / H2)) ^ 2 := by
    intro τ
    have hD0 := rows_absDl_nonneg hrd Z D.R.rS τ
    have a1 : 1 ≤ H2 * max 1 (absDl D Z D.R.rS τ / H2) := one_le_mul_of_one_le_of_one_le hH21 (le_max_left _ _)
    have a2 : absDl D Z D.R.rS τ ≤ H2 * max 1 (absDl D Z D.R.rS τ / H2) := by
      calc absDl D Z D.R.rS τ = H2 * (absDl D Z D.R.rS τ / H2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    exact max_le (one_le_pow₀ a1) (pow_le_pow_left₀ hD0 a2 2)
  have single : ∀ τ, max 1 (absDl D Z D.R.rS τ / H2) ≤
      ∏ l ∈ Finset.Icc 1 (D.R.rS + 1), max 1 (absDl D Z l τ / H2) := by
    intro τ
    have hmem : D.R.rS ∈ Finset.Icc 1 (D.R.rS + 1) := Finset.mem_Icc.2 ⟨hr, Nat.le_succ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _))
      (rows_one_le_prod _ _ fun l _ => le_max_left _ _)
  have hs1 := rows_one_le_sizeZ (D := D) large₂.sc.b c Z
  calc ∏ τ, max 1 (absDl D Z D.R.rS τ ^ 2)
      ≤ ∏ τ : D.what₂.Tau, (H2 * max 1 (absDl D Z D.R.rS τ / H2)) ^ 2 :=
        Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _)) fun τ _ => each τ
    _ = (H2 ^ D.R.f * ∏ τ : D.what₂.Tau, max 1 (absDl D Z D.R.rS τ / H2)) ^ 2 := by
        rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, D.what₂.card_Tau]
    _ ≤ (H2 ^ D.R.f * sizeZ D large₂.sc.b c Z) ^ 2 := by
        apply pow_le_pow_left₀ (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun τ _ => le_trans zero_le_one (le_max_left _ _)))
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold sizeZ
        exact Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _)) fun τ _ => single τ
    _ = (H2 ^ D.R.f) ^ 2 * sizeZ D large₂.sc.b c Z ^ 2 := by ring
    _ ≤ large₂.sc.b ^ (c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) * sizeZ D large₂.sc.b c Z ^ 4 := by
        apply mul_le_mul _ (pow_le_pow_right₀ hs1 (by norm_num)) (by positivity) (by positivity)
        rw [hH2, rows_rpow_pow hb0, rows_rpow_pow hb0]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        push_cast
        have h0 : 0 ≤ c * (D.R.m : ℝ) ^ 2 * D.R.f := by positivity
        have h1 : (2 : ℝ) ≤ c * D.R.m := by nlinarith
        calc c * (D.R.m : ℝ) ^ 2 * D.R.f * 2 = (c * (D.R.m : ℝ) ^ 2 * D.R.f) * 2 := by ring
          _ ≤ (c * (D.R.m : ℝ) ^ 2 * D.R.f) * (c * D.R.m) := mul_le_mul_of_nonneg_left h1 h0
          _ = _ := by ring
    _ = _ := (rows_HHZ_eq D large₂ c Z).symm
end Formalism.MainNotions.BridgeLemma₂
