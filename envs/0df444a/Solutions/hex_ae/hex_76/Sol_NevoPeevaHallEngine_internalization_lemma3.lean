-- Prove2me | solution 1 for NevoPeevaHallEngine.internalization_lemma3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:59:17.211721+00:00
-- url     : https://prove2.me/submissions/1186f10e-0827-42ca-9e71-e552056486ad

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_f2.hex_d2.Thm_NevoPeevaHallEngine_finSum_add
import Theorems.hex_46.hex_67.Thm_NevoPeevaHallEngine_finSum_le_of_pointwise
import Theorems.hex_73.hex_d9.Thm_NevoPeevaHallEngine_hallDefect_indep_meet_join_le
import Theorems.hex_08.hex_c6.Thm_NevoPeevaHallEngine_indepMeet_isIndep
import Theorems.hex_d0.hex_01.Thm_NevoPeevaHallEngine_indep_disjoint_neighbor
import Theorems.hex_dc.hex_cb.Thm_NevoPeevaHallEngine_residual_decomp_pointwise
import Theorems.hex_9b.hex_f6.Thm_NevoPeevaHallEngine_z_union_residual_isIndep

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat)
    (c : Int) (z F W : Fin n → Bool)
    (hexact : IsExactAt G a c z)
    (hFz : SubSet F z)
    (hW : IsIndep G W)
    (hFW : SubSet F W)
    (hWlev : hallDefect G a W ≤ c - 1) :
    ∃ Y : Fin n → Bool, IsIndep G Y ∧ SubSet F Y ∧ SubSet Y z ∧ hallDefect G a Y ≤ c - 1 := by
  let J := internalComplement G z W
  let T := residualPart G z W
  let ZT := fun u => z u || T u
  have hz := hexact.1
  have hzc := hexact.2.1
  have hZT_indep : IsIndep G ZT := z_union_residual_isIndep G z W hz hW
  have hZT_sup : SubSet z ZT := fun v hv => by simp [ZT, hv]
  have hZT_ge : c ≤ hallDefect G a ZT := hexact.2.2 ZT hZT_indep hZT_sup
  have hdecomp : hallDefect G a J + hallDefect G a ZT ≤
      hallDefect G a (indepJoin G z W) + hallDefect G a z := by
    unfold hallDefect
    rw [← finSum_add, ← finSum_add]
    exact finSum_le_of_pointwise n _ _ (residual_decomp_pointwise G a z W hz hW)
  have hJ_le_JW : hallDefect G a J ≤ hallDefect G a (indepJoin G z W) := by omega
  have hl2 := hallDefect_indep_meet_join_le G a z W hz hW
  have hsum : hallDefect G a (indepMeet z W) + hallDefect G a J ≤ 2 * c - 1 := by omega
  have hM_indep : IsIndep G (indepMeet z W) := indepMeet_isIndep G z W hz
  have hM_sub_z : SubSet (indepMeet z W) z := fun v hv => by
    simp only [indepMeet, Bool.and_eq_true] at hv; exact hv.1
  have hF_sub_M : SubSet F (indepMeet z W) := fun v hv => by
    simp only [indepMeet, Bool.and_eq_true]; exact ⟨hFz v hv, hFW v hv⟩
  have hJ_indep : IsIndep G J := by
    intro u v hu hv
    simp only [J, internalComplement, Bool.and_eq_true] at hu hv
    exact hz u v hu.1 hv.1
  have hJ_sub_z : SubSet J z := fun v hv => by
    simp only [J, internalComplement, Bool.and_eq_true] at hv; exact hv.1
  have hF_sub_J : SubSet F J := fun v hv => by
    simp only [J, internalComplement, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hFz v hv, indep_disjoint_neighbor G W hW v (hFW v hv)⟩
  if hM_le : hallDefect G a (indepMeet z W) ≤ c - 1 then
    exact ⟨indepMeet z W, hM_indep, hF_sub_M, hM_sub_z, hM_le⟩
  else
    exact ⟨J, hJ_indep, hF_sub_J, hJ_sub_z, by omega⟩
