-- Prove2me | solution 1 for LateralTheory.EDual.adicFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:56.108701+00:00
-- url     : https://prove2.me/submissions/29d2218d-12a3-40be-bb85-10a346fce160

import Definitions.hex_c7.hex_48.Def_Development_EtaleCohomology_EtaleDuality_PointClasses
import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
import Definitions.hex_4b.hex_80.Def_Development_EtaleCohomology_EtaleDuality_AdicFinCut
import Theorems.hex_2a.hex_c2.Thm_LateralTheory_EDual_exists_nsmul_eq_of_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open LateralTheory LateralTheory.EDual
namespace LateralTheory.EDual
theorem _root_.solution (h1 : LateralTheory.KummerTheory.Bock) (h2 : LateralTheory.KummerTheory.AdicLim) : AdicFin := by
  rintro ⟨-, -, -, -, -, -, -, -, -, a7, a8, -, a10, a11, -⟩ l hl E i hI hF n
  obtain ⟨hfin, -, M, hM, hc⟩ := h2 a11 l E i (fun b => h1 a7 a8 a10 a11 l b E i hI) hF n
  obtain ⟨c, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' l hl.out.ne_one
  refine ⟨hfin, c, fun m x => ?_⟩
  have hco : Nat.Coprime u (l ^ m) := ((Nat.Prime.coprime_iff_not_dvd hl.out).2 hu).symm.pow_right m
  obtain ⟨z, rfl⟩ := exists_nsmul_eq_of_coprime hco x
  obtain ⟨y, hy⟩ := hc m z
  exact ⟨y, hy.trans (mul_smul _ _ _)⟩
end LateralTheory.EDual
