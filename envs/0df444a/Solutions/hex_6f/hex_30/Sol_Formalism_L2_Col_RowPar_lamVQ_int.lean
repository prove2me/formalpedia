-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.lamVQ_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:59:39.120277+00:00
-- url     : https://prove2.me/submissions/fdba9518-296b-4b74-ac5f-ead07464331b

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_ae.hex_cc.Thm_Formalism_L2_Col_RowPar_cast_nV
import Theorems.hex_c2.hex_4f.Thm_Formalism_L2_Col_RowPar_lamVQ_eq_hc
import Theorems.hex_37.hex_1c.Thm_Formalism_L2_Col_RowPar_hcV_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) (i : Fin R.nV) : ∃ z : ℤ, (of P).lamVQ j i = z := by
  obtain ⟨z, hz⟩ := hcV_int P j i.1
  rw [lamVQ_eq_hc (of P) h1 h2, hz]
  obtain ⟨a, ha⟩ := R.k_even
  obtain ⟨b, hb⟩ := R.m_even
  obtain ⟨s, hs⟩ := R.t_odd
  have hn := cast_nV (R := R)
  have hk : (R.k : ℚ) = a + a := by exact_mod_cast ha
  have hm : (R.m : ℚ) = b + b := by exact_mod_cast hb
  have ht : (R.t : ℚ) = 2 * s + 1 := by exact_mod_cast hs
  unfold rhoVec
  rw [hn, hk, hm, ht]
  exact ⟨z - (a + b + s) + ((i.1 : ℕ) : ℤ), by push_cast; ring⟩
end Formalism.L2.Col.RowPar
