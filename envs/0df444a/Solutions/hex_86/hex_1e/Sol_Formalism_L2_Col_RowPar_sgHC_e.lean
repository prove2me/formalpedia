-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.sgHC_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:33:53.042438+00:00
-- url     : https://prove2.me/submissions/0948ad32-970d-47d0-b04e-a857a071e6d5

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_ab.hex_70.Thm_Formalism_L2_Col_divmod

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
theorem _root_.solution (S : RowPar R) (B ρ : ℕ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ R.t) :
    S.sgHC (R.k - 1 + B * (R.t + 1) + ρ) = sh R - S.eAt B + ((R.t : ℚ) - 1) / 2 - ((ρ : ℚ) - 1) := by
  have hd := divmod (R.t + 1) B ρ (by omega)
  have h1' : ¬ (R.k - 1 + B * (R.t + 1) + ρ < R.k - 1) := by omega
  have e : R.k - 1 + B * (R.t + 1) + ρ - (R.k - 1) = B * (R.t + 1) + ρ := by omega
  have hne : ¬ ((B * (R.t + 1) + ρ) % (R.t + 1) = 0) := by rw [hd.2]; omega
  unfold RowPar.sgHC RowPar.sh
  rw [dif_neg h1', e, if_neg hne, hd.1, hd.2]
  ring
end Formalism.L2.Col.RowPar
