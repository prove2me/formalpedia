-- Prove2me | solution 1 for Formalism.L2.Col.col_ip_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:03:17.84198+00:00
-- url     : https://prove2.me/submissions/9609518d-0b56-4142-963c-9a0163965816

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_43.hex_b0.Thm_Formalism_L2_Col_GSD_ip_pos
import Theorems.hex_82.hex_e9.Thm_Formalism_L2_Col_col_gram_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder
variable {X : Fields}
variable {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (u : Pr.Word) (j : ℕ) (σ : X.K →+* ℂ)
    (hσ : ∀ a : X.K, σ (star a) = starRingEnd ℂ (σ a)) {φ : ColV W Ch u j} (hφ : φ ≠ 0) :
    0 < σ ((colGSD W Ch u j).ip (colOk W Ch hX u j) φ φ) := by
  exact GSD.ip_pos _ _ σ hσ (col_gram_pos W Ch u j σ) hφ
end Formalism.L2.Col
