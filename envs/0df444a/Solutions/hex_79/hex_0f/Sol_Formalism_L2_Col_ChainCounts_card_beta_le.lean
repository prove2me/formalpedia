-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.card_beta_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:39:25.480733+00:00
-- url     : https://prove2.me/submissions/a3764d4f-3e6d-4256-8f5b-629719ae518b

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_28.hex_e6.Thm_Formalism_L2_Col_ChainCounts_prod_rowSG
import Theorems.hex_87.hex_7a.Thm_Formalism_L2_Col_ChainCounts_redIdx_inj
import Theorems.hex_2e.hex_f0.Thm_Formalism_L2_Col_ChainCounts_card_fun_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution {Ch : Chars X Pr R.m} {G : ChGlob X R.m} {m2 : ℕ} (hL : ChIdx.Ok Ch sel mu cst L G m2) (hPr : Pr.Ok)
    (hU : UnifG Pr) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {i : ℕ} (hi : i < m2) :
    Fintype.card (L.β (i + 1)) ≤
      (Pr.g 0 * Pr.g 1) ^ (X.f * ((R.N (i + 1) + cOf R (i + 1)) * (R.N (i + 1) + cOf R (i + 1)))) := by
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_le_card_of_injective _ (redIdx_inj sel mu cst L hL hU hQ hi)).trans (le_of_eq ?_)
  rw [Nat.card_pi, Finset.prod_congr rfl (fun P _ => card_fun_quot P.1), prod_rowSG sel mu hPr hQ]
end Formalism.L2.Col.ChainCounts
