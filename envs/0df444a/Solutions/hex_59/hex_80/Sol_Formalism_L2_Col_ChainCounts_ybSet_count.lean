-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.ybSet_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:16:20.087862+00:00
-- url     : https://prove2.me/submissions/c0513135-ce9f-409d-9b35-b4df69bf0e2f

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_28.hex_e6.Thm_Formalism_L2_Col_ChainCounts_prod_rowSG
import Theorems.hex_7f.hex_54.Thm_Formalism_L2_Col_ChainCounts_redY_injOn
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot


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
theorem _root_.solution (hPr : Pr.Ok) (hU : UnifG Pr) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {n : ℕ}
    {ST : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E n ST Pr.vGs) :
    (ybSet sel mu cst d.1.N).Finite ∧ (ybSet sel mu cst d.1.N).ncard ≤ (Pr.g 0 * Pr.g 1) ^ (X.f * n) := by
  have hinj := redY_injOn sel mu cst hU hQ d
  have hcard : Nat.card (∀ P : rowSG Pr sel mu, Fin n → 𝓞 X.E ⧸ P.1.asIdeal) = (Pr.g 0 * Pr.g 1) ^ (X.f * n) := by
    rw [Nat.card_pi, ← prod_rowSG sel mu hPr hQ n]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [Nat.card_fun, card_quot, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  rw [← hcard, ← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn _ (fun _ _ => Set.mem_univ _) hinj
end Formalism.L2.Col.ChainCounts
