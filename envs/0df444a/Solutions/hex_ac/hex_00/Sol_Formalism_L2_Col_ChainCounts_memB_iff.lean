-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.memB_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:35:51.72256+00:00
-- url     : https://prove2.me/submissions/a9ef38cf-ffda-4960-bba5-a4f8e30982b5

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_48.hex_30.Thm_Formalism_L2_Col_ChainCounts_mem_vGs_of_QE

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
theorem _root_.solution (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {n : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E n)) (z : Sp X.E n) :
    z ∈ locLat (rowSG Pr sel mu) N (fun P => if P.1 ∈ Pr.vGs then -1 else -(cst.M : ℤ)) ↔
      ∀ P : rowSG Pr sel mu, ((qOf P.1 : ℕ) : X.E) • z ∈ localization₂ P.1.asIdeal N := by
  rw [mem_locLat]
  refine forall_congr' fun P => ?_
  rw [if_pos (mem_vGs_of_QE sel mu hQ P), zpow_neg_one, inv_inv]
end Formalism.L2.Col.ChainCounts
