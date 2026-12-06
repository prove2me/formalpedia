-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.stepAt_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:50.37003+00:00
-- url     : https://prove2.me/submissions/e25b6736-ffd5-430d-ae04-a7708f6e87b0

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_7c.hex_bc.Thm_GlobalTheory_Mem_Col2_stepY_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hX : X.Ok) (hTp : Tp.Ok) (u : Pr.Word) (j : ℕ)
    (hL : j < R.m → ∀ b P, (L.levQ j b P).H.FiniteIndex ∧ ∀ g, ∃ m : ℕ, 0 < m ∧ (L.levQ j b P).lam g ^ m = 1)
    (hy : ∀ N, Submodule.IsLattice X.E N → ((ysAt R sel mu cst j).ys N).Finite) : (stepAt sel mu cst L Tp u j).Ok := by
  refine stepY_ok _ _ _ _ _ hX ?_ ?_ hy
  · rintro ⟨_ | b, hb⟩ P
    · exact hTp.idx j P
    · exact (hL (hb.1 rfl) b P).1
  · rintro ⟨_ | b, hb⟩ P
    · exact hTp.root j P
    · exact (hL (hb.1 rfl) b P).2
end GlobalTheory.Mem.Col2
