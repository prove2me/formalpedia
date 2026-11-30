-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.den_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:39.99771+00:00
-- url     : https://prove2.me/submissions/cc233ea1-a115-4e8e-9e73-d65e7f173a75

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_79.hex_f1.Thm_Formalism_ExponentWindows_G_BR_den_fam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {D : Type} [AddCommGroup D]
  [Module LL D] {r : ℕ}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hϖ : Irreducible ϖ) (lam : Fin r → D)
    (hS : Submodule.span LL (Set.range lam) = ⊤) (d : D) :
    ∃ (N : ℕ) (o : Fin r → O), algebraMap O LL (ϖ ^ N) • d = ∑ k, algebraMap O LL (o k) • lam k := by
  have hd : d ∈ Submodule.span LL (Set.range lam) := hS ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun LL).1 hd
  obtain ⟨N, o, ho⟩ := den_fam (LL := LL) hϖ c
  refine ⟨N, o, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_smul, ho k]
end Formalism.ExponentWindows.G.BR
