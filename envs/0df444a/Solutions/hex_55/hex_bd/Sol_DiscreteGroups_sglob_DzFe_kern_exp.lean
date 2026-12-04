-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.kern_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:32:30.657908+00:00
-- url     : https://prove2.me/submissions/e0c59f9b-2ed5-4a9e-814a-a4c2ee8cb03d

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Theorems.hex_c8.hex_5f.Thm_DiscreteGroups_sglob_DzFe_sd_um

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (y : Mt g (m + 1)) (N : SIdx m → ZMod g) :
    -superDiag (umGL N) + ∑ p : SIdx m, N p * y p.1.2 p.1.1 =
      ∑ p : SIdx m, N p * (y p.1.2 p.1.1 - if (p.1.2 : ℕ) = p.1.1 + 1 then 1 else 0) := by
  rw [sd_um, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs <;> ring
end DiscreteGroups.sglob.DzFe
