-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.fc_pz_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:11.073133+00:00
-- url     : https://prove2.me/submissions/e087e9be-9fa5-40ba-b554-b439b21d8b3d

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {Y : Type}
variable (v : Y → Y) (f : ℕ → Y)
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution {l i : ℕ} (h : l < i) : fc l (pz v i f) = pz v (i - 1) (fc l f) := by
  funext j
  simp only [fc, pz]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega) | (congr 2; omega)
end PositivityTheory.KB.AffineStabilizerVanishing
