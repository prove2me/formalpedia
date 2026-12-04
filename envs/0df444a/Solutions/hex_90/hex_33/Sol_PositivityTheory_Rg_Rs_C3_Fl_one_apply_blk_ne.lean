-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.Fl.one_apply_blk_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:25.135463+00:00
-- url     : https://prove2.me/submissions/13643e49-83fe-4398-9f52-4579694f1455

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {R S : Type} [CommRing R] [CommRing S] {c N : ℕ} {n : Fin c → ℕ}
namespace PositivityTheory.Rg.Rs.C3.Fl
theorem _root_.solution (e : (Σ a, Fin (n a)) ≃ Fin N) {a b : Fin c} (h : a ≠ b) (i : Fin (n a)) (j : Fin (n b)) :
    (1 : Matrix (Fin N) (Fin N) R) (e ⟨a, i⟩) (e ⟨b, j⟩) = 0 := by
  rw [Matrix.one_apply_ne]
  intro h'
  exact h (congrArg Sigma.fst (e.injective h'))
end PositivityTheory.Rg.Rs.C3.Fl
