-- Prove2me | solution 1 for LateralTheory.E.SHTensorPf.SHTensor_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:40:28.936568+00:00
-- url     : https://prove2.me/submissions/ef742236-2041-4a46-96ea-bdcd6d497434

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Theorems.hex_ae.hex_f4.Thm_LateralTheory_E_SHTensorPf_intPush
import Theorems.hex_5e.hex_29.Thm_LateralTheory_E_SHTensorPf_idem_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SHTensorPf
namespace LateralTheory.E.SHTensorPf
theorem _root_.solution (hH : LateralTheory.E.t_E3Cut.HensInt) (hL : LocTensor) (hS : SepTensor) : LateralTheory.E.t_E3Cut.SHTensor := by
  intro A X B Z x b u v hp hA hX hx hb hB
  have hZ : IsLocalRing Z := hL x b u v hp hA hX hx hb hB
  have hsep := hS x b u v hp hA hX hx hb hB hZ
  obtain ⟨hXh, _⟩ := hX
  obtain ⟨hZh⟩ := hH X Z u.hom (intPush hp hb) (idem_local Z)
  exact ⟨hZh, hsep⟩
end LateralTheory.E.SHTensorPf
