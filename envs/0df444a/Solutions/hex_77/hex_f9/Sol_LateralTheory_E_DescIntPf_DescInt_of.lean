-- Prove2me | solution 1 for LateralTheory.E.DescIntPf.DescInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:37:27.154699+00:00
-- url     : https://prove2.me/submissions/45aa3b34-bd39-4cb9-accc-a2016b56ad00

import Definitions.hex_b1.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_StalkCut
import Definitions.hex_24.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_DescIntPf
import Theorems.hex_b5.hex_e6.Thm_LateralTheory_E_DescIntPf_relZ_iff
import Theorems.hex_7b.hex_73.Thm_LateralTheory_E_DescIntPf_transfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut
open LateralTheory LateralTheory.E LateralTheory.E.DescIntPf
namespace LateralTheory.E.DescIntPf
theorem _root_.solution (hT : EtaleRelativeIsoTruncationFromLevels) (hC : CechSq) : LateralTheory.E.StalkCut.DescInt := by
  intro hH q _ i n A Y φ hq P hpush hbelow C D c g hCc hDc hgi hgs hDn Y' w φ' hpo
  obtain ⟨U, E, u, a', a, hsq, ha, ha', hlev, Z, wz, ψ, hpo0, h0⟩ :=
    hC hH q i φ hq P @hpush c g hCc hDc hgi hgs Y' w φ' hpo
  rw [relZ_iff]
  refine transfer _ _ u _ a' a hsq ha ha' n (hT _ _ u n (fun p m hm => ?_) (h0 n (hDn Z wz ψ hpo0)))
  obtain ⟨L, l, Z', wz', ψ', hL, hpo', hrel⟩ := hlev p
  exact hrel m (hbelow m hm L l hL Z' wz' ψ' hpo')
end LateralTheory.E.DescIntPf
