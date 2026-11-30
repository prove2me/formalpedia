-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_cuts_exponent_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:35:23.223779+00:00
-- url     : https://prove2.me/submissions/d63a5777-84b9-4951-b045-5f5df83443c1

import Mathlib
import Definitions.hex_68.hex_e9.Def_Formalism_DistinguishedUnitIdeals_AprimeCuts
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Definitions.hex_91.hex_41.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_AprimeArith
import Definitions.hex_12.hex_97.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_AprimeCuts
import Theorems.hex_64.hex_44.Thm_Formalism_ExponentWindows_exists_cuts_of_sparse_thick
import Theorems.hex_c2.hex_df.Thm_Formalism_TruncatedSeriesCounting_WachCoordinates_exists_constant_exponent_inequalities


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
namespace Formalism.ExponentWindows
theorem _root_.solution : AprimeCuts := by
  obtain ⟨C, hC, hA⟩ := Formalism.TruncatedSeriesCounting.WachCoordinates.exists_constant_exponent_inequalities
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ n j _ size b w S η rr hj hjn _hsize hCb hsep hrr

  obtain ⟨cuts, ell, hne, hcuts⟩ :=
    exists_cuts_of_sparse_thick n j (fun a => b ≤ size a ∧ size a ≤ b + η) hj hjn hsep
  refine ⟨cuts, ell, hne, fun c hc => ?_⟩
  obtain ⟨h1, h2, h3, _h4, h5, h6, _h7, h8, _h9⟩ := hcuts c hc
  refine ⟨h1, h2, h3, h5, h6, h8, ?_, ?_⟩
  · intro k _ hk
    exact (hA ℓ hℓ b w S η j (3 * j + 1) _ _ rr hj hCb le_rfl hk.1 hk.2 hk.1 hk.2 hrr).1
  · intro k k' _ _ hk hk'
    obtain ⟨_, _, e1, e2, e3⟩ :=
      hA ℓ hℓ b w S η j (3 * j + 1) _ _ rr hj hCb le_rfl hk'.1 hk'.2 hk.1 hk.2 hrr
    exact ⟨e1, e2, e3⟩
end Formalism.ExponentWindows
