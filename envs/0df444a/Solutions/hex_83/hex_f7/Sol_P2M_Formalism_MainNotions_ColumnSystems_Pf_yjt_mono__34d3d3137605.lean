-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_yjt_mono__34d3d3137605
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:13:06.506913+00:00
-- url     : https://prove2.me/submissions/5af06f70-d04d-4a6c-97e5-e13e7573c5de

import Definitions.hex_bc.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SrcHalf
import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
import Theorems.hex_d7.hex_e8.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_ycond_mono__bda344491578

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {K : Type*} [CommRing K] {N r : ℕ} [NeZero r] (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ)
    {M M' : Fin q → WithTop ℤ} (h : ∀ k, M' k ≤ M k) : Yjt K (r := r) LL J M' ≤ Yjt K (r := r) LL J M :=
  inf_le_inf_left _ (iInf_mono fun k => ycond_mono' (K := K) (r := r) LL (J k) (h k))
end Formalism.MainNotions.ColumnSystems.Pf
