-- Prove2me | solution 1 for Formalism.UG.P.split_group_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T12:24:24.468428+00:00
-- url     : https://prove2.me/submissions/2748e872-329c-4314-bc7e-ede1212645fb

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Theorems.hex_f8.hex_94.Thm_Formalism_UG_P_unitary_group_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
namespace Formalism.UG.P
theorem _root_.solution : Formalism.UG.SplitPts := by
  intro F E _ _ _ n _ _ σ J R _ _ φ hφ
  have hc : (φ : E ⊗[F] R →+* R × R).comp (sigR σ R) = (swapR R).comp φ := RingHom.ext hφ
  obtain ⟨e, he⟩ := unitary_group_transport (E ⊗[F] R) (R × R) n (sigR σ R) (swapR R) φ hc
    (J.map (inclE (F := F) R))
  exact ⟨e, he⟩
end Formalism.UG.P
