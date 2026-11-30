-- Prove2me | solution 1 for Formalism.L2.Host.TupTied.psi_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:58:28.308307+00:00
-- url     : https://prove2.me/submissions/6650fbb7-de29-46a0-8323-b5fe3433db20

import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Theorems.hex_ec.hex_63.Thm_Formalism_L2_Host_isPsi_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.L2.Host
namespace TupTied
theorem _root_.solution {D : D7} {C : CharFrame D} {nch : NChoice D} (Tp : TupTied D C nch) (w : D.what₂.places.Pl) :
    ∃ Q, IsPsi (D.what₂.places.resChar w) Q (Tp.psi w) := by
  by_cases hw : D.what₂.muAt w = D.what₂.mu0
  · rw [Tp.psi_un w hw]
    exact ⟨∅, isPsi_one _⟩
  · exact ⟨_, Tp.psi_is w hw⟩
end TupTied
end Formalism.L2.Host
