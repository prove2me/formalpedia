-- Prove2me | solution 1 for Formalism.L2.Host.DtTied.muTil_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:30:44.755322+00:00
-- url     : https://prove2.me/submissions/f3f32ea5-5c13-4501-a8a6-31dffc2afeda

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Theorems.hex_46.hex_37.Thm_Formalism_L2_Host_DtTied_rat_val
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary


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
namespace DtTied
theorem _root_.solution {D : D7} {C : CharFrame D} (T : DtTied D C) (j : Fin D.R.m) :
    letI := D.host.cmStar
    ∀ (k : D.host.Eˣ) (z : unitary D.host.E), (z : D.host.E) * D.host.conj (k : D.host.E) = k →
      D.muTil (j.1 + 1) (D.e1Dt z) = ((C.mu0 j).inf k)⁻¹ :=
  T.rat_val (C.mu0 j) _ (T.muTil_eq j)
end DtTied
end Formalism.L2.Host
