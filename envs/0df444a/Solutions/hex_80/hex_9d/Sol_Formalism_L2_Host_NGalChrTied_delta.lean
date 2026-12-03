-- Prove2me | solution 1 for Formalism.L2.Host.NGalChrTied.delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:06:26.17468+00:00
-- url     : https://prove2.me/submissions/d7a4a204-30d6-47a4-a587-7ca7d758682a

import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
import Theorems.hex_65.hex_6d.Thm_Formalism_L2_Host_isGalOf_delta_of_deltaRead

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
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace Formalism.L2.Host
namespace NGalChrTied
theorem _root_.solution {D : D7} {C : CharFrame D} {nch : NChoice D} {Tp : TupTied D C nch} (T : NGalChrTied D C nch Tp)
    (hstar : ∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) (a : D.nd.Loc) :
    IsGalOf D a Set.univ ((Units.map (D.ntw.twist₂ a).toMonoidHom).comp (D.ntw.delta (D.ntw.twOf a)))
      (if D.ntw.twSide a then C.delAt (D.nd.l a) else (C.delAt (D.nd.l a))⁻¹) 0 :=
  isGalOf_delta_of_deltaRead D C hstar T.deltaRead a
end NGalChrTied
end Formalism.L2.Host
