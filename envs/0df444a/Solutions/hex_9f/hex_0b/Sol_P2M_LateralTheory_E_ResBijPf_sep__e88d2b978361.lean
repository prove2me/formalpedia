-- Prove2me | solution 1 for P2M_LateralTheory_E_ResBijPf_sep__e88d2b978361
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:57.788382+00:00
-- url     : https://prove2.me/submissions/ab160def-b3ee-483b-a8a2-c0df8c4f01b3

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_97.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_ResBijPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ResBijPf
namespace LateralTheory.E.ResBijPf
theorem _root_.solution {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}} (S : Sieve U) (hS : S ∈ Scheme.etaleTopology U)
    (y z : Sec F U) (h : ∀ (V : Scheme.{0}) (g : V ⟶ U), S.arrows g → Sec.res g y = Sec.res g z) : y = z := by
  have h1 := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ F.obj (forget (ModuleCat.{1} (ULift.{1} R)))).1 F.cond)
  exact (h1 S hS).isSeparatedFor.ext (fun V g hg => h V g hg)
end LateralTheory.E.ResBijPf
