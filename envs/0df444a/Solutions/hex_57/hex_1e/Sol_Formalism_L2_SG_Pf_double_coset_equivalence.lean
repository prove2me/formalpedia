-- Prove2me | solution 1 for Formalism.L2.SG.Pf.double_coset_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:32:29.589429+00:00
-- url     : https://prove2.me/submissions/3e86816e-573a-44f4-ae44-cda55ad7cddb

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Theorems.hex_83.hex_ce.Thm_Formalism_L2_SG_Pf_dcrel_symm
import Theorems.hex_73.hex_88.Thm_Formalism_L2_SG_Pf_dcrel_trans
import Theorems.hex_78.hex_29.Thm_Formalism_L2_SG_TermDef_dcrel_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T)
variable (P : LFlag S r T' → Prop)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : EqIff Λ F P := by
  intro x y
  constructor
  · intro h
    have hq := Quot.eqvGen_exact h
    clear h
    induction hq with
    | rel a b hab => exact hab
    | refl a => exact dcrel_refl Λ F a.1
    | symm a b _ ih => exact dcrel_symm Λ F ih
    | trans a b c _ _ ih1 ih2 => exact dcrel_trans Λ F ih1 ih2
  · intro h
    exact Quot.sound h
end Formalism.L2.SG.Pf
