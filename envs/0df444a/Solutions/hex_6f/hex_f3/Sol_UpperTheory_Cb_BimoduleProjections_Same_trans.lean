-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.Same.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:51:09.607129+00:00
-- url     : https://prove2.me/submissions/deee6465-9bdb-4be2-9bd6-5d7c0f0233f0

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
variable {q : ℕ} {i : ℤ} {B Y0 Y1 : Scheme.{0}} {p : Y0 ⟶ B} {g : Y1 ⟶ Y0}
namespace UpperTheory.Cb.BimoduleProjections
namespace Same
theorem _root_.solution {S S' S'' : Scheme.{0}} {t : S ⟶ B} {t' : S' ⟶ B} {t'' : S'' ⟶ B} (h : Same q i p g t t')
    (h' : Same q i p g t' t'') : Same q i p g t t'' :=
  ⟨fun m => (h.1 m).trans (h'.1 m), fun m => (h.2.1 m).trans (h'.2.1 m), h.2.2.trans h'.2.2⟩
end Same
end UpperTheory.Cb.BimoduleProjections
