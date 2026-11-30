-- Prove2me | solution 1 for UpperTheory.V.B5.mk_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:38:27.499272+00:00
-- url     : https://prove2.me/submissions/95e508a5-efb2-4ccf-a14c-f945f317195a

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_2d.hex_fb.Thm_UpperTheory_V_B5_mem_zpowers_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}
namespace UpperTheory.V.B5
theorem _root_.solution {c : Γ} (h2 : c * c = 1) (g h : Γ) : Qc.mk c g = Qc.mk c h ↔ h = g ∨ h = c * g := by
  refine QuotientGroup.eq.trans ((mem_zpowers_iff h2 _).trans ?_)
  rw [inv_mul_eq_one, inv_mul_eq_iff_eq_mul, mul_comm g c, eq_comm]
end UpperTheory.V.B5
