-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.ev_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:13:33.713119+00:00
-- url     : https://prove2.me/submissions/2fa887be-de3a-471f-bee5-d885636ffb21

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Theorems.hex_5e.hex_2f.Thm_GlobalTheory_EtC_CupSpec_freeGen_res
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_a8.hex_8d.Thm_GlobalTheory_EtC_CupSpec_ev_def

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) {V U : Scheme.{0}} (g : V ⟶ U)
    (x : Sx E p U) : Sec.res g (ev α p s h U x) = ev α p s h V (x.res g) := by
  rw [ev_def, map_res, freeGen_res]
  rfl
end GlobalTheory.EtC.CupSpec
