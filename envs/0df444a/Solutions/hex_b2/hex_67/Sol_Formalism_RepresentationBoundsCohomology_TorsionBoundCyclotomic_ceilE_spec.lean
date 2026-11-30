-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.ceilE_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:58:31.557488+00:00
-- url     : https://prove2.me/submissions/7a2ac8bd-2019-425f-8d57-052bdbd4708b

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution (d e : ℕ) : e ≤ ceilE (d + 2) e * (d + 1) ∧ ceilE (d + 2) e * (d + 1) < e + (d + 1) := by
  unfold ceilE
  have e1 : d + 2 - 1 = d + 1 := rfl
  rw [e1]
  have h1 := Nat.div_add_mod (e + (d + 1) - 1) (d + 1)
  have h2 := Nat.mod_lt (e + (d + 1) - 1) (Nat.succ_pos d)
  set q := (e + (d + 1) - 1) / (d + 1)
  set r := (e + (d + 1) - 1) % (d + 1)
  have h3 : (d + 1) * q = q * (d + 1) := Nat.mul_comm _ _
  constructor <;> omega
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
