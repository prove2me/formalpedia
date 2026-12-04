-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam3.comap_ok_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:27:12.161082+00:00
-- url     : https://prove2.me/submissions/277c8b91-e1eb-4804-b98a-08634bbde104

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Theorems.hex_47.hex_61.Thm_Formalism_L2_DIV_DefFam_comap_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
open Formalism.L2.DIV.DefFam3
variable {I0 Ty T T' J : Type} (F3 : DefFam3 K G Pl0 I0 Ty T J)
namespace Formalism.L2.DIV.DefFam3
theorem _root_.solution [Fintype J] {s : ℕ} (h : F3.Ok3 s) {f : T' → T} (hf : Function.Injective f) (μ0' : T') :
    (F3.comap f μ0').Ok3 s where
  ok2 := F3.F.comap_ok h.ok2 hf μ0'
  what₂ t := h.what₂ (f t)
  lifts j t := h.lifts j (f t)
end Formalism.L2.DIV.DefFam3
