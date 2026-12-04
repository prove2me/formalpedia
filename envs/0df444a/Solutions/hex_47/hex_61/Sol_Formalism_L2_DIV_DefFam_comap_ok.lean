-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam.comap_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:29.564294+00:00
-- url     : https://prove2.me/submissions/1ce93d02-c5ba-48ea-b39c-5c35584c5ed5

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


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
open Formalism.L2.DIV.DefFam
variable {T T' J : Type} (F : DefFam K G Pl0 T J)
namespace Formalism.L2.DIV.DefFam
theorem _root_.solution [Fintype J] {s : ℕ} (h : F.Ok s) {f : T' → T} (hf : Function.Injective f) (μ0' : T') :
    (F.comap f μ0').Ok s where
  conj := h.conj
  tup_fin := @Finite.of_injective _ _ h.tup_fin f hf
  irr := h.irr
  what₂ t := h.what₂ (f t)
  lifts j t := h.lifts j (f t)
end Formalism.L2.DIV.DefFam
