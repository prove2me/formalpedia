-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam3.comap_typesSep3_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:56:57.332466+00:00
-- url     : https://prove2.me/submissions/85fa2e8e-3ccb-4a61-9610-5a0b74f0ac92

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap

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
theorem _root_.solution [Fintype J] {f : T' → T} {μ0' : T'} (hμ : f μ0' = F3.F.μ0) :
    (F3.comap f μ0').TypesSep3 ↔ F3.TypesSep3 := by
  unfold DefFam3.TypesSep3
  show (∀ p ∈ (F3.RI (f μ0')).ixFin3 F3.F.X, ∀ p' ∈ (F3.RI (f μ0')).ixFin3 F3.F.X, p ≠ p' →
      ∀ j, (F3.LI j (f μ0')).DiffAt (F3.tr3 j p) (F3.tr3 j p')) ↔ _
  rw [hμ]
end Formalism.L2.DIV.DefFam3
