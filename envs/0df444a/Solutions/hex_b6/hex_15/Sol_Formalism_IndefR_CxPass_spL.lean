-- Prove2me | solution 1 for Formalism.IndefR.CxPass.spL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:31:04.349622+00:00
-- url     : https://prove2.me/submissions/4814d5fd-9aec-4f8f-9463-c9cabde61baa

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m} {X : CxData A.fam.amb}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)} {Zsc : DefSub A.fam.amb → IndefScale A.fam.base}
open LevelOperators
namespace Formalism.IndefR.CxPass
theorem _root_.solution (hK : X.KFormL) (j : A.fam.base.J) (t : A.fam.base.Tup) :
    Submodule.span ℂ (Set.range (X.jL j t)) = ⊤ := by
  apply eq_top_iff.mpr
  first
  | rw [← (hK j t).2]
  | rw [← (hK t j).2]
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨_, rfl⟩
end Formalism.IndefR.CxPass
