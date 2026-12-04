-- Prove2me | solution 1 for Formalism.IndefR.CxPass.lift_good_part_complex_eq_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:09:22.614177+00:00
-- url     : https://prove2.me/submissions/fffffa29-a258-45de-9ed6-6fc2951b84f4

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_1f.hex_8c.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_range_opV
import Theorems.hex_c0.hex_66.Thm_Formalism_IndefR_CxPass_LevelOperators_goodR_eq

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
theorem _root_.solution {j : A.fam.base.J} {t : A.fam.base.Tup} {ρ : G → X.FLC j t →ₗ[ℂ] X.FLC j t}
    {gW : Representation ℂ G (X.W j)}
    (H : Hyp A.fam.base.v0.embedding (X.jL j t) (A.fam.L j t).r ρ gW (X.θ' j t)) {cv : CrdV A.fam.amb} {b : Bool}
    {ℓ : Lvl K G} (hv : cv.v0L X.zs b j t = BlockGood.goodR (A.fam.L j t) ℓ) :
    X.goodPartComplexPoints cv b j t = LinearMap.range (opV A.fam.base.v0.embedding ρ (goodAt ℓ.X ℓ.P ℓ.ψ)) := by
  have h1 : X.goodPartComplexPoints cv b j t =
      Submodule.span ℂ ((X.jL j t) '' (cv.v0L X.zs b j t : Set (A.fam.amb.FL j t))) := rfl
  rw [h1, hv, goodR_eq (A.fam.L j t) ℓ, ← H.range_opV]
end Formalism.IndefR.CxPass
