-- Prove2me | solution 1 for Formalism.IndefR.CxPass.LevelOperators.opF_goodAt_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:46:09.965717+00:00
-- url     : https://prove2.me/submissions/9d6c20e3-9c37-4895-ae33-0fd98ade9df8

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_f0.hex_7f.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_mul
import Theorems.hex_0f.hex_cc.Thm_Formalism_IndefR_CxPass_LevelOperators_goodAt_idem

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
open Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G] {F : Type} [AddCommGroup F] [Module K F]
namespace Formalism.IndefR.CxPass.LevelOperators
theorem _root_.solution (r : Representation K G F) (Xc : Finset (G → K)) (hX : ∀ χ ∈ Xc, IsAbsIrrChar χ)
    (P : Subgroup G) (ψ : P →* Kˣ) : opF r (goodAt Xc P ψ) ∘ₗ opF r (goodAt Xc P ψ) = opF r (goodAt Xc P ψ) := by
  rw [← opF_mul, goodAt_idem Xc hX P ψ]
end Formalism.IndefR.CxPass.LevelOperators
