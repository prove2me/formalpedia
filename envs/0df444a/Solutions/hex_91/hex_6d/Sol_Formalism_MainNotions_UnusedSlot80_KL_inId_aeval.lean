-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KL.inId_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:20:12.578134+00:00
-- url     : https://prove2.me/submissions/ac091a53-6e76-4f0f-8b6c-109afc0fc343

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Theorems.hex_0d.hex_06.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_add
import Theorems.hex_7a.hex_c2.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_smul
import Theorems.hex_35.hex_c9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL_inId___b6c74ef82271
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
namespace Formalism.MainNotions.UnusedSlot80.KL
theorem _root_.solution (hS : PsStable W) {a : ZMod n} {e : ℕ} {α : ℕ → ℤ} (P : Polynomial O) :
    ∀ f, InId W a e α f →
      InId W a e α (Polynomial.aeval ((W.γE W.gam).toLinearMap : Module.End O W.EE) P f) := by
  induction P using Polynomial.induction_on with
  | C c => intro f hf; rw [Polynomial.aeval_C]; exact inId_smul W hf c
  | add p q hp hq =>
    intro f hf; rw [map_add, LinearMap.add_apply]; exact inId_add W (hp f hf) (hq f hf)
  | monomial k c ih =>
    intro f hf
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, Polynomial.aeval_X]
    exact ih _ (inId_γ W hS hf)
end Formalism.MainNotions.UnusedSlot80.KL
