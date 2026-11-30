-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LiftingTheory_lifta___Inv_d4b2a6db7fbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:34.978492+00:00
-- url     : https://prove2.me/submissions/855355e3-de3e-4a00-afd2-e66ce40fc364

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_41.hex_f3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta___spec_7b04f26ea967
import Theorems.hex_11.hex_50.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta____cancel_60db67ff708a
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c5.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_gammaD_semilinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA
attribute [local instance] lifta_towZ
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (R : lifta_Ring W) (T : LocLat G Qp LL O) (c : W.EE)
    (hc : algebraMap (LetA O n) W.EE W.π₀ * c = 1) :
    ∀ x ∈ lifta_Inv W T, lifta_δ W T c x ∈ lifta_Inv W T := by
  intro x hx δ hδ
  apply lifta_π₀_cancel W T c hc
  have h1 : W.π₀ • W.γD T δ (lifta_δ W T c x) = W.γD T δ (W.π₀ • lifta_δ W T c x) := by
    rw [gammaD_semilinear, R.πΔ δ hδ]
  rw [h1, lifta_δ_spec W T c hc, map_sub, hx δ hδ]
  congr 1
  change W.γD T δ (W.γD T W.gam x) = W.γD T W.gam x
  rw [← W.γD_mul, mul_comm, W.γD_mul, hx δ hδ]
end Formalism.MainNotions.LiftingTheory
