-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifta_inv_of_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:23:45.539458+00:00
-- url     : https://prove2.me/submissions/65a5e826-0c64-492f-bb9e-19cce8d4cf38

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_d0.hex_d7.Thm_Formalism_MainNotions_LiftingTheory_lifta_qpow_bij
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
theorem _root_.solution (W : LocWach PD LL O v n) (R : lifta_Ring W) (T : LocLat G Qp LL O) (M : ℕ)
    (y : W.DD T) (hy : ∀ δ ∈ W.DelF, W.γD T δ (qp W ^ M • y) = qp W ^ M • y) :
    ∀ δ ∈ W.DelF, W.γD T δ y = y := by
  intro δ hδ
  apply (lifta_qpow_bij W R T M).1
  change qp W ^ M • W.γD T δ y = qp W ^ M • y
  have h := hy δ hδ
  rw [gammaD_semilinear, (W.AΔ.pow_mem (lifta_qΔ W R.πΔ) M) δ hδ] at h
  exact h
end Formalism.MainNotions.LiftingTheory
