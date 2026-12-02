-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration__VB_inj_742643464075
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:47:26.008076+00:00
-- url     : https://prove2.me/submissions/f15ce22b-8940-44cf-b93a-a5a4ffd3bc62

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_64.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenThreeThickLetters
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
theorem _root_.solution (T : LocLat G Qp LL O) : Function.Injective (φVB PD (LL := LL) (V := T.V))  := by
  have hinj : Function.Injective (LinearMap.lTensor T.V PD.φ.toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ PD.φ_inj
  have key : ∀ z : T.V ⊗[Qp] B, φVB PD (LL := LL) (V := T.V) z = LinearMap.lTensor T.V PD.φ.toLinearMap z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [φVB]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro x y hxy
  apply hinj
  rw [← key, ← key]
  exact hxy



