-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_Nl___78affb5a84cc
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:17:49.996269+00:00
-- url     : https://prove2.me/submissions/2afca1cf-5eb2-481f-9007-85277e8484fd

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
theorem _root_.solution (T : LocLat G Qp LL O) (i : ZMod n) (δ : W.Gam) {x : W.DD T} (hx : x ∈ W.Nl T i) :
    W.γD T δ x ∈ W.Nl T i  := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hl : letγ (n := n) (W.γ₀ δ) (letE (O := O) i) = letE i := by
    funext j
    simp [letγ, letE, Pi.single_apply]
  refine ⟨W.γD T δ y, W.N_Γ T δ y hy, ?_⟩
  show (letE (O := O) i : LetA O n) • (W.γD T δ y) = W.γD T δ ((letE (O := O) i : LetA O n) • y)
  rw [← algebraMap_smul W.EE (letE (O := O) i : LetA O n) y, W.γD_smul, W.γE_ext, hl, algebraMap_smul]



