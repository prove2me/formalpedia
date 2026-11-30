-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.lifts_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:36:03.675131+00:00
-- url     : https://prove2.me/submissions/d1698f50-f451-4a14-84c4-95ba2d7aa3c0

import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
import Definitions.hex_c1.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PiNSOfPi
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_65.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_TmulMkLMemInvLOfValAtMemFilC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation TensorProduct
open Formalism.MainNotions.N.Ln34.UnivLinkPf PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' Eπ : LetA O n} {h' M σ : ℕ} {c : ZMod n}
    {α : FrA W π' Eπ h' M c} {β : FrB W π' Eπ h' M c}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {y y' : ℕ} (h : y ≤ y') {z : W.DD T₂} (H : LiftsBy W F π' Eπ h' y c z) :
    LiftsBy W F π' Eπ h' y' c z := by
  obtain ⟨h1, w, hw, h2⟩ := H
  refine ⟨h1, ((PD.p : ℕ) : O) ^ (y' - y) • w, Submodule.smul_mem _ _ hw, ?_⟩
  rw [LinearMap.map_smul_of_tower, show y' = (y' - y) + y by omega, pow_add, mul_smul,
    Nat.add_sub_cancel, ← smul_sub]
  exact Submodule.smul_mem _ _ h2
end Formalism.MainNotions.N.Ln34.LevelExpansions
