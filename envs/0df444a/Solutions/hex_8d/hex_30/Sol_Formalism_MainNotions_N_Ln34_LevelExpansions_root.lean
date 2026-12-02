-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:53.725372+00:00
-- url     : https://prove2.me/submissions/fbf3b512-1ec5-4f93-a364-1dd52f129662

import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
import Theorems.hex_57.hex_c9.Thm_P2M_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_01_9a53430dc151
import Theorems.hex_5a.hex_a8.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_z_dvd
import Theorems.hex_fb.hex_dd.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_expansion_low_coeffs_integral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
  [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] {s' : ℕ} {π' : LetA O n}
  {E : ZMod n → Polynomial O} (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 2 s' π' E) (hs : 2 * s' = PD.p - 1)
  (hs1 : 1 ≤ s') (c : ZMod n)
include hinj hp9 hs
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {ζ : LL} (hζ : IsPrimitiveRoot ζ PD.p) {z : O} (hz : algebraMap O LL z = ζ) :
    ∃ r : O, constantCoeff (W.lev c ζ π') = algebraMap O LL r ∧ (PD.p : O) ∣ r ^ 2 := by
  obtain ⟨-, -, ⟨w, hw⟩, -⟩ := hp9
  obtain ⟨o₀, -, h₀, -⟩ := expansion_low_coeffs_integral W hinj c hζ hz (w : LetA O n)
  refine ⟨o₀ * (z - 1) ^ s', ?_, ?_⟩
  · rw [hw, map_mul, map_pow, map_mul, map_pow, h₀, (levπ01 W c ζ hζ).1, map_mul, map_pow, map_sub, hz,
      map_one]
  · rw [mul_pow, ← pow_mul, mul_comm s', hs]
    exact Dvd.dvd.mul_left (z_dvd hinj hζ hz) _
end Formalism.MainNotions.N.Ln34.LevelExpansions
