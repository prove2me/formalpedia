-- Prove2me | solution 1 for P2M_GlobalTheory_ChainPts_Examples__frob_act_eb88244e1dbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:33.470493+00:00
-- url     : https://prove2.me/submissions/5a8dcfaf-9635-4da5-a855-b6edad8c9d04

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_41.hex_5c.Thm_GlobalTheory_MixedLocalChains_FrobQuot_appTop_absFrob_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory GlobalTheory.ChainPts
open GlobalTheory.ChainPts.Examples₂
open GlobalTheory.MixedLocalChains.ChainOne
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  (χ : Λ →+* ℤ)
variable {χ}
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.ChainPts.Examples₂
theorem _root_.solution (h : (p : Γ((fibI p B).subscheme, ⊤)) = 0) {M : AM B Λ} (c : Λ) (g : Γ(B.X, ⊤))
    (hM : (M.ρ c : M.V ⟶ M.V) = smulHom M.V g) :
    ((frobA p h M).ρ c : (frobA p h M).V ⟶ (frobA p h M).V) = smulHom _ (g ^ p) := by
  change (frobFun p h).map (M.ρ c : M.V ⟶ M.V) = _
  rw [hM]
  unfold frobFun
  rw [Functor.comp_map, VB.pullback_map_smulHom, GlobalTheory.MixedLocalChains.FrobQuot.appTop_absFrob_comp p B h g, ← map_pow]
  exact pushforward_map_smulHom _ _ _
end GlobalTheory.ChainPts.Examples₂
