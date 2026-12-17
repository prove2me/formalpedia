-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.tied_overlap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:56:13.574143+00:00
-- url     : https://prove2.me/submissions/5f78aad1-8c82-4342-af5d-208d27b9d8cb

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_d3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderFlatBaseChangeStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Definitions.hex_a8.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChange
import Definitions.hex_84.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPointsStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_5f.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpanStatement
import Definitions.hex_82.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSubgroupBaseChangeStatement
import Definitions.hex_c6.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorsionInjectiveStatement
import Definitions.hex_81.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralPointsEqOfGenericStatement
import Definitions.hex_a7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeRelayStatement
import Definitions.hex_99.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionNoetherianChartStatement
import Definitions.hex_5e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeTotal
import Theorems.hex_0a.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_tie__ecd4f09177b6
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_71.Thm_GlobalTheory_T_integral_points_eq_of_generic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  {𝔐 : HodgeCpt Y S y} {p : ℕ} {G : GenTors 𝔐 p} {O : Type} [CommRing O] [Algebra O Ω] {s t : ∀ k, J k}
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
theorem _root_.solution (hs : mseg y s ≠ 0) (P₁ : ChartPack G O s) (P₂ : ChartPack G O t)
    (h1 : spMap (algebraMap (ovl O y s t) Ω) ≫ spMap (algebraMap (CR O y s) (ovl O y s t)) ≫ P₁.x = 𝔐.ξ)
    (h2 : spMap (algebraMap (ovl O y s t) Ω) ≫ spMap (algebraMap (CR O y t) (ovl O y s t)) ≫ P₂.x = 𝔐.ξ) :
    spMap (algebraMap (CR O y t) (ovl O y s t)) ≫ P₂.x = spMap (algebraMap (CR O y s) (ovl O y s t)) ≫ P₁.x := by
  have hr : ∀ c', mseg y c' / mseg y s ∈ (algebraMap (ovl O y s t) Ω).range := fun c' =>
    ⟨⟨_, (le_sup_left : CR O y s ≤ ovl O y s t) (ratio_mem c' s)⟩, rfl⟩
  exact GlobalTheory.T.integral_points_eq_of_generic 𝔐.X Ω 𝔐.ξ (∀ k, J k) (mseg y) (tie' 𝔐) s hs (ovl O y s t) Subtype.val_injective hr _ _ h2 h1
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
