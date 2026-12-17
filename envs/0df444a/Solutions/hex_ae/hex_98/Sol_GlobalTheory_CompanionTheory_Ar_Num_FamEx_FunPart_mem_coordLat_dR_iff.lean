-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunPart.mem_coordLat_dR_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:27:20.514697+00:00
-- url     : https://prove2.me/submissions/f957ce9d-a52c-4da4-b736-4c932a140c6b

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
import Definitions.hex_db.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHolds
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChange
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_1c.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerAtOneCompEndo
import Definitions.hex_56.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartRingNoetherianNormalFraction
import Definitions.hex_4e.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPointInChartDominated
import Definitions.hex_1d.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpMapEqFromSpecStalk
import Definitions.hex_38.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeCount
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Fam_mem_coordLat_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunPart
open GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.LieTangent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  {𝔐 : HodgeCpt Y S y} {p : ℕ} {G : GenTors 𝔐 p} {O : Type} [CommRing O] [Algebra O Ω] {c' : ∀ k, J k}
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunPart
theorem _root_.solution (P : ChartPack G O c')
    (hsec : ∀ e, (∃ v, P.toLi v = e) ↔ ∀ q, OnChart 𝔐 O c' q → e ∈ 𝔐.M.lat q)
    (s : CMType H ⊕ CMType H) {r : ℕ} (b : Fin r → 𝔐.Li) (hb : ∀ k, b k ∈ 𝔐.Vgen s) (a : Fin r → Ω) :
    a ∈ coordLat O y (𝔐.dR s) b c' ↔ ∃ v, P.toLi v = ∑ k, a k • b k := by
  rw [Fam.mem_coordLat_iff, hsec]
  have hV : ∑ k, a k • b k ∈ 𝔐.Vgen s := sum_mem fun k _ => Submodule.smul_mem _ _ (hb k)
  constructor
  · intro h q hq
    exact (Submodule.mem_inf.1 (h q hq.1 hq.2)).1
  · intro h q h1 h2
    exact Submodule.mem_inf.2 ⟨h q ⟨h1, h2⟩, hV⟩
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunPart
