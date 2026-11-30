-- Prove2me | solution 1 for Formalism.L2.Th1.GD.EigenLocalizationShapes.pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:29:18.986577+00:00
-- url     : https://prove2.me/submissions/1271b1cd-fe5f-4b9f-8eb0-99fb2c5f1bcf

import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_36.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4)
open Formalism.L2.Th1.Top (IsLatH phC)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer)
open Formalism.L2.Th1.G (betaPair)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair jetPairPoly minorProd)
open Formalism.L2.Th1.GD.EigenLocalizationShapes
namespace Formalism.L2.Th1.GD.EigenLocalizationShapes
theorem _root_.solution (hE : EigenFrameE) (hI : IotaOK) {a₀ : ℕ} {b₀ c₀ : ℤ} {dK : ℕ} (ha : 0 < a₀) (hdK : 0 < dK) (lam : ℂ)
    (hlam : lam ≠ 0) (hcm : CmOK a₀ b₀ c₀ dK) {n : Type} [Fintype n] [DecidableEq n] (h : Matrix n n ℂ)
    (Λ : AddSubgroup (n → ℂ)) (θ : (n → ℂ) → ℂ) (p : ℕ) [Fact p.Prime] (hpd : p ∣ dK) (ι : ℂ ≃+* ℂ_[p])
    (hN : LocNorm a₀ b₀ dK ha hdK lam hlam h Λ θ p ι)
    {J : Type} [Fintype J] (v : J → n → ℂ) {H : Type} [Fintype H] [DecidableEq H] {N0 N1 : ℕ}
    (A : J → ((Bool × H) × Fin N0 × Fin N1) → ℂ_[p]) (u : H → ℂ_[p])
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (cE s : E ≃+* E) (δ : E)
    (emb : Bool × H → (E →+* ℂ_[p])) (act : 𝓞 E → (n → ℂ) →ₗ[ℂ] (n → ℂ))
    (hF : IsEigenFrame ι (cmL a₀ b₀ dK ha hdK lam hlam) (ι (Complex.I * ((Real.sqrt dK : ℝ) : ℂ))) h Λ E cE s δ emb act
      v A u) :
    p = dK ∧ ‖ι (Complex.I * ((Real.sqrt dK : ℝ) : ℂ))‖ = ‖(dK : ℂ_[p])‖ ^ (1 / 2 : ℝ) ∧
    ∃ q : ((Bool × H) × Fin N0 × Fin N1) → ((Bool × H) × Fin N0 × Fin N1) → ℂ_[p],
      IsPairFrame (ι : ℂ →+* ℂ_[p]) (cmL a₀ b₀ dK ha hdK lam hlam) h Λ v A u
        (ι (Complex.I * ((Real.sqrt dK : ℝ) : ℂ))) q := by
  have hp : p = dK := (Nat.prime_dvd_prime_iff_eq Fact.out hcm.2.2.2).1 hpd
  have h4 : dK % 4 = 3 := by
    have := hcm.2.2.1
    omega
  obtain ⟨g₁, ε, hIsom, hidx, -, -, -⟩ := hN
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := hF
  exact ⟨hp, (hI dK h4 p ι).1,
    hE a₀ b₀ c₀ dK ha hdK lam hlam hcm n h Λ g₁ hIsom p ι hidx J v f13 hp E cE s δ f1 f2 f3 f4 f5 f6 H emb f7 f8 f9 f10
      act f11 f12 N0 N1 A u f14 f15 f16⟩
end Formalism.L2.Th1.GD.EigenLocalizationShapes
