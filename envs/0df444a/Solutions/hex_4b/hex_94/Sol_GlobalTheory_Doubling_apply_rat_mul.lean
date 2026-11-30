-- Prove2me | solution 1 for GlobalTheory.Doubling.apply_rat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:12:40.581524+00:00
-- url     : https://prove2.me/submissions/f40c4e42-2014-465c-9cdc-e33e881fb149

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_d3.hex_b4.Thm_GlobalTheory_Doubling_mem_degPSH
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_c0.hex_ad.Thm_GlobalTheory_Doubling_exists_aH_eq_of_mem_ratPts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}
namespace GlobalTheory.Doubling
theorem _root_.solution {μ : (AF F ⊗[F] E)ˣ →* Circle} (hμ : ∀ x : Eˣ, μ (Units.map (inclR (F := F) (AF F)).toMonoidHom x) = 1)
    {s : ℂ} {Φ : GAd σ Q → ℂ} (hΦ : Φ ∈ degPSAd σ Q L a μ s) {γ : GAd σ Q} (hγ : γ ∈ siegelH _ σ Q)
    (hγ' : γ ∈ AdelicU.ratPts σ Q) (g : GAd σ Q) : Φ (γ * g) = Φ g := by
  obtain ⟨x, hx⟩ := exists_aH_eq_of_mem_ratPts ⟨γ, hγ⟩ hγ'
  have := (mem_degPSH.1 hΦ).1 ⟨γ, hγ⟩ g
  rwa [hx, hμ, absE_inclR, one_npow, Circle.coe_one, one_mul, one_mul] at this
end GlobalTheory.Doubling
