-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.nrmA_mem_AdFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:26:51.16518+00:00
-- url     : https://prove2.me/submissions/8150e07f-5352-4c69-afde-64194c7b5412

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_7e.hex_37.Thm_Formalism_MainNotions_G_CmpJ_DetTw_fac_eq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau]
variable {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {c : ℤ}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (X : DetTw S emb c) (g : UPts σ J (FiniteAdeleRing (𝓞 F) F) → Frames (gramC J emb) → ℂ) :
    nrmA X g ∈ AdFun S emb ↔ g ∈ AdFun S emb := by
  constructor
  · intro h γ hγ x x' κ hx y y' hy
    have h1 : X.fac x' y * g x' y = (S.chi κ : ℂ) * (X.fac x y' * g x y') := h γ hγ x x' κ hx y y' hy
    rw [X.fac_eq γ hγ x x' κ hx y y' hy] at h1
    apply mul_left_cancel₀ (X.fac_ne x y')
    rw [h1]; ring
  · intro h γ hγ x x' κ hx y y' hy
    show X.fac x' y * g x' y = (S.chi κ : ℂ) * (X.fac x y' * g x y')
    rw [X.fac_eq γ hγ x x' κ hx y y' hy, h γ hγ x x' κ hx y y' hy]; ring
end Formalism.MainNotions.G.CmpJ
