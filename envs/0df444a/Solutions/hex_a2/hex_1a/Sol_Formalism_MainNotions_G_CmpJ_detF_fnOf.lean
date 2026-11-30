-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.detF_fnOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:03:47.945188+00:00
-- url     : https://prove2.me/submissions/76eaec87-a4d9-407f-8de4-16493572305c

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
theorem _root_.solution (G : Tau → Matrix (Fin n) (Fin n) ℂ) (s : Tau → ℤ) (M : Tau → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ τ, IsUnit (M τ).det) (c : ℤ) (P : MvPolynomial (Tau × Fin n × Fin n) ℂ) (z : Frames G) :
    detF c z * fnOf G s M P z = (∏ τ, (M τ).det ^ (-c)) * fnOf G (fun τ => s τ + c) M P z := by
  show detF c z * ((∏ τ, (M τ * z.1 τ).det ^ s τ) * _) = (∏ τ, _) * ((∏ τ, (M τ * z.1 τ).det ^ (s τ + c)) * _)
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  unfold detF
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have h1 := (hM τ).ne_zero
  have h2 := (z.2 τ).ne_zero
  rw [Matrix.det_mul, zpow_add₀ (mul_ne_zero h1 h2), mul_zpow _ _ c, _root_.zpow_neg]
  have h3 : (M τ).det ^ c ≠ 0 := zpow_ne_zero _ h1
  generalize (M τ).det ^ c = a at h3 ⊢
  generalize (z.1 τ).det ^ c = b
  generalize ((M τ).det * (z.1 τ).det) ^ s τ = d
  have : a⁻¹ * (d * (a * b)) = (a⁻¹ * a) * (b * d) := by ring
  rw [this, inv_mul_cancel₀ h3, one_mul]
end Formalism.MainNotions.G.CmpJ
