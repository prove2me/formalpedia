-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.mem_ValC_shW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:26:49.0897+00:00
-- url     : https://prove2.me/submissions/f6d78c17-0058-433f-867e-c9d24335821f

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_59.hex_7a.Thm_Formalism_MainNotions_G_CmpJ_detF_fnOf_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d7.hex_d5.Thm_Formalism_L2_Forms_CSpan_shW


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
theorem _root_.solution (hn : 0 < n) (G : Tau → Matrix (Fin n) (Fin n) ℂ) (lam : Tau → DomWeight n) (c : ℤ) (a : ℂ) (ha : a ≠ 0)
    (h : Frames G → ℂ) :
    h ∈ ValC G (fun τ => shW (lam τ) c) ↔ (fun z => a * detF c z * h z) ∈ ValC G lam := by
  unfold ValC
  rw [CSpan_shW lam (fun _ => c)]
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨a • P, Submodule.smul_mem _ a hP, ?_⟩
    funext z
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, detF_fnOf_one hn]
  · rintro ⟨P, hP, hPh⟩
    refine ⟨a⁻¹ • P, Submodule.smul_mem _ _ hP, ?_⟩
    funext z
    have h1 : fnOf G (shiftOf lam) 1 P z = a * detF c z * h z := congrFun hPh z
    rw [← detF_fnOf_one hn G lam c P z] at h1
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have h2 : detF c z * fnOf G (shiftOf (fun τ => shW (lam τ) c)) 1 P z = detF c z * (a * h z) := by rw [h1]; ring
    rw [mul_left_cancel₀ (detF_ne c z) h2, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
end Formalism.MainNotions.G.CmpJ
