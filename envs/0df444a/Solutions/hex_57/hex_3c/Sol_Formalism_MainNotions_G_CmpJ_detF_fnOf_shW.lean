-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.detF_fnOf_shW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:51.839398+00:00
-- url     : https://prove2.me/submissions/cc337079-343c-4a25-a853-07e6061caeb8

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_a2.hex_1a.Thm_Formalism_MainNotions_G_CmpJ_detF_fnOf
import Theorems.hex_9a.hex_62.Thm_Formalism_MainNotions_G_CmpJ_shiftOf_shW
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
theorem _root_.solution (hn : 0 < n) (G : Tau → Matrix (Fin n) (Fin n) ℂ) (lam : Tau → DomWeight n) (c : ℤ)
    (M : Tau → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ τ, IsUnit (M τ).det)
    (P : MvPolynomial (Tau × Fin n × Fin n) ℂ) (z : Frames G) :
    detF c z * fnOf G (shiftOf (fun τ => shW (lam τ) c)) M P z = (∏ τ, (M τ).det ^ (-c)) * fnOf G (shiftOf lam) M P z := by
  rw [detF_fnOf G _ M hM c P z, shiftOf_shW hn lam c]
end Formalism.MainNotions.G.CmpJ
