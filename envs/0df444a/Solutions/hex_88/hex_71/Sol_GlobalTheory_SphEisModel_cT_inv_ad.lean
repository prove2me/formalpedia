-- Prove2me | solution 1 for GlobalTheory.SphEisModel.cT_inv_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:04:10.588056+00:00
-- url     : https://prove2.me/submissions/5020ac34-f248-4658-933d-ada1e6b5fbda

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousLvMat
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_SphEisModel_mul_inv_ad
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT bc)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.SphEisModel
open GlobalTheory.SphEis
open Formalism.UG (cT_mul cT_one)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n j m : ℕ} {J : Matrix (Fin n) (Fin n) E} {C D : Matrix (Fin n) (Fin j) E}
  {Z : Matrix (Fin n) (Fin m) E} {J₀ : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.SphEisModel
theorem _root_.solution (f : Fr σ J C D Z J₀) : cT (sigR (AF F) σ) (adMat F J₀⁻¹) * adMat F J₀ = 1 := by
  have : cT (σ : E →+* E) J₀ = J₀ := by ext a b; exact f.herm₀.1 a b
  conv_lhs => rw [← this, ad_cT (σ := σ) J₀, this]
  rw [← _root_.Formalism.UG.cT_mul, mul_inv_ad f, _root_.Formalism.UG.cT_one]
end GlobalTheory.SphEisModel
