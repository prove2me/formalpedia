-- Prove2me | solution 1 for Formalism.L2.Col.gco_chi_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:36:06.524263+00:00
-- url     : https://prove2.me/submissions/0e072f36-c48c-43fc-93fd-eba33488d8cd

import Definitions.hex_64.hex_e6.Def_Formalism_LocalToGlobal_Columns_TiedGlLoc
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_d5.hex_75.Def_Formalism_LocalToGlobal_Columns_TiedGlCore
import Theorems.hex_14.hex_07.Thm_Formalism_L2_Col_UnipMod_exists_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
  (v : HeightOneSpectrum (𝓞 F)) (spl : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
  (halg : ∀ a : v.adicCompletion F, spl ((1 : E) ⊗ₜ[F] a) = (a, a))
  (w : Pl E) (hw : ∀ a ∈ w.asIdeal, gloRho v spl halg (oToS F E a) = 0)
variable (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
namespace Formalism.L2.Col
theorem _root_.solution (H : Subgroup (GLG E n SG)) (lam : H →* ℂˣ) (x : levU hc n ST SG H) :
    ‖((levTyp lam x : ℂˣ) : ℂ)‖ = 1 := by
  have hfin : Finite (GLG E n SG) := inferInstance
  have hfo : IsOfFinOrder (levRed hc n ST SG H x) := isOfFinOrder_of_finite _
  obtain ⟨N, hN, hpow⟩ := hfo.exists_pow_eq_one
  have h1 : (levTyp lam x) ^ N = 1 := by
    show ((lam (levRed hc n ST SG H x))⁻¹) ^ N = 1
    rw [inv_pow, ← map_pow, hpow, map_one, inv_one]
  have h2 : ((levTyp lam x : ℂˣ) : ℂ) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 hN.ne'
end Formalism.L2.Col
