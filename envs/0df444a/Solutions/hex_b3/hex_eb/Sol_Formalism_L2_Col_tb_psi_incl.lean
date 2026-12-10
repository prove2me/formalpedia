-- Prove2me | solution 1 for Formalism.L2.Col.tb_psi_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:18:50.138635+00:00
-- url     : https://prove2.me/submissions/ff1bee32-57ee-45ec-9af9-b54813aa1c36

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_fc.hex_3d.Thm_Formalism_L2_Col_rll_rho_incl_mul
import Theorems.hex_84.hex_a0.Thm_Formalism_L2_Col_rll_rho_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
  (h : BasePi ST π)
namespace Formalism.L2.Col
theorem _root_.solution {P : Pl E} (hov : IsOver v P) (t : baseDualV hc n ST v) (x : Fin n → E) (r : 𝓞 E)
    (ht : t.1 = fun a => inclE (F := F) (v.adicCompletion F) (x a))
    (hr : algebraMap (𝓞 E) E r = star (algebraMap (𝓞 E) E π) * x (lastIdx n)) :
    rll_psi hc n v h P t = Ideal.Quotient.mk P.asIdeal r := by
  have hm : inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E r) * ((1 : Formalism.BasicNotions.intV E v) : E ⊗[F] v.adicCompletion F) ∈
      Formalism.BasicNotions.intV E v := mul_mem (rll_incl_int v r) (one_mem _)
  have h1 := rll_rho_incl_mul v P r 1 hm
  rw [rll_rho_one v hov, mul_one] at h1
  rw [← h1]
  show rll_rho v P _ = rll_rho v P _
  congr 1
  apply Subtype.ext
  show inclE (F := F) (v.adicCompletion F) (star (algebraMap (𝓞 E) E π)) * t.1 (lastIdx n) =
    inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E r) * ((1 : Formalism.BasicNotions.intV E v) : E ⊗[F] v.adicCompletion F)
  rw [ht, ← map_mul, ← hr]
  exact (mul_one _).symm
end Formalism.L2.Col
