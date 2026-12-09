-- Prove2me | solution 1 for Formalism.L2.Col.fv_psi_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:05.28228+00:00
-- url     : https://prove2.me/submissions/35db5730-4f21-4996-86ec-ca1843856c59

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Theorems.hex_e9.hex_ac.Thm_Formalism_L2_Col_fv_rho_prV
import Theorems.hex_8c.hex_9f.Thm_Formalism_L2_Col_fv_prV_pullV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ae.hex_cb.Thm_Formalism_L2_Col_BasePi_conj_notMem
import Theorems.hex_8d.hex_a0.Thm_Formalism_UG_P_afsplit_prV_inclE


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
variable (h : BasePi ST π)
namespace Formalism.L2.Col
theorem _root_.solution {P : Pl E} (hP : P ∈ ST) (hov : IsOver v P) (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (z : Fin n → E)
    (hz : cO E π • z ∈ Formalism.UG.CS.globLat y (stdLat E n))
    (ht : (((bc (prV (E := E) v) y)⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)).1 *ᵥ
        fun a => inclE (F := F) (v.adicCompletion F) (z a)) ∈ baseDualV hc n ST v) :
    rll_psi hc n v h P ⟨_, ht⟩ = Ideal.Quotient.mk P.asIdeal (cO E π) * redA P (pullV y z (lastIdx n)) := by
  have hm : iA F E (algebraMap (𝓞 E) E (cO E π)) * pullV y z (lastIdx n) ∈ Formalism.L2.Herm.intAf F E := by
    rw [← pullV_osmul]
    exact (mem_globLat y _).1 hz _
  rw [redA_spec P (h.conj_notMem hP) hm, ← fv_rho_prV v hov]
  show rll_rho v P _ = rll_rho v P _
  congr 1
  apply Subtype.ext
  show inclE (F := F) (v.adicCompletion F) (star (algebraMap (𝓞 E) E π)) * _ =
    prV (E := E) v (iA F E (algebraMap (𝓞 E) E (cO E π)) * pullV y z (lastIdx n))
  rw [map_mul, afsplit_prV_inclE, fv_prV_pullV, algebraMap_cO]
end Formalism.L2.Col
