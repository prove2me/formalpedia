-- Prove2me | solution 1 for Formalism.L2.Col.tud_prk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:40.828459+00:00
-- url     : https://prove2.me/submissions/b8c333d8-07a6-455d-937c-8a41655ef5c1

import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Theorems.hex_96.hex_c8.Thm_Formalism_L2_Col_tud_unit
import Theorems.hex_06.hex_3a.Thm_Formalism_L2_Col_tud_unit_mk
import Theorems.hex_7b.hex_dc.Thm_Formalism_L2_Col_modP_ext_spec
import Theorems.hex_30.hex_3b.Thm_Formalism_L2_Col_sepElt_of_ok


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
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) {n : ℕ} [NeZero n]
  {cls : Type} (s : cls → DecoSet X.E n (Pr.vT u) Pr.vGs) (Q : StepCrd Pr σ₀ n fun c => (s c).1.L)
namespace Formalism.L2.Col
theorem _root_.solution (P : Pr.vT u) (c : cls) (I : Ideal (𝓞 X.E)) (hI : I = P.1.asIdeal) (g : Module.Dual (𝓞 X.E ⧸ P.1.asIdeal) ((s c).lk P))
    (y : Sp X.E n) (hy : y ∈ Q.lat c ⊔ I • dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)) :
    g (tiePrk hc hPr σ₀ u s Q P c I hI ⟨y, hy⟩) = modP.ext P.1 ((s c).1.kerAt P) g y := by
  have hy' : y ∈ (s c).1.LshKer P := tie_Lk_eq hc hPr σ₀ u s Q c P I hI ▸ hy
  have hm : (tieInv hPr u P * cO X.E (Pr.piT u)) • y ∈ (s c).1.kerAt P := by
    rw [mul_smul]
    exact Submodule.smul_mem _ _ (lv_smul_LshKer_mem (s c) (sepElt_of_ok hPr u) P hy')
  have h1 := modP.ext_spec P.1 ((s c).1.kerAt P) g y (tud_unit hPr u P) hm
  rw [tud_unit_mk, one_mul] at h1
  rw [h1]
  congr 1
  show modP.mk P.1 _ ⟨tieInv hPr u P • cO X.E (Pr.piT u) • y, _⟩ = _
  congr 1
  exact Subtype.ext (mul_smul _ _ _).symm
end Formalism.L2.Col
