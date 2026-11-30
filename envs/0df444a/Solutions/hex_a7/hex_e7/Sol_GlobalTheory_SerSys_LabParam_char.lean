-- Prove2me | solution 1 for GlobalTheory.SerSys.LabParam.char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:34:04.985252+00:00
-- url     : https://prove2.me/submissions/1b283e38-7a1a-4bec-b15a-3d1415ed8179

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Theorems.hex_65.hex_10.Thm_GlobalTheory_SerSys_Loc_tamePart_tame
import Theorems.hex_c0.hex_4c.Thm_GlobalTheory_SerSys_Loc_irrSm_det
import Theorems.hex_77.hex_0a.Thm_GlobalTheory_SerSys_Loc_prod_linear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a7.hex_81.Thm_GlobalTheory_GLp_Model_hasLab_tame
import Theorems.hex_ff.hex_98.Thm_GlobalTheory_GLp_Model_isCharLab_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
attribute [local instance] GlobalTheory.SerSys.factTypePrime
namespace GlobalTheory.SerSys
namespace LabParam
theorem _root_.solution {D : D7} {L : ∀ k, LabelDatum (D.host.g k)} {rc : Corr D} (h : LabParam D L rc) (k : Fin 2)
    (v : D.nd.PlG k) (χ : (ZMod (D.host.g k))ˣ →* ℂˣ) (u : (ZMod (D.host.g k))ˣ)
    (hu : algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k)) u = (L k).gen 1) :
    D.naut.inePol (rc k v 1 (Rep.of (Model.detRep 1 (Model.tame χ)))) (D.ntypes.tg k v) = X - C ((χ u : ℂˣ) : ℂ) := by
  obtain ⟨c, hc⟩ := Model.isCharLab_exists (L k) χ
  rw [hc.2 u hu, ← Loc.prod_linear]
  exact h k v 1 _ (Loc.irrSm_det (Loc.tamePart_tame χ)) _ ((Model.hasLab_tame (L k) hc χ).2 rfl)
end LabParam
end GlobalTheory.SerSys
