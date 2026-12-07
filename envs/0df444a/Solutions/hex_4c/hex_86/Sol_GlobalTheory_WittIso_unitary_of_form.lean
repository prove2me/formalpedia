-- Prove2me | solution 1 for GlobalTheory.WittIso.unitary_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:28:08.420436+00:00
-- url     : https://prove2.me/submissions/da7db344-489b-403b-bf23-870edf684659

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslation
import Theorems.hex_7a.hex_bd.Thm_GlobalTheory_WittIso_form_mulVec
import Theorems.hex_d0.hex_46.Thm_GlobalTheory_WittIso_form_single
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_SiegelNormalForm_form_single
import Theorems.hex_c2.hex_5c.Thm_PI_KEX_form_single
import Theorems.hex_93.hex_bd.Thm_PI_KoszulExact_form_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.WittIso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.WittIso
theorem _root_.solution (g : Matrix (Fin n) (Fin n) E) (h : ∀ x y, form σ J (g *ᵥ x) (g *ᵥ y) = form σ J x y) :
    gᵀ * J * g.map σ = J := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  rwa [form_mulVec, form_single, form_single] at this
end GlobalTheory.WittIso
