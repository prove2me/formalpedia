-- Prove2me | solution 1 for GlobalTheory.ThK.ConeEuler.SuppOne.comp_of_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:38.315644+00:00
-- url     : https://prove2.me/submissions/61f9907d-1402-4202-8fd4-4c61c75a38b4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
import Theorems.hex_37.hex_dc.Thm_GlobalTheory_ThK_ConeEuler_SuppOne_evI_eFin
import Theorems.hex_69.hex_7d.Thm_GlobalTheory_ThK_ConeEuler_SuppOne_evFin_eInf
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_ThK_ConeEuler_SuppOne_evFin_eFin_ne
import Theorems.hex_43.hex_3b.Thm_GlobalTheory_ThK_ConeEuler_SuppOne_evI_one_sub_eInf
import Theorems.hex_8a.hex_66.Thm_GlobalTheory_ThK_ConeEuler_SuppOne_idemU_eq_one
import Theorems.hex_99.hex_6e.Thm_GlobalTheory_ThK_ConeEuler_SuppOne_idemU_eq_self
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ThK.ConeEuler.SuppOne
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.ConeEuler.SuppOne
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (X : Spc F E n) (g : UA σ X.J) :
    (∀ v : Pl F, g ∈ UAt σ X (evFin F v) → compAt σ X.J v g = g ∧ compArch σ X.J g = 1 ∧
      ∀ w : Pl F, w ≠ v → compAt σ X.J w g = 1) ∧
    (g ∈ UAt σ X (evI F) → compArch σ X.J g = g ∧ ∀ v : Pl F, compAt σ X.J v g = 1) := by
  refine ⟨fun v hg => ⟨?_, ?_, fun w hw => ?_⟩, fun hg => ⟨?_, fun v => ?_⟩⟩
  · exact idemU_eq_self _ g (hg _ (by rw [map_sub, map_one, eFin, GlobalTheory.LatVac.evFin_liftV, sub_self]))
  · exact idemU_eq_one _ g (hg _ (evFin_eInf v))
  · exact idemU_eq_one _ g (hg _ (evFin_eFin_ne hw))
  · exact idemU_eq_self _ g (hg _ evI_one_sub_eInf)
  · exact idemU_eq_one _ g (hg _ (evI_eFin v))
end GlobalTheory.ThK.ConeEuler.SuppOne
