-- Prove2me | solution 1 for PositivityTheory.ThKCT.Fr.inclR_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:38:22.502172+00:00
-- url     : https://prove2.me/submissions/49ab908e-5e52-4889-8cea-ea6d98ea8233

import Definitions.hex_e2.hex_a1.Def_Development_WeilBound_ThetaLifts_SmallCones_ColsOfMul
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_b0.hex_ef.Thm_PositivityTheory_ThKG_Tow_Levi_exists_UA
import Theorems.hex_cf.hex_45.Thm_PositivityTheory_ThKG_Tow_Levi_sig_sig
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Fr
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKG.Tow.Levi (sig_sig cA_cA exists_UA)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
variable {ε : E} {A' : Matrix (Fin n₁ ⊕ Fin 2) (Fin n) E}
namespace PositivityTheory.ThKCT.Fr
theorem _root_.solution : Function.Injective (inclR (F := F) (E := E) (AF F)) :=
  haveI : Nontrivial (AF F ⊗[F] E) := by
    haveI : Nontrivial (AF F) := (AdeleRing.algebraMap_injective (𝓞 F) F).nontrivial
    infer_instance
  (inclR (F := F) (E := E) (AF F)).injective
end PositivityTheory.ThKCT.Fr
