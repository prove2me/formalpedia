-- Prove2me | solution 1 for PositivityTheory.ThKCT.Fr.levi_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:28:38.501368+00:00
-- url     : https://prove2.me/submissions/2704d61c-282a-4d00-b894-11adf963af53

import Definitions.hex_e2.hex_a1.Def_Development_WeilBound_ThetaLifts_SmallCones_ColsOfMul
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Theorems.hex_1c.hex_42.Thm_PositivityTheory_ThKCT_Fr_mat_mul
import Theorems.hex_5c.hex_d2.Thm_PositivityTheory_ThKCT_Fr_mat_cancel
import Theorems.hex_c8.hex_b4.Thm_PositivityTheory_ThKCT_Fr_mem_unip
import Theorems.hex_84.hex_6d.Thm_PositivityTheory_ThKCT_Fr_levi_inv
import Theorems.hex_13.hex_5c.Thm_PositivityTheory_ThKCT_Fr_levi_vec
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_b0.hex_ef.Thm_PositivityTheory_ThKG_Tow_Levi_exists_UA
import Theorems.hex_cf.hex_45.Thm_PositivityTheory_ThKG_Tow_Levi_sig_sig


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
theorem _root_.solution {t : (AE F E)ˣ} {g : UA σ Y₁.J} {m : UA σ Y.J} (h1 : IsLevi H t g m) {u : UA σ Y.J} (hu : u ∈ unip σ Y H) :
    m⁻¹ * u * m ∈ unip σ Y H := by
  obtain ⟨a, b⟩ := mem_unip.1 hu
  have h2 := levi_inv h1
  refine mem_unip.2 ⟨?_, fun z => ?_⟩
  · rw [mat_mul, mat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1.1, Matrix.mulVec_smul, a, ← h1.1, mat_cancel]
  · obtain ⟨c, hc⟩ := b (mat g *ᵥ z)
    exact ⟨c * (t⁻¹).1, by rw [mat_mul, mat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, levi_vec h1, hc,
      Matrix.mulVec_add, levi_vec h2, mat_cancel, Matrix.mulVec_smul, h2.1, smul_smul]⟩
end PositivityTheory.ThKCT.Fr
