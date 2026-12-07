-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.InfMove.weil_moves_rho_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:22:56.720576+00:00
-- url     : https://prove2.me/submissions/09e0847e-f8d4-47d3-acbb-39cb231580c4

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_15.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFold
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_b8.hex_ac.Thm_GlobalTheory_ArchLocalityX_acts_arch_left
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_d2.hex_ba.Thm_GlobalTheory_ThK_acts_locOpInf
import Theorems.hex_f1.hex_46.Thm_GlobalTheory_ThK_eq_of_tens_inf
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_ThK_exists_rest_inf
import Theorems.hex_e4.hex_e8.Thm_GlobalTheory_ThK_locOpInf_rho
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.InfMove
namespace GlobalTheory.ThK.LemF.InfMove
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ ei ev, IsLocPart G.M G₁.M e ei ev →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ g ∈ UAt σ G.V (evI F), ∀ (w : Matrix (Fin (b + 2)) (Fin (b + 2 + a')) (AE F E)) (f : SInf F (Fin (b + 2) × Fin (b + 2 + a'))),
      locOpInf (om (g, 1)) (locOpInf (G.M.co.rho B.ψ (partInf F w)) f) =
        locOpInf (G.M.co.rho B.ψ (partInf F (actAB (cA σ) ((g, 1) : UA σ G.V.J × UA σ G.W.J) w))) (locOpInf (om (g, 1)) f) := by
  intro hP F E _ _ _ _ _ σ B b a' G G₁ H H' _ e _ ei ev _ X om om' om₁ om₁' hT _ g hg w f
  have hS := IsUWeilPair.isUSplitting hT.weil
  obtain ⟨r, h0, hr⟩ := exists_rest_inf F (Fin (b + 2) × Fin (b + 2 + a'))
  have hA : ∀ f : SInf F (Fin (b + 2) × Fin (b + 2 + a')), ∃ f₁ : SInf F (Fin (b + 2) × Fin (b + 2 + a')),
      Acts (evI F) (om (g, 1)) f f₁ := fun f =>
    GlobalTheory.ArchLocalityX.acts_arch_left hP F E σ (b + 2) (b + 2 + a') G.V G.W G.M B.ψ X.β (X.β / X.α) om
      hT.base.cm hT.base.std hT.weil g hg f
  have hact : actAB (cA σ) ((g, 1) : UA σ G.V.J × UA σ G.W.J) (partInf F w) =
      partInf F (actAB (cA σ) ((g, 1) : UA σ G.V.J × UA σ G.W.J) w) := by
    change mat g * (realAd F 1 • w) * (mat (1 : UA σ G.W.J))ᵀ = realAd F 1 • (mat g * w * (mat (1 : UA σ G.W.J))ᵀ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  set f' := locOpInf (G.M.co.rho B.ψ (partInf F w)) f
  set f1 := locOpInf (om (g, 1)) f
  have e1 := (locOpInf_rho G.M.co hT.base.std w f).1 r (hr f)
  have e2 := acts_locOpInf (hA f') r (hr f')
  have e3 := acts_locOpInf (hA f) r (hr f)
  have e4 := (locOpInf_rho G.M.co hT.base.std (actAB (cA σ) ((g, 1) : UA σ G.V.J × UA σ G.W.J) w) f1).1 r (hr f1)
  have himpl := hS.impl ((g, 1) : UA σ G.V.J × UA σ G.W.J) (partInf F w) _ (hr f).2
  rw [hact, e1, e2, e3, e4] at himpl
  exact DFunLike.coe_injective (eq_of_tens_inf h0 (hr f).1 himpl)
end GlobalTheory.ThK.LemF.InfMove
