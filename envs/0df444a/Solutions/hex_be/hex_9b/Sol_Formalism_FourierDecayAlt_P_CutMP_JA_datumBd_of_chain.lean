-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.datumBd_of_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:59:28.705061+00:00
-- url     : https://prove2.me/submissions/69e463fa-a36f-4b31-90a5-73c350f6d64b

import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Definitions.hex_2b.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChain
import Definitions.hex_79.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnDatumBd
import Theorems.hex_c5.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ssn_ckOn_subset
import Theorems.hex_34.hex_40.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ssn_ckOn_pair
import Theorems.hex_af.hex_15.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ssn_Dw_pair
import Theorems.hex_af.hex_0a.Thm_CCRuleCW_dLR_eq
import Theorems.hex_db.hex_59.Thm_Formalism_FourierDecayAlt_P_B4_dLR_eq
import Theorems.hex_e6.hex_54.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Dw_congr_loc
import Theorems.hex_cd.hex_30.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Gf_cont
import Theorems.hex_fa.hex_f5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_lie_LR
import Theorems.hex_1b.hex_a8.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_unit_lie
import Theorems.hex_b4.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_datumCoef_pos
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (hCh : SSn.ChainBd) : DatumBd := by
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S T v Bg a a' ι Ψ hBg hD hΨ
  intro ε hε m
  set U : Set (B.Mat S.G.k S.G.r) := {g | ε / 2 < GfP S T v g} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_const (Gf_cont (T v).base.z (T v).base.z')
  set K : Set (B.Mat S.G.k S.G.r) := {g | g ∈ B.GV S.G.k S.G.r ∧ ε ≤ GfP S T v g} with hKdef
  have hUG : U ∩ B.GV S.G.k S.G.r ⊆ B.GPos (T v).base := fun g hg =>
    ⟨hg.2, lt_trans (by linarith) hg.1⟩
  have hKU : K ⊆ U := fun g hg => show ε / 2 < GfP S T v g by linarith [hg.2]
  have hKG : K ⊆ B.GV S.G.k S.G.r := fun g hg => hg.1
  set F : B.Mat S.G.k S.G.r → (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × (Fin (2 * S.G.r + S.G.k + 1) → ℂ) ×
      B.Mat S.G.k S.G.r := fun g => (a g, (a' g, ι g)) with hFdef
  have cka : CkOn ⊤ (U ∩ B.GV S.G.k S.G.r) a := ssn_ckOn_subset hD.1 hUG
  have cka' : CkOn ⊤ (U ∩ B.GV S.G.k S.G.r) a' := ssn_ckOn_subset hD.2.1 hUG
  have ckι : CkOn ⊤ (U ∩ B.GV S.G.k S.G.r) ι := ssn_ckOn_subset hD.2.2.1 hUG
  have ckF : CkOn ⊤ (U ∩ B.GV S.G.k S.G.r) F := ssn_ckOn_pair cka (ssn_ckOn_pair cka' ckι)
  have hFb : ∀ m : ℕ, ∃ C : ℝ, ∀ u w : List (B.Mat S.G.k S.G.r), (∀ X ∈ u, unitLie S.G.k S.G.r X) →
      (∀ X ∈ w, unitLie S.G.k S.G.r X) → u.length + w.length ≤ m → ∀ g ∈ K,
        ‖dLR u w F g‖ ≤ C * gN g ^ (Bg * m) := by
    intro m
    obtain ⟨C₁, h₁⟩ := hD.2.2.2.2.1 ε hε m
    obtain ⟨C₂, h₂⟩ := hD.2.2.2.2.2.1 ε hε m
    obtain ⟨C₃, h₃⟩ := hD.2.2.2.2.2.2.1 ε hε m
    refine ⟨C₁ + C₂ + C₃, fun u w hu hw hl g hg => ?_⟩
    have hlie := lie_LR (unit_lie hu) (unit_lie hw)
    have e1 : dLR u w F g = (dLR u w a g, (dLR u w a' g, dLR u w ι g)) := by
      rw [dLR_eq, dLR_eq, dLR_eq, dLR_eq]
      rw [ssn_Dw_pair hUo cka (ssn_ckOn_pair cka' ckι) _ hlie g hg.1 (hKU hg),
        ssn_Dw_pair hUo cka' ckι _ hlie g hg.1 (hKU hg)]
    rw [e1]
    have b₁ := h₁ u w hu hw hl g hg.1 hg.2
    have b₂ := h₂ u w hu hw hl g hg.1 hg.2
    have b₃ := h₃ u w hu hw hl g hg.1 hg.2
    calc ‖(dLR u w a g, (dLR u w a' g, dLR u w ι g))‖
        ≤ ‖dLR u w a g‖ + (‖dLR u w a' g‖ + ‖dLR u w ι g‖) :=
          (norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (by positivity),
            (norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
              le_add_of_nonneg_left (norm_nonneg _)⟩).trans (le_add_of_nonneg_left (norm_nonneg _))⟩)
      _ ≤ C₁ * gN g ^ (Bg * m) + (C₂ * gN g ^ (Bg * m) + C₃ * gN g ^ (Bg * m)) := by
          linarith
      _ = (C₁ + C₂ + C₃) * gN g ^ (Bg * m) := by ring
  obtain ⟨C, hC⟩ := hCh S.G.k S.G.r _ _ (fun x => Ψ x.1 x.2.1 x.2.2) hΨ F U K hUo ckF hKU hKG Bg hBg hFb m
  refine ⟨C, fun u w hu hw hl g hg hεg => ?_⟩
  have hgK : g ∈ K := ⟨hg, hεg⟩
  have hO : IsOpen {g : B.Mat S.G.k S.G.r | 0 < GfP S T v g} :=
    isOpen_lt continuous_const (Gf_cont (T v).base.z (T v).base.z')
  have hlie := lie_LR (unit_lie hu) (unit_lie hw)
  have e : dLR u w (datumCoef S T v Ψ a a' ι) g = dLR u w (fun g => (fun x : (Fin (2 * S.G.r + S.G.k + 1) → ℂ) ×
      (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × B.Mat S.G.k S.G.r => Ψ x.1 x.2.1 x.2.2) (F g)) g := by
    rw [dLR_eq, dLR_eq]
    refine Dw_congr_loc hlie hO (fun g' hg' hg'O => ?_) g hg (show 0 < GfP S T v g by linarith)
    exact datumCoef_pos S T v a a' ι Ψ ⟨hg', hg'O⟩
  rw [e]
  exact hC u w hu hw hl g hgK
end Formalism.FourierDecayAlt.P.CutMP.JA
