-- Prove2me | solution 1 for GlobalTheory.ThK.SkewChain.skew_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:45:52.863171+00:00
-- url     : https://prove2.me/submissions/0b4331c6-d5cf-4fba-b8b5-2b6a70899224

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
import Definitions.hex_3d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewChain
import Theorems.hex_61.hex_34.Thm_GlobalTheory_ThK_SkewChain_skew_step
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_bc.hex_91.Thm_GlobalTheory_ThK_DescB_IsIsoPlane_of_adapted
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SkewChain
open GlobalTheory.ThK.TowerInt
namespace GlobalTheory.ThK.SkewChain
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (Y : Spc F E n) (W : Spc F E d)
    (Mo : Model σ Y W) (χX χW : Chr F E) (om : Rep σ Y W) (r s r' s' : ℕ), IsPair B Mo χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j))
    (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))) (p : ℕ), H'.IsAdapted σ B W (sp 0) i₀ i₁ →
    (∀ i < p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) → ∀ i < p,
      ∃ (Z : Spc F E (d₁ - 2 * i)) (r₁ s₁ : ℕ), (GlobalTheory.ThK.TowerInt.reJ (sp i) Z).IsSkew σ B r₁ s₁ := by
  intro F E _ _ _ _ _ σ B n d Y W Mo χX χW om r s r' s' hpair d₁ H' i₀ i₁ sp pl p hH hiso i
  induction i with
  | zero =>
    intro h0
    have hIP : IsIsoPlane σ B H' W (sp 0) := IsIsoPlane.of_adapted hH hpair.skew.cartan (hiso 0 h0).2.2.2.2.2.2.1
    exact skew_step hpair.base (Z := W) (P := H') hpair.skew hIP
  | succ i ih =>
    intro hi
    obtain ⟨Z, r₁, s₁, h⟩ := ih (by omega)
    exact skew_step hpair.base h (hiso i (by omega))
end GlobalTheory.ThK.SkewChain
