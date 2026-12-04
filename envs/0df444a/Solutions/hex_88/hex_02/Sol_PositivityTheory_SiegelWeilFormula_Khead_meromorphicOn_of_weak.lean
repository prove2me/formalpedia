-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Khead.meromorphicOn_of_weak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:43.328271+00:00
-- url     : https://prove2.me/submissions/af86c2e4-9f30-4c8b-b6b2-7a0d038ebe47

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_f5.hex_a1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_MeromorphicOnOfWeak
import Theorems.hex_8b.hex_4a.Thm_PositivityTheory_SiegelWeilFormula_Khead_isGrowForm_evAt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_6c.hex_10.Thm_GlobalTheory_LGrp_HasValueAt_zpow
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.SiegelWeilFormula
open GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Khead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
namespace PositivityTheory.SiegelWeilFormula.Khead
theorem _root_.solution {Ê : ℂ → G2 σ Y → ℂ}
    (hw : ∀ s₀, ∃ (k : ℕ) (U : Set ℂ) (H : ℂ → modFun σ Y), U ∈ 𝓝 s₀ ∧
      (∀ s ∈ U, s ≠ s₀ → ∀ x, (H s).1 x = (s - s₀) ^ k * Ê s x) ∧
      ∀ μ, IsGrowForm μ → DifferentiableOn ℂ (fun s => μ (H s)) U) (x : G2 σ Y) :
    MeromorphicOn (Ê · x) Set.univ := by
  intro s₀ _
  obtain ⟨k, U, H, hU, he, hd⟩ := hw s₀
  have ha : AnalyticAt ℂ (fun s => (H s).1 x) s₀ := (hd _ (isGrowForm_evAt x)).analyticAt hU
  have hm : MeromorphicAt (fun s => (s - s₀) ^ (-(k : ℤ)) * (H s).1 x) s₀ :=
    (((analyticAt_id.sub analyticAt_const).meromorphicAt).zpow _).mul ha.meromorphicAt
  refine hm.congr ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hU, self_mem_nhdsWithin] with s hs hne
  have : s - s₀ ≠ 0 := sub_ne_zero.2 hne
  rw [he s hs hne, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ this)]
end PositivityTheory.SiegelWeilFormula.Khead
