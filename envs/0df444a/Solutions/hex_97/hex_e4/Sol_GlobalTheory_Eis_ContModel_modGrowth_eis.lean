-- Prove2me | solution 1 for GlobalTheory.Eis.ContModel.modGrowth_eis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:22:05.454478+00:00
-- url     : https://prove2.me/submissions/44b65aee-c0db-462d-bc96-3b582241b662

import Mathlib
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConstOneMemCuspFormsOfAnisotropic
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_62.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__ExistsNotEisContinues_c582e5c24844cc0f
import Theorems.hex_b2.hex_8d.Thm_GlobalTheory_Core_Rk_IP_hasIwasawa_Khat
import Theorems.hex_d4.hex_b0.Thm_GlobalTheory_Eis_EisRegularAt_of_eisValueAt
import Theorems.hex_5d.hex_97.Thm_GlobalTheory_Eis_EisValueAt_eisCont_eq
import Theorems.hex_76.hex_9f.Thm_GlobalTheory_Eis_SphConv_eisValueAt_flat
import Theorems.hex_8b.hex_ce.Thm_GlobalTheory_Eis_sphConv
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Filter Topology Set Metric MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.ContModel
variable {D : D7} {V : HSp D} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle} {s₁ : ℂ} {φ : GA D (dblSp V) → ℂ}
namespace GlobalTheory.Eis.ContModel
theorem _root_.solution (hP : Published.SiegelEisensteinContinuation) (h0 : 0 < V.rank) (ha : IsMaj V a) {b : ℕ}
    (hμ : IsHeckeChar D μ) (hb : ResEta D μ b) (hφ : φ ∈ degPS V a μ s₁) (hs : (V.rank : ℝ) / 2 < s₁.re) :
    Grow.ModGrowth (dblSp V) (eis V φ) := by
  have hI := GlobalTheory.Core.Rk.IP.hasIwasawa_Khat D V a ha
  obtain ⟨k, hk⟩ := (hP D V h0 a ha hI μ b hμ hb s₁ φ hφ).2 s₁
  have hv := (sphConv D V a hI).eisValueAt_flat hI hφ hμ hs
  obtain ⟨r, hr, -, -, C, N, h⟩ := hk.of_eisValueAt hv
  exact ⟨C, N, fun g => hv.eisCont_eq ▸ h s₁ (mem_ball_self hr) g⟩
end GlobalTheory.Eis.ContModel
