-- Prove2me | solution 1 for GlobalTheory.TauLipschitz.tauLip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:26:43.515124+00:00
-- url     : https://prove2.me/submissions/ab98d845-2b6d-488b-bb83-c24da4b9f07b

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
import Definitions.hex_16.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeLipschitzProperties
import Theorems.hex_cd.hex_5a.Thm_GlobalTheory_TauLipschitz_trunc_pos
import Theorems.hex_f7.hex_6f.Thm_GlobalTheory_TauLipschitz_log_trunc_le
import Theorems.hex_77.hex_76.Thm_GlobalTheory_TauLipschitz_dSum_inv
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_d2.hex_8e.Thm_GlobalTheory_LeastVar_least_variation_continuity
import Theorems.hex_2f.hex_af.Thm_GlobalTheory_PointEquivariance_equivariance


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauLipschitz
namespace GlobalTheory.TauLipschitz
theorem _root_.solution : TauLip := by
  intro I hn
  refine ⟨trunc_pos I hn, (GlobalTheory.LeastVar.least_variation_continuity I hn).2.2, ?_, ?_⟩
  · rintro a ⟨γ, h1, h2, h3⟩ x
    unfold tau1
    rw [(GlobalTheory.PointEquivariance.equivariance I x γ a h1 h2 h3).2.2.1]
  · intro x g hg
    obtain ⟨-, -, -, -, -, ⟨K, hK⟩, -⟩ := GlobalTheory.CongTop.adelic_topology I
    have hg' : (g⁻¹).2 ∈ I.Kset := by
      rw [← hK] at hg ⊢
      exact K.inv_mem hg
    have h1 := log_trunc_le I hn x g hg
    have h2 := log_trunc_le I hn (x * g) g⁻¹ hg'
    rw [mul_inv_cancel_right, dSum_inv I hn] at h2
    rw [abs_le]
    constructor <;> linarith
end GlobalTheory.TauLipschitz
