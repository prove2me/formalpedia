-- Prove2me | solution 1 for GlobalTheory.AmpSides.oneSide_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:14:01.168402+00:00
-- url     : https://prove2.me/submissions/f8a3a9b2-0f09-4645-bd2e-9ca293afc722

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
import Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Definitions.hex_d6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverage
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideOfGoodLocalData
import Theorems.hex_aa.hex_44.Thm_GlobalTheory_AmpSides_cwCont_of
import Theorems.hex_73.hex_60.Thm_GlobalTheory_AmpSides_continuousOn_orbit
import Theorems.hex_0e.hex_40.Thm_GlobalTheory_AmpSides_isHaarOn_smul
import Theorems.hex_b4.hex_69.Thm_GlobalTheory_AmpSides_haarLie_eq
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_96.hex_d3.Thm_GlobalTheory_Amp_Schur_type_irred_and_avg
import Theorems.hex_1c.hex_77.Thm_GlobalTheory_T_flagUnipotentLebesgueMeasure_isHaarOn
import Theorems.hex_20.hex_93.Thm_PI_UnitaryGroupMassFormula_CapelliEig_Hecke_multiplication
import Theorems.hex_8d.hex_c0.Thm_PI_UnitaryGroupMassFormula_CapelliEig_smooth_right_action
import Theorems.hex_c7.hex_96.Thm_PI_UnitaryGroupMassFormula_CapelliEig_unitary_Hecke_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AmpSides
open Filter Topology GlobalTheory.CWDeriv
variable {k r : ℕ}
namespace GlobalTheory.AmpSides
theorem _root_.solution {H Wp : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mat k r → (H →L[ℂ] H)}
    {z : Fin (2 * r + k + 1) → ℂ} {u : Fin k → ℝ} {π : Mat k r → (Wp →L[ℂ] Wp)} {c : ℂ}
    {μG μW νS : Measure (Mt k r)} {Bm : H → Wp} {v₀ : H} {cN x : ℝ} (hx : 0 < x)
    (hlam : IsHCParam lam) (hσ : IsDSHpk k r ε lam σ) (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hπ : IsHCTypeW k r z u π) (hG : IsHaarOn (GG k r) μG) (hW : IsHaarOn (UWset k r z) μW) (hW1 : μW Set.univ = 1)
    (hq : IsQuotMeas μG (muS μW (haarLie (Nset k r) (ENNReal.ofReal x))) νS)
    (hB : IsBesselMapSm z (psi k r z c) σ π Bm) (hv : v₀ ∈ smoothVecs (k := k) (r := r) σ) (hc : 0 < cN)
    (hl : l2SG νS (fun g => Bm (σ g v₀)) = ENNReal.ofReal (cN * Module.finrank ℂ Wp)) :
    OneSide z π (psi k r z c) μG μW (ENNReal.ofReal (x * 2 ^ (r * (k + 1) + r * (r - 1))) • lebN k r) νS
      (fun g => Bm (σ g v₀)) cN := by
  let R : BranchingSupport.Rep k r := ⟨H, σ⟩
  have hR : R.IsDS ε lam := ⟨hlam, hσ⟩
  obtain ⟨e1, e2, e3⟩ := (GlobalTheory.Amp.Schur.type_irred_and_avg k r z π hz hT).1 u hπ
  rw [haarLie_eq] at hq
  refine ⟨hz, hT, e1, e2, e3, hG, hW, hW1, isHaarOn_smul (GlobalTheory.T.flagUnipotentLebesgueMeasure_isHaarOn k r) (by positivity), hq,
    fun n _ => by unfold psi; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, fun a ha m hm g hg => ?_,
    continuousOn_orbit R hR Bm hB.1 hB.2.1 (cwCont_of hB.2.2.2) hv, hc, hl⟩
  have ham : a * m ∈ GG k r := (PI.UnitaryGroupMassFormula.CapelliEig.unitary_Hecke_group k r a ha.1).2.2 m hm.1
  have h1 := PI.UnitaryGroupMassFormula.CapelliEig.Hecke_multiplication k r ε lam H σ hσ _ ham g hg
  have h2 := PI.UnitaryGroupMassFormula.CapelliEig.smooth_right_action k r ε lam H σ hσ v₀ hv g hg
  show Bm (σ (a * m * g) v₀) = _
  rw [h1]
  exact hB.2.2.1 a ha m hm _ h2
end GlobalTheory.AmpSides
