-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTRead.inv_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:10:57.419974+00:00
-- url     : https://prove2.me/submissions/9629bb1f-ea2c-430c-ad4c-b4833d8ba162

import Mathlib
import Definitions.hex_af.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeTo1
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Definitions.hex_6f.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamRankLubinTateLine
import Theorems.hex_1f.hex_02.Thm_GlobalTheory_DeRhamSymbol_mem_iff
import Theorems.hex_16.hex_97.Thm_GlobalTheory_DeRhamSymbol_shift_iff
import Theorems.hex_b7.hex_73.Thm_GlobalTheory_DeRhamSymbol_zpow_mem
import Theorems.hex_8f.hex_49.Thm_PositivityTheory_LocInh_tied_field
import Theorems.hex_3c.hex_12.Thm_SpanPowerIntegral_Bridge_RingBasics_SpanPowerIntegralLemmas_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTRead
open Module TensorProduct GlobalTheory.CompanionTheory.DeRhamChar
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LTRead
theorem _root_.solution {P : LocPrime l} {AI : LocAinf l P} (T : LocTied6 l P AI) (K : FinExt l) (d : ℤ)
    {y u : P.R.BdR} (hy : y ∈ (P.PD K).Fil d) (hy' : y ∉ (P.PD K).Fil (d + 1)) (hu : y * u = 1) :
    u ∈ (P.PD K).Fil (-d) ∧ u ∉ (P.PD K).Fil (-d + 1) := by
  have J := PositivityTheory.LocInh.thetaL T
  have tr := fun (b : ℤ) (w : P.R.BdR) => GlobalTheory.DeRhamSymbol.mem_iff (P := P) K b w
  set τ : P.R.BdR := ((GlobalTheory.DeRhamSymbol.tU P ^ (-d) : P.R.BdRˣ) : P.R.BdR) with hτ
  have h0 : τ * y ∈ (P.PD K).Fil 0 := by
    rw [tr, hτ, GlobalTheory.DeRhamSymbol.shift_iff J, add_zero, ← tr]
    exact hy
  have h1 : τ * y ∉ (P.PD K).Fil 1 := by
    rw [tr, hτ, GlobalTheory.DeRhamSymbol.shift_iff J, ← tr]
    exact hy'
  obtain ⟨w, hw, hyw⟩ := (PositivityTheory.LocInh.tied_field l P AI T).2.2.2.2 K _ h0 h1
  have e : u = τ * w := by
    calc u = (τ * y * w) * u := by rw [hyw, one_mul]
      _ = (y * u) * (τ * w) := by ring
      _ = τ * w := by rw [hu, one_mul]
  have hτm : τ ∈ (P.PD K).Fil (-d) := (tr _ _).2 (GlobalTheory.DeRhamSymbol.zpow_mem J (-d))
  constructor
  · rw [e]
    have := (P.PD K).Fil_mul _ _ _ _ hτm hw
    rwa [add_zero] at this
  · intro hu1
    have h2 := (P.PD K).Fil_mul _ _ _ _ hy hu1
    rw [hu, show d + (-d + 1) = 1 by ring] at h2
    apply (P.PD K).not_mem_filtration_two
    have := (P.PD K).Fil_mul 1 1 _ _ (P.PD K).mem_filtration_one h2
    rwa [mul_one] at this
end GlobalTheory.CompanionTheory.LTRead
