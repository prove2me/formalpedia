-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_pairAt____53c5bc44fd2d
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:32:44.69401+00:00
-- url     : https://prove2.me/submissions/672cdeb9-113c-409e-9df8-77bcc29446bf

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_7c.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchExponentEqZeroOfMulSelf
import Definitions.hex_2c.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationPairEntirePartBound
import Definitions.hex_c7.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralIoiOne
import Definitions.hex_23.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsSide
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntNeg
import Definitions.hex_8d.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntSmul
import Definitions.hex_9d.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPi
import Definitions.hex_b4.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_MeasurePreservingCompEquiv
import Definitions.hex_40.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCIntegrandMulDiagonalToNormOne
import Definitions.hex_48.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTranslatedIntegrand
import Definitions.hex_78.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntLtrSubThetaCConst
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Definitions.hex_c3.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolCharOneEq
import Definitions.hex_83.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ContinuousOnThetaCFunLtr
import Theorems.hex_69.hex_72.Thm_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_inv_detMod
import Theorems.hex_08.hex_ba.Thm_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_tInv
import Theorems.hex_be.hex_49.Thm_GlobalTheory_CompanionTheory_EpsteinMain_Hd_pairAt_bound
import Theorems.hex_6e.hex_0b.Thm_GlobalTheory_CompanionTheory_EpsteinMain_Hd_thetaCFun_fourier_ltr
import Theorems.hex_93.hex_39.Thm_GlobalTheory_CompanionTheory_EpsteinThetaC_continuous_thetaCInt_ltr
import Theorems.hex_34.hex_17.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_mem_schwartzBruhatPi
import Theorems.hex_41.hex_12.Thm_P2M_GlobalTheory_CompanionTheory_EisRk1Cont_weakFEPair_continuous____5206a67ddde5
import Theorems.hex_9d.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_pairAt_f__ba1a39507ea5
import Theorems.hex_d8.hex_62.Thm_P2M_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_pairAt_g__96af27136220
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.EpsteinMain.Hd
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GodementSection IdeleGroup PositivityTheory.RgEis Set Asymptotics
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.CompanionTheory.EpsteinMain.Hd
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.EpsteinMain.Hd
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GodementSection IdeleGroup PositivityTheory.RgEis Set Asymptotics
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.CompanionTheory.EpsteinMain.Hd
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinMain GlobalTheory.CompanionTheory.EpsteinMain.Hd
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GodementSection IdeleGroup PositivityTheory.RgEis Set Asymptotics
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Nonempty ι] (w : InfinitePlace k) {Ψ : (ι → 𝔸[k]) → ℂ}
  (hΨ : Ψ ∈ schwartzBruhatPi k ι) {ω : HeckeCharacter k} (hω : ω * ω = 1)
theorem solution : Continuous fun q : ℂ × GL ι 𝔸[k] ↦ (pairAt w hΨ hω q.2).Λ₀ q.1 := by
  refine GlobalTheory.CompanionTheory.EisRk1Cont.weakFEPair_continuous_Λ₀ (pairAt w hΨ hω) (Fintype.card ι)
    (fun _ ↦ rfl) 1 (fun _ ↦ rfl) ?_ ?_ (continuous_pairAt_f₀ w hΨ hω)
    (continuous_pairAt_g₀ w hΨ hω) ?_
  · exact continuousOn_thetaCFun_ltr w hΨ ω
  · have h1 := continuousOn_thetaCFun_ltr w (adelicFourierPi_mem_schwartzBruhatPi hΨ) ω
    have h2 := h1.comp (f := fun q : GL ι 𝔸[k] × ℝ ↦ (tInv q.1, q.2)) (s := univ ×ˢ Ioi 0)
      ((continuous_tInv.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq ↦ ⟨mem_univ _, hq.2⟩)
    have h3 : Continuous fun q : GL ι 𝔸[k] × ℝ ↦ ((detMod q.1 : ℝ) : ℂ)⁻¹ :=
      continuous_inv_detMod.comp continuous_fst
    refine (h3.continuousOn.mul h2).congr fun q _ ↦ ?_
    show thetaCFun w (adelicFourierPi k (ltr q.1 Ψ)) ω q.2 = _
    rw [thetaCFun_fourier_ltr]
    rfl
  · intro p₀ r
    obtain ⟨C, hC, hp⟩ := exists_compact_mem_nhds p₀
    obtain ⟨M, -, hM⟩ := pairAt_bound w hΨ hω hC r
    exact ⟨C, hp, M, hM⟩
