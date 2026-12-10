-- Prove2me | solution 1 for GlobalTheory.SplitDec.exists_split_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T13:18:38.733497+00:00
-- url     : https://prove2.me/submissions/9b303fd8-8849-4f2d-9657-397099bc8cc1

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_c9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StrongApproximationDecomposition
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_IdemSupport_place_comp
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDec
open GlobalTheory.IdemSupport
variable {D : D7}
variable {Φ : AE D →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E} (hΦ : Comp D Φ)
include hΦ
namespace GlobalTheory.SplitDec
theorem _root_.solution {P : HeightOneSpectrum (𝓞 D.host.E)} (hP : cP P ≠ P) :
    ∃ e : AE D, IsSplitIdem D e ∧ ∃ ε, IsPlaceIdem D (P.under (𝓞 D.host.F)) ε ∧
      e + cA D e = algebraMap (AF D.host.F) (AE D) ε := by
  obtain ⟨e, f, h⟩ := exists_isPrimeIdem hΦ P
  obtain ⟨hd, ε, hε, hf⟩ := of_isPrimeIdem hΦ h
  rcases h with ⟨h, rfl⟩ | ⟨rfl, -⟩
  · exact ⟨e, h.1, ε, hε, hf⟩
  · have h1 := (place_comp hΦ hε).2.1 (cP P) (under_cP P)
    rw [← hf, hd.2.2 _ hP] at h1
    exact absurd h1 zero_ne_one
end GlobalTheory.SplitDec
