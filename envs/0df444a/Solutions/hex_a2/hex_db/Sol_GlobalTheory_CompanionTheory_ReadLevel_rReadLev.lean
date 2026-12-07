-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReadLevel.rReadLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:20.872405+00:00
-- url     : https://prove2.me/submissions/a2d67c6a-bf89-4806-9669-3f344d64c62f

import Mathlib
import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_57.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFixedNonzeroStatement
import Definitions.hex_f1.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusTrivialOnCompactParabolicStatement
import Definitions.hex_a9.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicElementBlockFormStatement
import Definitions.hex_a1.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealReadLevi
import Theorems.hex_31.hex_3b.Thm_GlobalTheory_CompanionTheory_ReadLevel_exists_fixed_of_sep
import Theorems.hex_e4.hex_55.Thm_GlobalTheory_CompanionTheory_ReadLevel_isSpherical_of_join
import Theorems.hex_d6.hex_26.Thm_GlobalTheory_CompanionTheory_ReadLevel_twist_eq_one
import Theorems.hex_bc.hex_01.Thm_GlobalTheory_CompanionTheory_ReadLevel_levi_of_mem
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
open PositivityTheory.Rg.BcB.F.Tail
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReadLevel
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.ReadLevel
theorem _root_.solution : RReadLev := by
  intro hR hJ E _ _ _ n a b h μ s₁ s₂ Pa Pb D c w K L G hKo hKc hLo hKL hG hG0 hGL
  obtain ⟨x, hx0, hx⟩ := exists_fixed_of_sep (hR E a b s₁ s₂ Pa Pb w c.g₁ c.g₂ c.u₁ c.u₂ c.t₁ c.t₂) hLo hG hG0 hGL
  obtain ⟨φ⟩ := hJ E n a b h (μ ^ b) (μ ^ a) Pa Pb D w c.join
  exact isSpherical_of_join (w.adicCompletion E) (GlobalTheory.SmGL.stdSum h) (lp D w) (lp Pa w) (lp Pb w)
    (((μ ^ b).loc w).comp GeneralLinearGroup.det) (((μ ^ a).loc w).comp GeneralLinearGroup.det)
    φ K hKo hKc x hx0 fun p hp =>
      have hq := levi_of_mem h w K _ hKL p hp
      ⟨hx _ hq.1, twist_eq_one μ w _ hq.2⟩
end GlobalTheory.CompanionTheory.ReadLevel
