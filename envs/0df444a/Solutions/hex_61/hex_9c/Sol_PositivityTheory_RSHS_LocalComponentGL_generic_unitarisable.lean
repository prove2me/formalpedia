-- Prove2me | solution 1 for PositivityTheory.RSHS.LocalComponentGL.generic_unitarisable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:39:42.031805+00:00
-- url     : https://prove2.me/submissions/5cf8a82a-4848-4992-82a3-5eb531cb747e

import Mathlib
import Definitions.hex_6e.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_12.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteSpectrumGLTwoOfCuspidalSpectrum_fe97da3f31f7b8b0
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_7e.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericCommutationOfReorder
import Definitions.hex_44.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_LocalComponentGL
import Theorems.hex_e9.hex_11.Thm_PositivityTheory_RSHS_LocalComponentGL_isDiscrete_of_cusp
import Theorems.hex_b2.hex_69.Thm_PositivityTheory_RSHS_LocalComponentGL_locCompGL_of_locComp
import Theorems.hex_d1.hex_7b.Thm_GlobalTheory_CompanionTheory_BZSeg_isGeneric_of_surjective
import Theorems.hex_b0.hex_d5.Thm_GlobalTheory_CuspRep_Generic_isGeneric_of_isLocComp
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_76.hex_38.Thm_GlobalTheory_DiscreteUnit_isUnitarisable_of_isLocCompGL
import Theorems.hex_29.hex_b2.Thm_GlobalTheory_GenericUnitary_isUnitarisable_of_equiv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CuspRep.CuspidalL2GL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.RSHS PositivityTheory.RSHS.LocalComponentGL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.RSHS.LocalComponentGL
theorem _root_.solution {a : ℕ} {π : CuspSub E a} (hu : π.IsUnitary) (hn : IsNormalised π)
    {w : HeightOneSpectrum (𝓞 E)} {σ : SmIrr (GL (Fin a) (w.adicCompletion E))} (hσ : π.IsLocComp w σ) :
    GlobalTheory.LocGL.IsGeneric (GlobalTheory.LocGL.IrrGL.of σ.ρ σ.smooth σ.irred).rep ∧
      GlobalTheory.SmGL.IsUnitarisable (GlobalTheory.LocGL.IrrGL.of σ.ρ σ.smooth σ.irred).rep := by
  let e := GlobalTheory.LocGL.IrrGL.equivOf σ.ρ σ.smooth σ.irred
  have hg : GlobalTheory.LocGL.IsGeneric σ.ρ := GlobalTheory.CuspRep.Generic.isGeneric_of_isLocComp E a π w σ hσ
  have hv : GlobalTheory.SmGL.IsUnitarisable σ.ρ :=
    GlobalTheory.DiscreteUnit.isUnitarisable_of_isLocCompGL E a π.V (isDiscrete_of_cusp hu hn) w σ
      (locCompGL_of_locComp hσ)
  exact ⟨GlobalTheory.CompanionTheory.BZSeg.isGeneric_of_surjective e.symm.toIntertwiningMap e.symm.toLinearEquiv.surjective hg,
    GlobalTheory.GenericUnitary.isUnitarisable_of_equiv e hv⟩
end PositivityTheory.RSHS.LocalComponentGL
