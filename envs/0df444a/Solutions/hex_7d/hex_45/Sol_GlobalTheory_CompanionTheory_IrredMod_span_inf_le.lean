-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IrredMod.span_inf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:46:17.975494+00:00
-- url     : https://prove2.me/submissions/4a1d39f4-2c6d-4594-91c5-421a8d7344eb

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Theorems.hex_74.hex_5a.Thm_GlobalTheory_CompanionTheory_IrredMod_piFin_piInf
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IrredMod
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.CompanionTheory.IrredMod
theorem _root_.solution {H : Submodule ℂ (L2 (latticeGL E a) μ)} (hH : ∀ g, ∀ v ∈ H, R (latticeGL E a) μ g v ∈ H)
    {U : Subgroup (GL (Fin a) (Af E))} {F : L2 (latticeGL E a) μ} (hF : F ∈ H) (hU : F ∈ fixedBy μ U) :
    Submodule.span ℂ (Set.range fun k : Kinf E a => piInf E a μ k F) ≤ H ⊓ fixedBy μ U :=
  Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    refine ⟨hH _ _ hF, fun u hu => ?_⟩
    exact (piFin_piInf u k F).trans (congrArg (piInf E a μ k) (hU u hu)))
end GlobalTheory.CompanionTheory.IrredMod
