-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.PrAdm.exists_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T05:00:24.616297+00:00
-- url     : https://prove2.me/submissions/d5328625-fcbf-4e0c-ab67-c847cf17648e

import Definitions.hex_71.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsStableSquareIntegrableForms
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLevelDecomposition
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_20.Thm_GlobalTheory_CapOrth_cls_sub
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_7d.hex_ae.Thm_GlobalTheory_LevelTypeProj_exists_levelType_part
import Theorems.hex_31.hex_74.Thm_GlobalTheory_LevelTypeProj_exists_proj
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_ec.hex_f0.Thm_GlobalTheory_SplitCharTrivial_exists_proj
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth
  GlobalTheory.LevelTypeProj GlobalTheory.PRep GlobalTheory.CuspRep.LocEx
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable {μ : Measure (GA E N)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {W : Submodule ℂ (Sm E N)}
  (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) μ φ.1)
namespace PositivityTheory.Rg.Rs.PrAdm
theorem _root_.solution (hW : IsStable W) (hA : ∀ φ ∈ W, IsAutForm φ) (hinj : ∀ x ∈ W, cls h x = 0 → x = 0)
    {V : Submodule ℂ (Sm E N)} (hV : IsStable V) (hVW : V ≤ W) {χ : Sm E N} (hχ : χ ∈ W)
    {L : Subgroup (GL (Fin N) (Af E))} (hLo : IsOpen (L : Set (GL (Fin N) (Af E))))
    (hLc : IsCompact (L : Set (GL (Fin N) (Af E)))) {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (ρ : Representation ℂ (Kinf E N) U) (hρ : GlobalTheory.Published.AutFin.IsContRep ρ) (hχT : χ ∈ typePart L ρ)
    [FiniteDimensional ℂ (V ⊓ typePart L ρ : Submodule ℂ (Sm E N))] :
    ∃ v ∈ V ⊓ typePart L ρ, ∀ w ∈ V, inner ℂ (cls h (χ - v)) (cls h w) = 0 := by
  have hF : Function.Injective (toL2ₗ μ W h) := (injective_iff_map_eq_zero _).2 fun x e =>
    Subtype.ext (hinj x.1 x.2 (by rw [cls_mk h x.2]; exact e))
  obtain ⟨p, hpS, hp⟩ := exists_proj h hF (V ⊓ typePart L ρ) (inf_le_left.trans hVW)
  let χW : W := ⟨χ, hχ⟩
  refine ⟨(p χW).1, hpS χW, fun w hw => ?_⟩
  obtain ⟨w', hw'V, hw'L, hw'T, hinner⟩ :=
    exists_levelType_part E N μ W V h hW hA hV hVW L hLo hLc U ρ hρ ⟨w, hVW hw⟩ hw
  have hdT : (χW - p χW).1 ∈ typePart L ρ := sub_mem hχT (hpS χW).2
  have e := hinner (χW - p χW) hdT.1 hdT.2
  rw [cls_sub h hχ (p χW).2, cls_mk h hχ, cls_mk h (p χW).2, cls_mk h (hVW hw)]
  change inner ℂ (toL2ₗ μ W h χW - toL2ₗ μ W h (p χW)) (toL2ₗ μ W h ⟨w, hVW hw⟩) = 0
  rw [← map_sub, e, map_sub]
  exact hp χW w' ⟨hw'V, hw'L, hw'T⟩
end PositivityTheory.Rg.Rs.PrAdm
