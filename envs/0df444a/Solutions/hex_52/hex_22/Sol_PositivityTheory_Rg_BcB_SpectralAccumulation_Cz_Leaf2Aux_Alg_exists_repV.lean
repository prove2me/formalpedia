-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg.exists_repV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:22:27.780278+00:00
-- url     : https://prove2.me/submissions/579be80f-b7c7-41fa-bbd0-d5467d0ff062

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Definitions.hex_f5.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_CptRepMemTypePart
import Theorems.hex_37.hex_ab.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_rep_unique
import Theorems.hex_fb.hex_eb.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_exists_rep
import Theorems.hex_be.hex_82.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_cptRep_mem_typePart
import Theorems.hex_89.hex_91.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_rep_mem_typePart
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_ec.hex_fd.Thm_GlobalTheory_ContinuousRepresentationCoefficients_isContRep_sub
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_cb.hex_7e.Thm_GlobalTheory_CuspRep_LocEx_isContRep_sub
import Theorems.hex_55.hex_6d.Thm_GlobalTheory_CuspRep_LocEx_orbSpan_stable
import Theorems.hex_c5.hex_2c.Thm_GlobalTheory_FiltrationEquivalenceRelation_Hw_sub
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_6b.hex_fb.Thm_GlobalTheory_HeckeConj_exists_type
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a1.hex_b5.Thm_GlobalTheory_InducedPBW_exists_rep
import Theorems.hex_0a.hex_ce.Thm_GlobalTheory_LevelTypeProj_cptRep_mem_orbitSpan
import Theorems.hex_c4.hex_1b.Thm_GlobalTheory_LevelTypeProj_finRep_mem_orbitSpan
import Theorems.hex_16.hex_5e.Thm_GlobalTheory_LevelTypeProj_mem_orbitSpan_self
import Theorems.hex_ac.hex_76.Thm_GlobalTheory_LevelTypeProj_orbitSpan_finiteDimensional
import Theorems.hex_ad.hex_d3.Thm_GlobalTheory_LevelTypeProj_orbitSpan_le
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_9c.hex_71.Thm_GlobalTheory_NormSum_VacMove_MI_sub
import Theorems.hex_f1.hex_a0.Thm_GlobalTheory_OscGauss_exists_rep
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_84.hex_20.Thm_GlobalTheory_SphJet_JetRel_sub
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_7e.hex_c4.Thm_GlobalTheory_TotalFamilyRep_exists_rep
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_e4.hex_b9.Thm_PositivityTheory_Rg_Rs_PrAdm_exists_type
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth GlobalTheory.LevelTypeProj GlobalTheory.PRep
  GlobalTheory.CuspRep.LocEx PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable [(Measure.haar : Measure (GA E N)).IsMulRightInvariant] {W : Submodule ℂ (Sm E N)}
  (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) (Measure.haar : Measure (GA E N)) φ.1)
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
theorem _root_.solution (h1 : PairLin) (h2 : PairRt) (hinj : ∀ x ∈ W, cls h x = 0 → x = 0) (hW : IsStable W)
    (hWA : ∀ x ∈ W, IsAutForm x) (hWQ : ∀ s ∈ W, GrowQ s.1) {V : Submodule ℂ (Sm E N)} (hV : IsStable V)
    (hVW : V ≤ W)
    (hVfd : ∀ (L : Subgroup (GL (Fin N) (Af E))), IsOpen (L : Set (GL (Fin N) (Af E))) → ∀ (Y : Type)
      [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] (ρ : Representation ℂ (Kinf E N) Y),
        GlobalTheory.Published.AutFin.IsContRep ρ → FiniteDimensional ℂ (V ⊓ typePart L ρ : Submodule ℂ (Sm E N)))
    {U : Submodule ℂ (Sm E N)} (hU : IsStable U) (hUA : ∀ χ ∈ U, IsAutForm χ) (hUP : ∀ χ ∈ U, GrowP χ.1)
    {χ : Sm E N} (hχ : χ ∈ U) : ∃ a ∈ V, ∀ u ∈ V, pr χ.1 u.1 = inner ℂ (cls h u) (cls h a) := by
  obtain ⟨L, hLo, hLc, hχT⟩ := exists_type (hUA χ hχ)
  have : FiniteDimensional ℂ (orbSpan χ) := (hUA χ hχ).kfin
  have hρ := isContRep_sub (orbSpan χ) (orbSpan_stable χ)
  set ρ := sub (cptRep E N) (orbSpan χ) (orbSpan_stable χ)
  set F : Submodule ℂ (Sm E N) := V ⊓ typePart L ρ with hFdef
  have : FiniteDimensional ℂ F := hVfd L hLo _ ρ hρ
  have hFW : F ≤ W := inf_le_left.trans hVW
  have hadd : ∀ (S : Submodule ℂ (Sm E N)), S ≤ W → ∀ x ∈ S, ∀ y ∈ S,
      pr χ.1 (x + y).1 = pr χ.1 x.1 + pr χ.1 y.1 :=
    fun S hS x hx y hy => ((h1 E N).2 χ.1 x.1 y.1 1 (hUP χ hχ) (hWQ x (hS hx)) (hWQ y (hS hy))).1
  have hsm : ∀ (S : Submodule ℂ (Sm E N)), S ≤ W → ∀ (c : ℂ), ∀ x ∈ S, pr χ.1 (c • x).1 = conj c * pr χ.1 x.1 :=
    fun S hS c x hx => ((h1 E N).2 χ.1 x.1 x.1 c (hUP χ hχ) (hWQ x (hS hx)) (hWQ x (hS hx))).2
  obtain ⟨a, haF, ha⟩ := exists_rep h hinj F hFW (fun s => pr χ.1 s.1) (hadd F hFW) (hsm F hFW)
  refine ⟨a, haF.1, fun u hu => ?_⟩
  have : FiniteDimensional ℂ (orbitSpan L u) := orbitSpan_finiteDimensional L hLc u (hWA u (hVW hu))
  set S' : Submodule ℂ (Sm E N) := orbitSpan L u ⊔ F with hS'def
  have hS'V : S' ≤ V := sup_le (orbitSpan_le hV L hu) inf_le_left
  have hS'W : S' ≤ W := hS'V.trans hVW
  have hSL : ∀ l ∈ L, ∀ s ∈ S', finRep E N l s ∈ S' := fun l hl s hs => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hs
    rw [map_add]
    refine add_mem (Submodule.mem_sup_left (finRep_mem_orbitSpan hl hy)) (Submodule.mem_sup_right ?_)
    rw [hz.2.1 l hl]
    exact hz
  have hSK : ∀ k, ∀ s ∈ S', cptRep E N k s ∈ S' := fun k s hs => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hs
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (cptRep_mem_orbitSpan k hy))
      (Submodule.mem_sup_right ⟨hV (.cpt k) z hz.1, cptRep_mem_typePart hz.2 k⟩)
  obtain ⟨p, hpS, hp⟩ := exists_rep h hinj S' hS'W (fun s => pr χ.1 s.1) (hadd S' hS'W) (hsm S' hS'W)
  have hpT := rep_mem_typePart h h1 h2 hinj hW hWQ hU hUP hχ hχT S' hS'W hSL hSK hpS hp
  have hpF : p ∈ F := ⟨hS'V hpS, hpT⟩
  have hpa : p = a := rep_unique h hinj hFW hpF haF fun s hs => by
    rw [← hp s (Submodule.mem_sup_right hs), ← ha s hs]
  rw [hp u (Submodule.mem_sup_left (mem_orbitSpan_self L u)), hpa]
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
