-- Prove2me | solution 1 for GlobalTheory.TwOrbFin.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:06:43.453463+00:00
-- url     : https://prove2.me/submissions/f670b079-b125-4bcd-a4e2-79f4f61b6d6e

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLeftCosetRepresentativesStatement
import Definitions.hex_31.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecompositionStatement
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecompositionStatement
import Definitions.hex_a2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedDoubleCosetsLocal
import Theorems.hex_fa.hex_f1.Thm_GlobalTheory_TwOrbFin_Bnd_mono
import Theorems.hex_f1.hex_58.Thm_GlobalTheory_TwOrbFin_bnd_finset
import Theorems.hex_02.hex_f4.Thm_GlobalTheory_TwOrbFin_Bnd_mul
import Theorems.hex_8d.hex_1e.Thm_GlobalTheory_TwOrbFin_Bnd_inv
import Theorems.hex_80.hex_ff.Thm_GlobalTheory_TwOrbFin_Bnd_map
import Theorems.hex_e5.hex_4f.Thm_GlobalTheory_TwOrbFin_Bnd_nrm
import Theorems.hex_3b.hex_c5.Thm_GlobalTheory_TwOrbFin_nrmG_twConj
import Theorems.hex_f8.hex_86.Thm_GlobalTheory_TwOrbFin_finite_of_bnd
import Theorems.hex_ff.hex_3e.Thm_GlobalTheory_TwOrbFin_bnd_dbl
import Theorems.hex_db.hex_9c.Thm_GlobalTheory_TwOrbFin_sigG_iterate_self
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_81.hex_4e.Thm_GlobalTheory_LKRes_Model_sigHT_KHT
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_96.hex_b2.Thm_GlobalTheory_T_centralizer_finite_decomposition
import Theorems.hex_7a.hex_73.Thm_GlobalTheory_T_finite_left_coset_representatives
import Theorems.hex_e6.hex_d2.Thm_GlobalTheory_T_twisted_centralizer_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TwOrbFin
namespace GlobalTheory.TwOrbFin
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (r : ℕ) (γ : Gp G) (δ z : Gr G r) (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ), 0 < r → regular₂ G γ → IsNrm G r γ δ z → IsTest (sigG G r) (KHT p G.m G.n r G.Fw) K φ → {q : DoubleCoset.Quotient (GlobalTheory.BCT.twCent (sigG G r) δ : Set (Gr G r)) (K : Set (Gr G r)) | φ ((Quotient.out q)⁻¹ * δ * sigG G r (Quotient.out q)) ≠ 0}.Finite := by
  intro p _ G r γ δ z K φ hr hγ hN hT
  obtain ⟨hcomm, -, -, S, hS⟩ := hT
  have hc : Cmd (KHT p G.m G.n r G.Fw) := fun s => GlobalTheory.T.finite_left_coset_representatives p G r hr s
  have hσ0 : ∀ k ∈ KHT p G.m G.n r G.Fw, sigG G r k ∈ KHT p G.m G.n r G.Fw :=
    fun k hk => GlobalTheory.LKRes.Model.sigHT_KHT p G.m G.n r G.Fw k hk
  let C : Set (Gr G r) := {g | φ g ≠ 0}
  have hC : Bnd (KHT p G.m G.n r G.Fw) C := (bnd_dbl hc S).mono fun g hg => by
    obtain ⟨s, hs, k₁, hk₁, k₂, hk₂, e⟩ := hS g hg
    exact ⟨s, hs, k₁, hk₁, k₂, hk₂, e⟩
  obtain ⟨E, hE⟩ := hC.nrm hc (sigG G r) hσ0 r
  obtain ⟨D₁, hD₁⟩ := GlobalTheory.T.centralizer_finite_decomposition p G r hr γ hγ E
  let A : Set (Gr G r) := {g | ∃ d ∈ D₁, ∃ k ∈ KHT p G.m G.n r G.Fw, g = z⁻¹ * d * k}
  have hA : Bnd (KHT p G.m G.n r G.Fw) A := by
    refine ⟨D₁.image (z⁻¹ * ·), ?_⟩
    rintro g ⟨d, hd, k, hk, rfl⟩
    exact ⟨z⁻¹ * d, Finset.mem_image.2 ⟨d, hd, rfl⟩, k, hk, rfl⟩
  obtain ⟨E₂, hE₂⟩ := (hA.mul hc hC).mul hc ((hA.map (sigG G r) hσ0).inv hc)
  obtain ⟨D₃, hD₃⟩ := GlobalTheory.T.twisted_centralizer_decomposition p G r hr γ hγ δ z hN E₂
  refine finite_of_bnd (K₀ := KHT p G.m G.n r G.Fw) (GlobalTheory.BCT.twCent (sigG G r) δ) K hcomm.1 _
    ((bnd_finset D₃).mul hc hA) (fun x => φ (x⁻¹ * δ * sigG G r x) ≠ 0) ?_
  intro x hx
  have hy : nrmG (sigG G r) r (x⁻¹ * δ * sigG G r x) ∈ nrmG (sigG G r) r '' C := ⟨_, hx, rfl⟩
  obtain ⟨e, he, k, hk, hek⟩ := hE _ hy
  have key : (z * x)⁻¹ * inclG G r γ * (z * x) = e * k := by
    rw [← hek, nrmG_twConj, sigG_iterate_self G hr, hN]; group
  obtain ⟨t, htc, d, hd, k₁, hk₁, hzx⟩ := hD₁ (z * x) ⟨e, he, k, hk, key⟩
  have ht'c : z⁻¹ * t * z * nrmG (sigG G r) r δ = nrmG (sigG G r) r δ * (z⁻¹ * t * z) := by
    rw [hN]
    calc z⁻¹ * t * z * (z⁻¹ * inclG G r γ * z) = z⁻¹ * (t * inclG G r γ) * z := by group
      _ = z⁻¹ * (inclG G r γ * t) * z := by rw [htc]
      _ = _ := by group
  have hxe : x = z⁻¹ * t * z * (z⁻¹ * d * k₁) := by
    calc x = z⁻¹ * (z * x) := by group
      _ = _ := by rw [hzx]; group
  have ht' : z⁻¹ * t * z = x * (z⁻¹ * d * k₁)⁻¹ := by rw [hxe]; group
  have hmem : (z⁻¹ * t * z)⁻¹ * δ * sigG G r (z⁻¹ * t * z) ∈
      {g | ∃ u ∈ {g | ∃ a ∈ A, ∃ c ∈ C, g = a * c}, ∃ v ∈ {g | g⁻¹ ∈ sigG G r '' A}, g = u * v} := by
    refine ⟨(z⁻¹ * d * k₁) * (x⁻¹ * δ * sigG G r x), ⟨_, ⟨d, hd, k₁, hk₁, rfl⟩, _, hx, rfl⟩,
      (sigG G r (z⁻¹ * d * k₁))⁻¹, ?_, ?_⟩
    · show ((sigG G r (z⁻¹ * d * k₁))⁻¹)⁻¹ ∈ sigG G r '' A
      rw [inv_inv]
      exact ⟨_, ⟨d, hd, k₁, hk₁, rfl⟩, rfl⟩
    · rw [ht', map_mul, map_inv]; group
  obtain ⟨e₂, he₂, k₂, hk₂, h₂⟩ := hE₂ _ hmem
  obtain ⟨u, hu, d₃, hd₃, k₃, hk₃, hu'⟩ := hD₃ _ ht'c ⟨e₂, he₂, k₂, hk₂, h₂⟩
  refine ⟨u, hu, d₃ * k₃ * (z⁻¹ * d * k₁), ⟨d₃ * k₃, ⟨d₃, hd₃, k₃, hk₃, rfl⟩, _, ⟨d, hd, k₁, hk₁, rfl⟩, rfl⟩, ?_⟩
  rw [hxe, hu']; group
end GlobalTheory.TwOrbFin
