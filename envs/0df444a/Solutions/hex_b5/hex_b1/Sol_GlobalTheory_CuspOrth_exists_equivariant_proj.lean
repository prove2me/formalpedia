-- Prove2me | solution 1 for GlobalTheory.CuspOrth.exists_equivariant_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:12:32.63616+00:00
-- url     : https://prove2.me/submissions/6834e331-ff81-4284-b1c0-1188bbeea548

import Mathlib
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_d2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLinearCombination
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Theorems.hex_07.hex_43.Thm_GlobalTheory_CuspOrth_eq_of_ip_eq
import Theorems.hex_69.hex_ab.Thm_GlobalTheory_CuspOrth_exists_linear_proj
import Theorems.hex_eb.hex_49.Thm_GlobalTheory_CuspOrth_ip_rt_proj
import Theorems.hex_93.hex_60.Thm_GlobalTheory_CuspOrth_le_bddSm
import Theorems.hex_2f.hex_79.Thm_GlobalTheory_CuspOrth_exists_proj
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e0.hex_b5.Thm_GlobalTheory_Petersson_pet_lie
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Petersson GlobalTheory.Published Formalism.L2.Host Filter Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CuspOrth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} {ω : HChar E}
  (μ : Measure (GA E a)) [μ.IsHaarMeasure]
namespace GlobalTheory.CuspOrth
theorem _root_.solution (hω : ω.IsUnitary) {π π' : CuspSub E a} (hπ : π.HasCentral ω) (hπ' : π'.HasCentral ω) :
    ∃ P : π'.V →ₗ[ℂ] π.V, (∀ o ψ, P (π'.op o ψ) = π.op o (P ψ)) ∧
      ∀ ψ : π'.V, ∀ φ ∈ π.V, pet (latticeGL E a) μ φ.1 ψ.1.1 = pet (latticeGL E a) μ φ.1 (P ψ).1.1 := by
  have hV := le_bddSm hω hπ
  have hV' := le_bddSm hω hπ'
  obtain ⟨P, hP⟩ := exists_linear_proj μ hω hV hV' fun ψ hψ => exists_proj μ hω hπ (hV' hψ) (π'.cusp ψ hψ).1
  refine ⟨P, fun o ψ => Subtype.ext (eq_of_ip_eq μ hω hV (P _).2 (π.op o _).2 fun x hx => ?_), hP⟩
  refine (hP _ x hx).symm.trans ?_
  cases o with
  | fin k =>
    exact ip_rt_proj μ hω hV (g := finGL E a k) (fun y hy => by
      rw [← map_inv]; exact π.stable (.fin _) y hy) (hV' ψ.2) (P ψ).2 (hP ψ) x hx
  | cpt k =>
    exact ip_rt_proj μ hω hV (g := infGL E a (Unitary.toUnits k)) (fun y hy => by
      rw [← map_inv, ← map_inv]; exact π.stable (.cpt _) y hy) (hV' ψ.2) (P ψ).2 (hP ψ) x hx
  | lie X =>
    have hx' := π.stable (.lie X) x hx
    have e1 := pet_lie μ hω X (hV hx) (hV' ψ.2) (hV hx') (hV' (π'.stable (.lie X) _ ψ.2))
    have e2 := pet_lie μ hω X (hV hx) (hV (P ψ).2) (hV hx') (hV (π.stable (.lie X) _ (P ψ).2))
    exact neg_injective (e1.symm.trans ((hP ψ _ hx').trans e2))
end GlobalTheory.CuspOrth
