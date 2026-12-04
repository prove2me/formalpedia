-- Prove2me | solution 1 for GlobalTheory.CechPoset.CechPosetH2Surjective.posetTwoCocycle_sub_correcting_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:15:46.178155+00:00
-- url     : https://prove2.me/submissions/92c35482-6ba2-4b46-a6d1-f4287ec56eb6

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosetTwoCocycleEqCechImageAddCoboundary
import Theorems.hex_2a.hex_db.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_wv_eq
import Theorems.hex_2c.hex_54.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_wv_cocycle
import Theorems.hex_44.hex_cb.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_pa_subset
import Theorems.hex_0e.hex_aa.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_pt_hom
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPoset
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechPoset
open GlobalTheory.CechPoset.CechPosetH2Surjective
variable {κ : Type} [LinearOrder κ] {R : Type} [CommRing R] {F : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CechPoset.CechPosetH2Surjective
theorem _root_.solution (w : Z2 F) {a b d : (NE κ)ᵒᵖ} (φ : a ⟶ b) (ψ : b ⟶ d) :
    w.1 a b d φ ψ - d1 F (fc w.1) a b d φ ψ = V w.1 (mn a) (mn b) (mn d) d := by
  have ha : mn a ∈ sub b := sub_subset φ (mn_mem a)
  have hb : mn b ∈ sub b := mn_mem b
  have hq := pa_subset ha hb
  have c1 := wv_cocycle w (homOf (a := pt (mn a)) (pt_hom a)) φ ψ
  have c3 := wv_cocycle w (homOf (a := pt (mn a)) (b := pa (mn a) (mn b)) (by simp))
    (homOf (a := pa (mn a) (mn b)) (b := b) hq) ψ
  have c4 := wv_cocycle w (homOf (a := pt (mn b)) (b := pa (mn a) (mn b)) (by simp))
    (homOf (a := pa (mn a) (mn b)) (b := b) hq) ψ
  rw [d1_apply, ← wv_eq w.1 φ ψ]
  simp only [fc, V, u, map_sub]
  linear_combination -c1 + c3 - c4
end GlobalTheory.CechPoset.CechPosetH2Surjective
