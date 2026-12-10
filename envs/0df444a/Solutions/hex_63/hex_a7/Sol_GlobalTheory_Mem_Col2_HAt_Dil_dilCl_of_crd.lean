-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.HAt.Dil.dilCl_of_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:48:10.150181+00:00
-- url     : https://prove2.me/submissions/99d452c3-fcb8-46a0-92a0-f266fe82e86f

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjectionStatement
import Definitions.hex_64.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRelationClassesCoordinatesStatement
import Definitions.hex_90.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlaceStatement
import Definitions.hex_c8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiamondElementsStepLevelsStatement
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_46.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorHermitianSideLevelPrime
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt GlobalTheory.Mem.Col2.HAt.Dil
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
set_option maxHeartbeats 2000000
namespace GlobalTheory.Mem.Col2.HAt.Dil
theorem _root_.solution (A : AtTTied u) (P : ∀ i hi, LvTied u A i hi) (i : ℕ) (hi : i ≤ D.R.m)
    (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (c : (D.mem u).C.cls i)
    (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
    (hl : Formalism.L2.Forms.mulLat γ.1.1 (clsCrd D u i hi ((D.fm u).dil i v a c)) = clsCrd D u i hi c)
    (hv : ∀ (z : Formalism.L2.Forms.Ld D u i hi ((D.fm u).dil i v a c)) (z' : Formalism.L2.Forms.Ld D u i hi c), z'.1 = γ.1.1 *ᵥ z.1 →
        (D.fm u).fv i v _ ((P i hi).pr v _ z) = (a : (D.mem u).A.Fv v) * (D.fm u).fv i v c ((P i hi).pr v c z'))
    (ho : ∀ v', v' ≠ v → ∀ (z : Formalism.L2.Forms.Ld D u i hi c) (z' : Formalism.L2.Forms.Ld D u i hi ((D.fm u).dil i v a c)),
        z.1 = γ.1.1 *ᵥ z'.1 → (D.fm u).fv i v' _ ((P i hi).pr v' _ z') = (D.fm u).fv i v' c ((P i hi).pr v' c z)) :
    DilCl A P i v a c (gx i hi γ) := by
  refine ⟨?_, fun z hz => ?_, fun v' hv' z hz => ?_⟩
  · refine Submodule.map_injective_of_injective
      (f := ((crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E)))
      (crdN D i hi).injective ?_
    exact (lc_gmap i hi γ _).trans hl
  · rw [prH_eq A P hi, prH_eq A P hi]
    exact hv _ _ (crdN_gx i hi γ z.1)
  · rw [prH_eq A P hi, prH_eq A P hi]
    exact ho v' hv' _ _ (crdN_gx i hi γ z.1)
end GlobalTheory.Mem.Col2.HAt.Dil
