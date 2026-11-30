-- Prove2me | solution 1 for LateralTheory.E.ChartsGeom_vpaPf.chartMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:11:14.524717+00:00
-- url     : https://prove2.me/submissions/0f2d37b5-2e85-4ca3-9528-49a52a7a0712

import Definitions.hex_bb.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_FibreIdem
import Definitions.hex_69.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_ChartsGeomVpaPf
import Theorems.hex_6e.hex_17.Thm_LateralTheory_E_ChartsGeom_vpaPf_chartEquiv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.StdChartsProof
open LateralTheory LateralTheory.E LateralTheory.E.ChartsGeom_vpaPf
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
namespace LateralTheory.E.ChartsGeom_vpaPf
theorem _root_.solution {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) {U : Z.Opens} (hU : IsAffineOpen U)
    (φ : Γ(Z, U) →+* K) (hi : Function.Injective φ) (B : Subalgebra A K) (hr : φ.range = B.toSubring)
    (hA : ∀ a : A, φ (p.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = algebraMap A K a) :
    chartMap hU φ hi B hr ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  have hp : p = Z.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop) := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hr2 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop ≫ Z.presheaf.map (homOfLE le_top : U ⟶ ⊤).op ≫
      CommRingCat.ofHom (chartEquiv φ hi B hr).toRingHom = CommRingCat.ofHom (algebraMap A B) := by
    ext a
    have := hA a
    simp only [Scheme.Hom.appLE, ConcreteCategory.comp_apply] at this
    simp [chartEquiv_apply]
    exact this
  rw [hp, chartMap, Category.assoc, ← Category.assoc hU.fromSpec, IsAffineOpen.fromSpec_toSpecΓ, ← Spec.map_comp,
    ← Spec.map_comp, ← hr2]
  simp only [Category.assoc]
end LateralTheory.E.ChartsGeom_vpaPf
