-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeYq.appLE_awayMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:42:16.948152+00:00
-- url     : https://prove2.me/submissions/9ba629d7-45c0-41b6-b9ca-aa1875b32be3

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c3.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioCocycle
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeYq
namespace GlobalTheory.CompanionTheory.ConeYq
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} {N e : ℕ} (i : X ⟶ PSpace K N)
    {f g x : MvPolynomial (Fin (N + 1)) K}
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K e) (hx : x = f * g) (W : X.Opens)
    (hW : W ≤ i ⁻¹ᵁ Proj.basicOpen _ x) (hW' : W ≤ i ⁻¹ᵁ Proj.basicOpen _ f)
    (u : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) f) :
    (i.appLE _ W hW').hom ((Proj.awayToSection _ f).hom u) =
      (i.appLE _ W hW).hom ((Proj.awayToSection _ x).hom
        (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) hg hx u)) := by
  have h := congrArg (fun φ => φ.hom u)
    (Proj.awayMap_awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom] at h
  rw [h]
  exact (congrArg (fun φ => φ.hom ((Proj.awayToSection _ f).hom u)) (Scheme.Hom.map_appLE i hW _)).symm
end GlobalTheory.CompanionTheory.ConeYq
