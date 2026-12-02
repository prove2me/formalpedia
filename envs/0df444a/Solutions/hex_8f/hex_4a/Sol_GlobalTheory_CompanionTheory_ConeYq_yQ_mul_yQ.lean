-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeYq.yQ_mul_yQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:30.598533+00:00
-- url     : https://prove2.me/submissions/16e4c16b-2cac-4c37-94c8-ba3722bf3f85

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c3.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioCocycle
import Theorems.hex_90.hex_03.Thm_GlobalTheory_CompanionTheory_ConeYq_awayMap_ratio_trans
import Theorems.hex_7c.hex_d6.Thm_GlobalTheory_CompanionTheory_ConeYq_away_self
import Theorems.hex_9e.hex_2b.Thm_GlobalTheory_CompanionTheory_ConeYq_appLE_awayMap
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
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
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} {N m e : ℕ} (i : X ⟶ PSpace K N)
    (y : Fin m → MvPolynomial (Fin (N + 1)) K) (hy : ∀ k, (y k).IsHomogeneous e) (a b c : Fin m) (W : X.Opens)
    (ha : W ≤ uy i y a) (hb : W ≤ uy i y b) (hc : W ≤ uy i y c) :
    (i.appLE _ W hb).hom (yQ y hy a b) * (i.appLE _ W hc).hom (yQ y hy b c) = (i.appLE _ W hc).hom (yQ y hy a c) ∧
    (i.appLE _ W ha).hom (yQ y hy a a) = 1 := by
  have mem : ∀ k, y k ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K e :=
    fun k => (MvPolynomial.mem_homogeneousSubmodule e (y k)).2 (hy k)
  have mem1 : ∀ k, y k ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (1 • e) :=
    fun k => by simpa using mem k
  constructor
  · have hW : W ≤ i ⁻¹ᵁ Proj.basicOpen _ (y b * y c) := by
      rw [Proj.basicOpen_mul]
      exact le_inf hb hc
    have e1 : (i.appLE _ W hb).hom (yQ y hy a b) = _ :=
      appLE_awayMap i (mem c) (x := y b * y c) rfl W hW hb
        (HomogeneousLocalization.Away.mk _ (mem b) 1 (y a) (mem1 a))
    have e2 : (i.appLE _ W hc).hom (yQ y hy b c) = _ :=
      appLE_awayMap i (mem b) (x := y b * y c) (mul_comm _ _) W hW hc
        (HomogeneousLocalization.Away.mk _ (mem c) 1 (y b) (mem1 b))
    have e3 : (i.appLE _ W hc).hom (yQ y hy a c) = _ :=
      appLE_awayMap i (mem b) (x := y b * y c) (mul_comm _ _) W hW hc
        (HomogeneousLocalization.Away.mk _ (mem c) 1 (y a) (mem1 a))
    rw [e1, e2, e3, ← map_mul, ← map_mul, awayMap_ratio_trans (mem b) (mem c) (mem1 a) (mem1 b)]
  · have : yQ y hy a a = 1 := by
      unfold yQ
      rw [away_self (mem a) (mem1 a), map_one]
    rw [this, map_one]
end GlobalTheory.CompanionTheory.ConeYq
