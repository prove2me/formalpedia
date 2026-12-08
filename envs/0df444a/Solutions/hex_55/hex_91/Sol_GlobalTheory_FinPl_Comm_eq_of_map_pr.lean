-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.eq_of_map_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:35:08.957663+00:00
-- url     : https://prove2.me/submissions/ca187d42-242c-4027-9021-b5b82c0d5217

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotient
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientParaStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitutionStatement
import Definitions.hex_6c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToFourierJacobiHandedFamilyContinuousAutomStatement
import Definitions.hex_e0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairedThetaKernelContinuousAndRationallyInvarianStatement
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiHandOffAutomorphicStatement
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaUnfoldingEquivariantUnitaryGroups
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_MixModel_mt_injective
import Theorems.hex_3b.hex_83.Thm_GlobalTheory_MixModel_mt_inv
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv
import Theorems.hex_02.hex_e5.Thm_GlobalTheory_OrientedSmall_mt_mul_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_smul



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {p : SplitPt D k}
namespace GlobalTheory.FinPl.Comm
theorem _root_.solution {S : HSp D} {g g' : GA D S} (hg : SuppAt p.e S g) (hg' : SuppAt p.e S g')
    (h : (mt S g).map p.pr = (mt S g').map p.pr) : g = g' := by
  have key : ∀ {m n : ℕ} (x y : Mx D m n), x.map p.pr = y.map p.pr → p.e • x = p.e • y := fun x y hxy => by
    ext i j
    change p.e * x i j = p.e * y i j
    rw [← p.sec_pr, ← p.sec_pr]
    exact congrArg p.sec (congrFun (congrFun hxy i) j)
  have hinv : (mt S g⁻¹).map p.pr = (mt S g'⁻¹).map p.pr := by
    have a1 : (mt S g⁻¹).map p.pr * (mt S g).map p.pr = 1 := by
      rw [← Matrix.map_mul, mt_inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have a2 : (mt S g').map p.pr * (mt S g'⁻¹).map p.pr = 1 := by
      rw [← Matrix.map_mul, mt_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← Matrix.mul_one ((mt S g⁻¹).map p.pr), ← a2, ← h, ← Matrix.mul_assoc, a1, Matrix.one_mul]
  have h1 := key _ _ h
  have h2 := key _ _ hinv
  have h3 : ∀ x : GA D S, cA D p.e • mt S x = giA S * (adj (p.e • mt S x⁻¹) * gA S) := fun x => by
    rw [adj_smul, Matrix.smul_mul, Matrix.mul_smul, ← mt_inv, inv_inv]
  have h4 : cA D p.e • mt S g = cA D p.e • mt S g' := by rw [h3, h3, h2]
  apply mt_injective S
  ext i j
  have b1 := hg i j
  have b2 := hg' i j
  have b3 : p.e * mt S g i j = p.e * mt S g' i j := congrFun (congrFun h1 i) j
  have b4 : cA D p.e * mt S g i j = cA D p.e * mt S g' i j := congrFun (congrFun h4 i) j
  rw [Matrix.sub_apply] at b1 b2
  linear_combination b2 - b1 + b3 + b4
end GlobalTheory.FinPl.Comm
