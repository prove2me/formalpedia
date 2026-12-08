-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.emb_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:13:16.884324+00:00
-- url     : https://prove2.me/submissions/080f924d-74ef-46eb-851f-46b1425a2b5d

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
import Theorems.hex_55.hex_91.Thm_GlobalTheory_FinPl_Comm_eq_of_map_pr
import Theorems.hex_07.hex_be.Thm_GlobalTheory_FinPl_Comm_suppAt_emb
import Theorems.hex_09.hex_68.Thm_GlobalTheory_FinPl_Comm_emb_vecB
import Theorems.hex_4f.hex_39.Thm_GlobalTheory_FinPl_Comm_block_calc
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_c4.hex_79.Thm_GlobalTheory_MixModel_OrthDec_emb_jA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {S₀ A L : HSp D} {o : OrthDec S₀ A L} {ζ : Fin L.rank → D.host.E} {n : Type} [Fintype n] [DecidableEq n]
    {β : Frame p A n} {β₀ : Frame p S₀ (n ⊕ Fin 1)} (h : IsSumFrame o ζ β β₀) (g : GL n k) :
    o.emb (β.gl g, 1) = β₀.gl (RootEx.embX 1 g) := by
  refine eq_of_map_pr (p := p) (suppAt_emb o (β.gl_supp g)) (β₀.gl_supp _) ?_
  have e := block_calc p.pr _ _ _ _ _ _ _ (o.emb_jA (β.gl g) 1) (emb_vecB o ζ (β.gl g)) (β.gl_mat g) β.b'b
  rw [← h] at e
  rw [β₀.gl_mat, show (RootEx.embX 1 g).val = fromBlocks g.val 0 0 1 from rfl, ← e, Matrix.mul_assoc, β₀.bb',
    Matrix.mul_one]
end GlobalTheory.FinPl.Comm
