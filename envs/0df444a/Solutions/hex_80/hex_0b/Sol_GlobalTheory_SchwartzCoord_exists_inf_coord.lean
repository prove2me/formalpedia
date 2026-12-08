-- Prove2me | solution 1 for GlobalTheory.SchwartzCoord.exists_inf_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:02:37.983689+00:00
-- url     : https://prove2.me/submissions/2c4b52a1-af68-4dd8-8539-e1fe79d22ac8

import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_be.hex_0c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilEisensteinSiegelConvergence_9e61607c922ca902
import Definitions.hex_4a.hex_1b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilSiegelFormula_8ab34a23f7f69cc1
import Definitions.hex_55.hex_09.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicStd_5290b2009c8cdb6e
import Definitions.hex_86.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCoordinatesInInfiniteFamily
import Definitions.hex_39.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchACompCoordEq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory GlobalTheory.SiegelFormula GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SchwartzCoord
variable {D : D7}
namespace GlobalTheory.SchwartzCoord
theorem _root_.solution {m n d : ℕ} (ε : Module.Basis (Fin d) D.host.F D.host.E)
    (y : Fin m × Fin n × Fin d → mixedEmbedding.mixedSpace D.host.F) :
    ∃ x : Mx D m n, (fun p => InfiniteAdeleRing.ringEquiv_mixedSpace D.host.F (coord ε x p).1) = y := by
  let b := Algebra.TensorProduct.basis (AF D.host.F) ε
  let c : Fin m × Fin n × Fin d → AF D.host.F := fun p =>
    ((InfiniteAdeleRing.ringEquiv_mixedSpace D.host.F).symm (y p), 0)
  refine ⟨fun i j => b.equivFun.symm fun k => c (i, j, k), ?_⟩
  funext p
  have h : coord ε (fun i j => b.equivFun.symm fun k => c (i, j, k) : Mx D m n) p = c p :=
    congrFun (b.equivFun.apply_symm_apply fun k => c (p.1, p.2.1, k)) p.2.2
  rw [h]
  exact (InfiniteAdeleRing.ringEquiv_mixedSpace D.host.F).apply_symm_apply (y p)
end GlobalTheory.SchwartzCoord
