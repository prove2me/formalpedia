-- Prove2me | solution 1 for GlobalTheory.LatAdelicBasis.exists_isLatBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:56:38.51376+00:00
-- url     : https://prove2.me/submissions/bbd93266-6235-406d-b089-d6c43710f60c

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegral
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Theorems.hex_dd.hex_db.Thm_GlobalTheory_LatAdelicBasis_exists_basis_hat
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatAdelicBasis
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LatAdelicBasis
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (r : ℕ) (hr : V.rank = r),
    ∃ β : GL (Fin r) (EAf D), LatticeBasisLifts.IsLatBasis V hr β := by
  intro D V r hr
  subst hr
  obtain ⟨h, -, hfg, hsp, -⟩ := GlobalTheory.Member.latHat_eq_hat_and_gram D V
  obtain ⟨β, hβ⟩ := exists_basis_hat D.host.F D.host.E _ hfg hsp
  refine ⟨β, fun z => ?_⟩
  rw [h]
  exact hβ z
end GlobalTheory.LatAdelicBasis
