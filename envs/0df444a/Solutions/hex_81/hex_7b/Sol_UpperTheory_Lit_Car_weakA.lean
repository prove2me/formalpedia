-- Prove2me | solution 1 for UpperTheory.Lit.Car.weakA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:53.343506+00:00
-- url     : https://prove2.me/submissions/03ef4804-8f66-4003-8d9e-1674125c3caa

import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_c9.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PstAndWdAtOfIsRegAlg_127de3d2cd85db43
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_0a.hex_8e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_CuspOfCq
import Theorems.hex_84.hex_ba.Thm_UpperTheory_Lit_Car_galois_statement_weak_of_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car
namespace UpperTheory.Lit.Car
theorem _root_.solution {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    (h : Formalism.MainNotions.SumRepresentations.At.exists_galois_rep_local_global_compatible N A) : GaloisRepresentationsWeak N A := galois_statement_weak_of_full _ _ h
end UpperTheory.Lit.Car
