-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.UpChart.upAt_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:41:27.853263+00:00
-- url     : https://prove2.me/submissions/1eefadeb-c517-428e-a82f-6ebcc56f1078

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Definitions.hex_ae.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeNotMemOfMemQE
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetFramesInvariantRationalUnitary
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_f6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcPrVEqOneOfAdAt
import Definitions.hex_cb.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpKeepsChart
import Definitions.hex_29.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNotMemConjMem
import Definitions.hex_83.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLOneEqDual
import Definitions.hex_2c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvMapMulMapMulCancelComplexEmbedding
import Definitions.hex_88.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGamMemUJ
import Definitions.hex_08.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CosetInMvUp
import Definitions.hex_1f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvSmulMem
import Theorems.hex_77.hex_87.Thm_GlobalTheory_Mem_Col2_UpChart_f_out
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_Col_seenC_T_mem
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_d1.hex_23.Thm_GlobalTheory_LvT_StartTie_ForgetsFrames_up
import Theorems.hex_da.hex_35.Thm_GlobalTheory_Mem_Col2_T_notMem_QE
import Theorems.hex_6d.hex_2a.Thm_GlobalTheory_Mem_Col2_mv_up
import Theorems.hex_c6.hex_cd.Thm_GlobalTheory_Mem_Col2_ne_of_T_notMem
import Theorems.hex_92.hex_46.Thm_GlobalTheory_Mem_Col2_ysAt_off
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.UpChart
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Col2.UpChart
theorem _root_.solution (hI : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι) (i : ℕ) (P : (B.primes X).vT u) (c : (I.stp u a i).Cl)
    (x : ((I.atIn u a).A i).lv P c) (hx : ((I.atIn u a).A i).fv P c x = 1) :
    (upperParabolic I u a i P c x).1.1.deco.1 = ((I.stp u a i).rep c).1.1.deco.1.up P (B.T u : 𝓞 B.fields.E)
      (Quotient.out x : ((I.atIn u a).A i).N c.1 ((I.stp u a i).rep c)) ∧
    (upperParabolic I u a i P c x).1.1.1.2 = ((I.stp u a i).rep c).1.1.1.2 := by
  have hQ := T_notMem_QE I.sel (I.tup a) u l.pr hI.sel_ok (hI.T_mem u)
  have h := mv_up (B.T u) ((I.stp u a i).rep c) P (moveHyp_of_ok l.pr u P) (T_unif (FieldsLaws.fields_ok B) l.pr u P)
    (fun w => ne_of_T_notMem l.pr u P (hQ w.1 w.2)) (ysAt_off I.sel (I.tup a) (I.cst a) l.pr u hQ i P) (Quotient.out x).2
    (f_out I l u a i P c x hx)
  exact ⟨h.1, h.2.1⟩
end GlobalTheory.Mem.Col2.UpChart
