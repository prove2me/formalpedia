-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.LiftExt.isMultMap_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:47:38.508164+00:00
-- url     : https://prove2.me/submissions/dd0a5916-5bb3-4cfa-bfd9-23dcd5c2c25b

import Mathlib
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqCjOneSmul
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftAtReferenceTupleOverEnlargedBase
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_Mem_R3_Rw_LiftExt_isAutFunSm_iff
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_c1.hex_a8.Thm_GlobalTheory_SmoothForms_isAutFunSm_iff
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open GlobalTheory.Mem.KeepRef GlobalTheory.Mem.R3.Rw.WeilExt
open Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.LiftExt
variable {B B' : Base} {C : Cols B} {C' : Cols B'} {a : Late B C} {a' : Late B' C'}
  {V W : HSp a.D} {V' W' : HSp a'.D} {S : a.D.what₂.Tau → SPar} {S' : a'.D.what₂.Tau → SPar} {M : DSModel W S} {M' : DSModel W' S'}
namespace GlobalTheory.Mem.R3.Rw.LiftExt




theorem _root_.solution (hP : B'.toPre = B.toPre) (hW : HEq W' W) (h : DSTie M' M) {θ : InfFam a.D} {θ' : InfFam a'.D} (hθ : HEq θ' θ)
    {J : Set (GA a.D W)} {J' : Set (GA a'.D W')} (hJ : HEq J' J) {χ : GA a.D W → ℂ} {χ' : GA a'.D W' → ℂ} (hχ : HEq χ' χ)
    {T : MMap M} {T' : MMap M'} (hT : HEq T' T) : IsMultMap θ' M' J' χ' T' ↔ IsMultMap θ M J χ T := by
  set_option backward.isDefEq.lazyProjDelta false in
  have k := fun φ φ' => isAutFunSm_iff (φ := φ) (φ' := φ') hP hW hθ
  ((
  rcases B' with ⟨P'⟩
  change P' = B.toPre at hP
  subst hP
  ((
  have e : @Eq (type_of% W') (by (exact ((W) :))) W' := by (exact ((@eq_of_heq (type_of% W') W' (by (exact ((W) :))) (by (exact (hW :)))).symm :))
  clear hW
  subst e))
  obtain ⟨H', s', l', ε', f', _, _, _, _⟩ := M'
  rename_i n' i' _ _ _ _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  ((
  have e : @Eq (type_of% H') (by (exact ((M.H) :))) H' := by (exact ((@eq_of_heq (type_of% H') H' (by (exact ((M.H) :))) (by (exact (h1 :)))).symm :))
  clear h1
  subst e))
  ((
  have e : @Eq (type_of% n') (by (exact ((M.nacg) :))) n' := by (exact ((@eq_of_heq (type_of% n') n' (by (exact ((M.nacg) :))) (by (exact (h2 :)))).symm :))
  clear h2
  subst e))
  ((
  have e : @Eq (type_of% i') (by (exact ((M.ips) :))) i' := by (exact ((@eq_of_heq (type_of% i') i' (by (exact ((M.ips) :))) (by (exact (h3 :)))).symm :))
  clear h3
  subst e))
  ((
  have e : @Eq (type_of% s') (by (exact ((M.σ) :))) s' := by (exact ((@eq_of_heq (type_of% s') s' (by (exact ((M.σ) :))) (by (exact (h4 :)))).symm :))
  clear h4
  subst e))
  ((
  have e : @Eq (type_of% l') (by (exact ((M.lam) :))) l' := by (exact ((@eq_of_heq (type_of% l') l' (by (exact ((M.lam) :))) (by (exact (h5 :)))).symm :))
  clear h5
  subst e))
  ((
  have e : @Eq (type_of% ε') (by (exact ((M.ε) :))) ε' := by (exact ((@eq_of_heq (type_of% ε') ε' (by (exact ((M.ε) :))) (by (exact (h6 :)))).symm :))
  clear h6
  subst e))
  ((
  have e : @Eq (type_of% f') (by (exact ((M.fr) :))) f' := by (exact ((@eq_of_heq (type_of% f') f' (by (exact ((M.fr) :))) (by (exact (h7 :)))).symm :))
  clear h7
  subst e))))
  ((
  have e : @Eq (type_of% θ') (by (exact ((θ) :))) θ' := by (exact ((@eq_of_heq (type_of% θ') θ' (by (exact ((θ) :))) (by (exact (hθ :)))).symm :))
  clear hθ
  subst e))
  ((
  have e : @Eq (type_of% J') (by (exact ((J) :))) J' := by (exact ((@eq_of_heq (type_of% J') J' (by (exact ((J) :))) (by (exact (hJ :)))).symm :))
  clear hJ
  subst e))
  ((
  have e : @Eq (type_of% χ') (by (exact ((χ) :))) χ' := by (exact ((@eq_of_heq (type_of% χ') χ' (by (exact ((χ) :))) (by (exact (hχ :)))).symm :))
  clear hχ
  subst e))
  ((
  have e : @Eq (type_of% T') (by (exact ((T) :))) T' := by (exact ((@eq_of_heq (type_of% T') T' (by (exact ((T) :))) (by (exact (hT :)))).symm :))
  clear hT
  subst e))
  refine ⟨fun h => ⟨fun v => ?_, ?_, ?_, ?_, ?_⟩, fun h => ⟨fun v => ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (by with_unfolding_all exact ((k (T v) (((T v))) (((HEq.refl (T v))))).1 (((h.1 ((by with_unfolding_all exact (v :)))))) : _))
  · exact (by with_unfolding_all exact (h.2 :))
  · exact (by with_unfolding_all exact (h.3 :))
  · exact (by with_unfolding_all exact (h.4 :))
  · exact (by with_unfolding_all exact (h.5 :))
  · exact (by with_unfolding_all exact ((k (T ((v))) (((T ((by with_unfolding_all exact (v :)))))) (((HEq.refl (T ((by with_unfolding_all exact (v :)))))))).2 (h.1 ((v))) : _))
  · exact (by with_unfolding_all exact (h.2 :))
  · exact (by with_unfolding_all exact (h.3 :))
  · exact (by with_unfolding_all exact (h.4 :))
  · exact (by with_unfolding_all exact (h.5 :))
end GlobalTheory.Mem.R3.Rw.LiftExt
