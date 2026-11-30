-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.ffl_opApply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:24:50.402467+00:00
-- url     : https://prove2.me/submissions/67fd8ac1-f6e1-4783-b39b-bf679c474265

import Definitions.hex_45.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpA
import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_41.hex_90.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UsCompose
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_3e.hex_09.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_OpLocal
import Theorems.hex_13.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_ck_mono_set
import Theorems.hex_ba.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_op_congr
import Theorems.hex_25.hex_ce.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_op_smul
import Theorems.hex_32.hex_50.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_ck_op
import Theorems.hex_6e.hex_56.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_word_le_opOrder
import Theorems.hex_3f.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_sgs_gv
import Theorems.hex_22.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_commutes_loc
import Theorems.hex_27.hex_65.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_level_zero_iff
import Theorems.hex_aa.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_ck_of_smoothLev
import Theorems.hex_1a.hex_8c.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_smoothLev_of_ck
import Theorems.hex_48.hex_29.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_sgs_mk
import Theorems.hex_d4.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_rho_mk
import Theorems.hex_cd.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_inSS_mk
import Theorems.hex_a6.hex_4d.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_uw_one
import Theorems.hex_4c.hex_6e.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_one
import Theorems.hex_f0.hex_4a.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_unit
import Theorems.hex_26.hex_ce.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_sCkOn_mono
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ContDiff Topology
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution (D : RealPlaceData k r Wp Wq) {O UU : Set (Mat k r)} (hO : Q.IsDom k r D.z D.z' 0 O)
    (hOU : ∀ g ∈ O, g ∈ GV k r → g ∈ UU) {Θ : DiffOp k r Wp Wq} (hS : ∀ T ∈ Θ, CkOn ⊤ UU T.coef)
    (hC : Commutes D UU Θ) {J : Mat k r → (Wq →L[ℂ] Wp)} (hJ : J ∈ Q.FFl k r D.z D.z' D.π D.π' 0 O) :
    opApply Θ J ∈ Q.FFl k r D.z D.z' D.π D.π' 0 O := by
  have hJc : CkOn ⊤ (GV k r ∩ O) J := ck_of_smoothLev hJ.1
  have n1 : (1 : Mat k r) ∈ Nset k r := (Formalism.QuantumDeterminants.nSubgroup k r).1
  have n1' : (1 : Mat k r) ∈ Q.Nlev k r 0 := ⟨n1, (level_zero_iff _).2 gv_one⟩
  have key : ∀ (p : SS k r), D.inSS p → ∀ c : ℂ, (∀ x ∈ GV k r, x ∈ O → rho D p J x = c • J x) →
      ∀ g ∈ GV k r, g ∈ O → sgs p g ∈ O → rho D p (opApply Θ J) g = c • opApply Θ J g := by
    intro p hp c hc g hg hgO hsO
    rw [← commutes_loc D hC hp (sCkOn_mono le_top hJc) (hOU g hgO hg) hg ⟨sgs_gv D hp hg, hsO⟩,
      op_congr Θ hO.1 hc hg hgO, op_smul]
  have hπ1 : D.π 1 = ContinuousLinearMap.id ℂ Wp := D.π_rep.1
  have hπ1' : D.π' 1 = ContinuousLinearMap.id ℂ Wq := D.π'_rep.1
  refine ⟨smoothLev_of_ck (ck_op (m := ⊤) (o := opOrder Θ) (by rw [top_add]; exact hJc) Θ fun T hT =>
    ⟨ck_mono_set (fun g hg => hOU g hg.2 hg.1) (hS T hT), word_le_opOrder Θ T hT⟩), ?_, ?_, ?_⟩
  · intro g hg n hn
    have hni : n⁻¹ ∈ Nset k r := (Formalism.QuantumDeterminants.nSubgroup k r).2.2 _ hn.1
    let p : SS k r := mkSS 1 n⁻¹ 1 1
    have hp : D.inSS p := inSS_mk D (uw_one _) hni (uw_one _) n1
    have hs : ∀ x, sgs p x = n * x := fun x => by
      rw [sgs_mk, inv_one, Matrix.nonsing_inv_nonsing_inv _ (gv_unit hn.1.1)]; simp
    have hr : ∀ (F : Mat k r → (Wq →L[ℂ] Wp)) x, rho D p F x = F (n * x) := fun F x => by
      rw [rho_mk, inv_one, hπ1, hπ1', hs]; simp
    have hO' : n * g ∈ O := by
      have := hO.2 g hg n ⟨1, uw_one _, n, hn, by simp⟩ 1 ⟨1, uw_one _, 1, n1', by simp⟩
      simpa using this
    rw [← hr (opApply Θ J) g]
    exact key p hp _ (fun x hx hxO => by rw [hr]; exact hJ.2.1 x ⟨(level_zero_iff _).2 hx, hxO⟩ n hn) g hg.1.1 hg.2
      (by rw [hs]; exact hO')
  · intro g hg n hn
    let p : SS k r := mkSS 1 1 1 n
    have hp : D.inSS p := inSS_mk D (uw_one _) n1 (uw_one _) hn.1
    have hs : ∀ x, sgs p x = x * n := fun x => by
      rw [sgs_mk, inv_one]; simp
    have hr : ∀ (F : Mat k r → (Wq →L[ℂ] Wp)) x, rho D p F x = F (x * n) := fun F x => by
      rw [rho_mk, inv_one, hπ1, hπ1', hs]; simp
    have hO' : g * n ∈ O := by
      have := hO.2 g hg 1 ⟨1, uw_one _, 1, n1', by simp⟩ n ⟨1, uw_one _, n, hn, by simp⟩
      simpa using this
    rw [← hr (opApply Θ J) g]
    exact key p hp _ (fun x hx hxO => by rw [hr]; exact hJ.2.2.1 x ⟨(level_zero_iff _).2 hx, hxO⟩ n hn) g hg.1.1 hg.2
      (by rw [hs]; exact hO')
  · intro g hg h hh h' hh'
    have hi : h⁻¹ ∈ UWset k r D.z := Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hh
    have hi' : h'⁻¹ ∈ UWset k r D.z' := Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hh'
    let p : SS k r := mkSS h⁻¹ 1 h' 1
    have hp : D.inSS p := inSS_mk D hi n1 hh' n1
    have hs : ∀ x, sgs p x = h * x * h' := fun x => by
      rw [sgs_mk, inv_one, Matrix.nonsing_inv_nonsing_inv _ (gv_unit hh.1)]; simp
    have hr : ∀ (F : Mat k r → (Wq →L[ℂ] Wp)) x,
        rho D p F x = (D.π h⁻¹).comp ((F (h * x * h')).comp (D.π' h'⁻¹)) := fun F x => by
      rw [rho_mk, hs]
    have a1 : (D.π h⁻¹).comp (D.π h) = ContinuousLinearMap.id ℂ Wp := by
      rw [← D.π_rep.2 _ hi _ hh, Matrix.nonsing_inv_mul _ (gv_unit hh.1), hπ1]
    have a2 : (D.π h).comp (D.π h⁻¹) = ContinuousLinearMap.id ℂ Wp := by
      rw [← D.π_rep.2 _ hh _ hi, Matrix.mul_nonsing_inv _ (gv_unit hh.1), hπ1]
    have b1 : (D.π' h'⁻¹).comp (D.π' h') = ContinuousLinearMap.id ℂ Wq := by
      rw [← D.π'_rep.2 _ hi' _ hh', Matrix.nonsing_inv_mul _ (gv_unit hh'.1), hπ1']
    have b2 : (D.π' h').comp (D.π' h'⁻¹) = ContinuousLinearMap.id ℂ Wq := by
      rw [← D.π'_rep.2 _ hh' _ hi', Matrix.mul_nonsing_inv _ (gv_unit hh'.1), hπ1']
    have hO' : h * g * h' ∈ O :=
      hO.2 g hg h ⟨h, hh, 1, n1', by simp⟩ h' ⟨h', hh', 1, n1', by simp⟩
    have k1 := key p hp 1 (fun x hx hxO => by
      rw [hr, hJ.2.2.2 x ⟨(level_zero_iff _).2 hx, hxO⟩ h hh h' hh', one_smul, ← ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc, a1, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc, b2,
        ContinuousLinearMap.comp_id]) g hg.1.1 hg.2 (by rw [hs]; exact hO')
    rw [hr, one_smul] at k1
    rw [← k1, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, b1, ContinuousLinearMap.comp_id,
      ← ContinuousLinearMap.comp_assoc, a2, ContinuousLinearMap.id_comp]
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
