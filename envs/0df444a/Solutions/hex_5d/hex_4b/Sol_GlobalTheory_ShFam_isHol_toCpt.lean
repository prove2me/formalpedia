-- Prove2me | solution 1 for GlobalTheory.ShFam.isHol_toCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:11:03.69857+00:00
-- url     : https://prove2.me/submissions/5b41ec66-e4f4-4bea-b29b-e169f4d7aeda

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDomainCoordinatesHolomorphic
import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryArcLiftNotConvergesSymmetricDomain
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_0c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationHolomorphicOnFrames
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_32.hex_4c.Thm_GlobalTheory_HodgeDomain_ActionDeriv_isOpen_domFlat
import Theorems.hex_94.hex_04.Thm_GlobalTheory_HolChart_isHolTo_congr
import Theorems.hex_d0.hex_29.Thm_GlobalTheory_HolFibre_isHolTo_comp
import Theorems.hex_e4.hex_62.Thm_GlobalTheory_HolPeriods_isHolTo_comp
import Theorems.hex_12.hex_68.Thm_GlobalTheory_HolPeriods_isHolTo_congr
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_HolTorsion_isHolTo_comp
import Theorems.hex_f2.hex_f1.Thm_GlobalTheory_HolTorsion_isHolTo_congr
import Theorems.hex_0e.hex_83.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_isHolTo_comp
import Theorems.hex_ce.hex_6f.Thm_GlobalTheory_LocLift_isHolTo_comp
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_LocLift_isHolTo_comp_hom
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_LocLift_isHolTo_congr
import Theorems.hex_9e.hex_ec.Thm_GlobalTheory_PointUnif_isHolTo_comp
import Theorems.hex_a7.hex_d4.Thm_GlobalTheory_ShFam_BdArc_Leave_isHolTo_ptC
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_ad.hex_3b.Thm_GlobalTheory_ShFam_FinalTheorems_toCpt_zOf
import Theorems.hex_f6.hex_8f.Thm_GlobalTheory_ShFam_exists_holo_frame
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_1e.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam
namespace GlobalTheory.ShFam
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (U : (gen s.T.Z).Opens) (f : Γ(gen s.T.Z, U)), IsOpen {v ∈ DomFlat D.what₂.Tau j (N - j) | s.toCpt L k (unflat v) ∈ ptsIn (genStr s.T.Z) κ.σ₀ U} ∧ DifferentiableOn ℂ (fun v => ev (genStr s.T.Z) κ.σ₀ U f (s.toCpt L k (unflat v))) {v ∈ DomFlat D.what₂.Tau j (N - j) | s.toCpt L k (unflat v) ∈ ptsIn (genStr s.T.Z) κ.σ₀ U} := by
  intro D A N j S κ s L k U f
  classical
  obtain ⟨F, hF1, hF2⟩ := exists_holo_frame D A N j S κ s L k
  let sf : ReciprocityTheory.ChartRestriction.G.FD.Frame (s.fd k).Ψ N → (s.fd k).dom := fun x =>
    if h : x ∈ (s.fd k).dom then ⟨x, h⟩ else F 0
  have hsf : ∀ x (h : x ∈ (s.fd k).dom), sf x = ⟨x, h⟩ := fun x h => dif_pos h
  have hU : Formalism.L2.Pj.IsUnf (s.U κ.σ₀).toPj := (Formalism.L2.PjFree.isUnf_ofPj (s.U κ.σ₀).toPj).1 s.isUnf
  have h1 := BdArc.Leave.isHolTo_ptC (U := (s.U κ.σ₀).toPj) hU k sf fun x h => by rw [hsf x h]
  have h2 := LocLift.isHolTo_comp_hom h1 s.T.Z.jQ
  have ho : IsOpen (DomFlat D.what₂.Tau j (N - j)) := ActionDeriv.isOpen_domFlat
  have hβ : DifferentiableOn ℂ (fun v => (F (unflat v)).1) (DomFlat D.what₂.Tau j (N - j)) :=
    differentiableOn_pi.2 fun τ => differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hF2 τ a b
  have h3 := LocLift.isHolTo_comp h2 ho hβ fun v _ => (F (unflat v)).2
  have h4 : IsHolTo (DomFlat D.what₂.Tau j (N - j)) fun v => (s.toCpt L k (unflat v)).1 := by
    refine LocLift.isHolTo_congr h3 fun v hv => ?_
    have e : s.toCpt L k (unflat v) = s.framePt k (F (unflat v)) := by
      conv_lhs => rw [← (hF1 _ hv).1]
      exact s.toCpt_zOf L k _
    rw [e, hsf _ (F (unflat v)).2]
    rfl
  exact h4 U f
end GlobalTheory.ShFam
