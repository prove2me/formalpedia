-- Prove2me | solution 1 for MassDataLevelSSteps.leviIntH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:28.860731+00:00
-- url     : https://prove2.me/submissions/8dca9451-ea46-4d33-ac2f-b2782dcd59b3

import Mathlib
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_StabilizerPreservesComplement
import Theorems.hex_db.hex_93.Thm_MassDataLevelSSteps_hermForm_base_conj_symm
import Theorems.hex_05.hex_73.Thm_MassDataLevelSSteps_rational_vector_mem_span
import Theorems.hex_ec.hex_ff.Thm_MassDataLevelSSteps_rational_vector_in_complement
import Theorems.hex_93.hex_e2.Thm_MassDataLevelSSteps_stabilizer_fixes_isotropic_e
import Theorems.hex_27.hex_e3.Thm_MassDataLevelSSteps_stabilizer_fixes_isotropic_f
import Theorems.hex_ba.hex_0c.Thm_MassDataLevelSSteps_stabilizer_fixes_span
import Theorems.hex_ab.hex_77.Thm_MassDataLevelSSteps_stabilizer_preserves_complement
import Theorems.hex_6b.hex_d2.Thm_MassDataLevelSSteps_witt_decomposition_lattice
import Theorems.hex_f1.hex_15.Thm_MassDataLevelSSteps_lin_mem_localLattice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4f.hex_ec.Thm_MassDataLevelSSteps_FrameW_frameOf_isStd
import Theorems.hex_44.hex_a3.Thm_MassDataLevelSSteps_FrameW_sig_apply
import Theorems.hex_02.hex_8f.Thm_MassDataLevelSSteps_LatW_adapted
import Theorems.hex_27.hex_17.Thm_MassDataLevelSSteps_LatW_latLoc_eq
import Theorems.hex_24.hex_1d.Thm_MassDataLevelSSteps_cmInst_holds
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {D : D7}
namespace MassDataLevelSSteps
theorem _root_.solution : LeviIntH := by
  intro D X w p n h hn hh hK
  classical
  have hstd := FrameW.frameOf_isStd X w
  have hee := hstd.1
  have hef := hstd.2.2.1
  have hσ : ∀ x, X.B.I.cm.sig (X.B.I.cm.sig x) = x := fun x => by simp [FrameW.sig_apply]
  have hJ : ∀ i j, X.B.I.cm.sig (X.B.I.J j i) = X.B.I.J i j := (cmInst_holds X).2.1
  have hfe : ∀ a b, hE X.B.I.cm.sig X.B.I.J ((frameOf X w).f a) ((frameOf X w).e b) = if a = b then 1 else 0 := by
    intro a b
    rw [← hermForm_base_conj_symm hσ hJ, hef b a]
    split_ifs with h1 h2 h2 <;> simp_all
  have had := LatW.adapted X w
  set M := latLoc (E := X.B.I.E) p.1 (LatW.LX X ∪ LatW.LW X ∪ LatW.LY X) with hM
  have hML : latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) = M := (LatW.latLoc_eq X p.1).symm
  have hK' : ∀ x, x ∈ M ↔ lin _ X.B.I.cm.sig X.B.I.J (n * h) x ∈ M := by
    rw [← hML]; exact fun x => hK x
  have hKi : (n * h)⁻¹ ∈ KvSubT X p := (KvSubT X p).inv_mem hK
  have hKi' : ∀ x, x ∈ M ↔ lin _ X.B.I.cm.sig X.B.I.J (n * h)⁻¹ x ∈ M := by
    rw [← hML]; exact fun x => hKi x
  have hgen : ∀ y ∈ LatW.LX X ∪ LatW.LW X ∪ LatW.LY X, ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y ∈ M :=
    fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩
  have hWgen : ∀ y ∈ LatW.LW X, ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y ∈ M :=
    fun y hy => hgen y (Or.inl (Or.inr hy))
  have hLWM : ∀ u, u ∈ latLoc (E := X.B.I.E) p.1 (LatW.LW X) → u ∈ M := by
    intro u hu
    exact (Submodule.span_mono (Set.image_mono (fun y hy => Or.inl (Or.inr hy)))) hu
  have hdec : ∀ {m x w' : Fin X.B.I.n → Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E}, m ∈ M →
      x ∈ spanR (F := X.B.I.F) (Fv X.B.I.F p.1) (frameOf X w).e Set.univ →
      WbR (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X w) w' → m = x + w' →
      w' ∈ latLoc (E := X.B.I.E) p.1 (LatW.LW X) := fun hm hx hw he =>
    witt_decomposition_lattice p.1 (frameOf X w) hee hef hfe (LatW.LX X) (LatW.LW X) (LatW.LY X) had.1 had.2.1 had.2.2 hm hx hw he
  have hh' : h⁻¹ ∈ Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X w) := inv_mem hh
  have hn' : n⁻¹ ∈ Nsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X w) := inv_mem hn

  have hXY : ∀ g ∈ Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X w), ∀ y ∈ LatW.LX X ∪ LatW.LY X,
      lin _ X.B.I.cm.sig X.B.I.J g (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y) = ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y := by
    intro g hg y hy
    rcases hy with hy | hy
    · exact stabilizer_fixes_span (frameOf X w) hg _ (stabilizer_fixes_isotropic_e (frameOf X w) hg) _ (rational_vector_mem_span _ y (had.1 y hy))
    · exact stabilizer_fixes_span (frameOf X w) hg _ (stabilizer_fixes_isotropic_f (frameOf X w) hg) _ (rational_vector_mem_span _ y (had.2.1 y hy))

  have hW1 : ∀ y ∈ LatW.LW X, lin _ X.B.I.cm.sig X.B.I.J h (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y) ∈ M := by
    intro y hy
    set u := lin _ X.B.I.cm.sig X.B.I.J h (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y)
    have hu : WbR _ X.B.I.cm.sig X.B.I.J (frameOf X w) u := stabilizer_preserves_complement (frameOf X w) hh (rational_vector_in_complement _ y (had.2.2 y hy))
    have hnu := hn.2 u (fun a => (hu a).1)
    have hm : lin _ X.B.I.cm.sig X.B.I.J n u ∈ M := by
      have := (hK' _).1 (hWgen y hy)
      rwa [lin_mul] at this
    exact hLWM u (hdec hm hnu hu (sub_add_cancel _ _).symm)

  have hW2 : ∀ y ∈ LatW.LW X, lin _ X.B.I.cm.sig X.B.I.J h⁻¹ (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y) ∈ M := by
    intro y hy
    set y' := ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y
    have hy' : WbR _ X.B.I.cm.sig X.B.I.J (frameOf X w) y' := rational_vector_in_complement _ y (had.2.2 y hy)
    have hx' := hn'.2 y' (fun a => (hy' a).1)
    set x' := lin _ X.B.I.cm.sig X.B.I.J n⁻¹ y' - y'
    have hfix : lin _ X.B.I.cm.sig X.B.I.J h⁻¹ x' = x' :=
      stabilizer_fixes_span (frameOf X w) hh' _ (stabilizer_fixes_isotropic_e (frameOf X w) hh') _ hx'
    have hm : x' + lin _ X.B.I.cm.sig X.B.I.J h⁻¹ y' ∈ M := by
      have := (hKi' _).1 (hWgen y hy)
      rw [mul_inv_rev, lin_mul] at this
      have e : lin _ X.B.I.cm.sig X.B.I.J n⁻¹ y' = y' + x' := by simp [x']
      rw [e, map_add, hfix, add_comm] at this
      exact this
    exact hLWM _ (hdec hm hx' (stabilizer_preserves_complement (frameOf X w) hh' hy') rfl)
  have hall : ∀ g ∈ Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X w),
      (∀ y ∈ LatW.LW X, lin _ X.B.I.cm.sig X.B.I.J g (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y) ∈ M) →
      ∀ m ∈ M, lin _ X.B.I.cm.sig X.B.I.J g m ∈ M := by
    intro g hgH hgW m hm
    refine lin_mem_localLattice p.1 g _ ?_ m hm
    intro y hy
    rcases hy with (hy | hy) | hy
    · rw [hXY g hgH y (Or.inl hy)]; exact hgen y (Or.inl (Or.inl hy))
    · exact hgW y hy
    · rw [hXY g hgH y (Or.inr hy)]; exact hgen y (Or.inr hy)
  show ∀ x, x ∈ latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) ↔
    lin _ X.B.I.cm.sig X.B.I.J h x ∈ latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))
  rw [hML]
  intro x
  constructor
  · exact hall h hh hW1 x
  · intro hx
    have := hall h⁻¹ hh' hW2 _ hx
    rwa [lin_inv_lin] at this
end MassDataLevelSSteps
