-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KWP.part_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:19:44.397645+00:00
-- url     : https://prove2.me/submissions/c2dfe32f-7180-4fb5-974c-41a78eb20d36

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
import Theorems.hex_e1.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_KWP_aeval_mul_apply
import Theorems.hex_57.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_KWP_raise
import Theorems.hex_91.hex_af.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_add
import Theorems.hex_bf.hex_d5.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_zero
import Theorems.hex_8d.hex_c9.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_num_drop
import Theorems.hex_b6.hex_46.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_den_mul
import Theorems.hex_7e.hex_75.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_congr
import Theorems.hex_42.hex_26.Thm_Formalism_MainNotions_UnusedSlot80_KWP_prod_ps_mem
import Theorems.hex_93.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_KWP_level_form
import Theorems.hex_25.hex_a0.Thm_Formalism_MainNotions_UnusedSlot80_KWP_mmDen_eq
import Theorems.hex_b4.hex_1c.Thm_Formalism_MainNotions_UnusedSlot80_KWP_downB_eq
import Theorems.hex_7b.hex_df.Thm_Formalism_MainNotions_UnusedSlot80_KWP_nnNum_eq
import Theorems.hex_1a.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_KWP_nnDen_eq
import Theorems.hex_2c.hex_0c.Thm_Formalism_MainNotions_UnusedSlot80_KWP_mmF_le_H
import Theorems.hex_7a.hex_22.Thm_Formalism_MainNotions_UnusedSlot80_KWP_nnNF_le_H
import Theorems.hex_52.hex_06.Thm_Formalism_MainNotions_UnusedSlot80_KWP_nnDF_le_H
import Theorems.hex_10.hex_a7.Thm_Formalism_MainNotions_UnusedSlot80_KWP_size_pos
import Theorems.hex_56.hex_ab.Thm_Formalism_MainNotions_UnusedSlot80_KWP_toNat_sub_of
import Theorems.hex_f6.hex_23.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inId_of_inFr
import Theorems.hex_01.hex_fa.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__aeval_d7b610c1cef3
import Theorems.hex_fa.hex_7a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP_pp__eq_3a9438b041d0
import Theorems.hex_44.hex_ff.Thm_Formalism_MainNotions_UnusedSlot80_KWP_mem_JS_thin
import Theorems.hex_1f.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_KWP_mem_JS_up
import Theorems.hex_97.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_KWP_mem_JS_down
import Theorems.hex_01.hex_8b.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inId_Lam
import Theorems.hex_62.hex_c2.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_Lam
import Theorems.hex_28.hex_d8.Thm_Formalism_MainNotions_UnusedSlot80_KWP_gsub_eq
import Theorems.hex_6d.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_KWP_xsub_ppo
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d3.hex_13.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_step
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_95.hex_71.Thm_Formalism_MainNotions_UnusedSlot80_KL_aeval_mul_apply
import Theorems.hex_91.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_aeval
import Theorems.hex_8f.hex_d2.Thm_Formalism_MainNotions_UnusedSlot80_KL_step
import Theorems.hex_7c.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_nnDen_eq
import Theorems.hex_5d.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_nnNum_eq
import Theorems.hex_2b.hex_9a.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_downB_eq
import Theorems.hex_d6.hex_24.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_mmDen_eq
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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


section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
section ThetaShiftProofs
open Formalism.MainNotions.LocalTheoryWindows
end ThetaShiftProofs
section Pi0
open Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates
end Pi0
section Down
end Down
section Main
open Formalism.MainNotions.LocalTheoryWindows
private theorem dnF_eq_zero_or_mmF_eq_zero (A : ArcP n) (τ : Formalism.MainNotions.LocalTheoryWindows.LT) : dnF τ = 0 ∨ mmF A τ = 0 := by
  cases τ with
  | thin => exact Or.inl rfl
  | up b => exact Or.inl rfl
  | down b => exact Or.inr rfl
private theorem nnNF_eq_zero_or_nnDF_eq_zero (A : ArcP n) (τ : Formalism.MainNotions.LocalTheoryWindows.LT) : nnNF A τ = 0 ∨ nnDF τ = 0 := by
  cases τ with
  | thin => exact Or.inr rfl
  | up b => exact Or.inl rfl
  | down b => exact Or.inr rfl
end Main
end Formalism.MainNotions.UnusedSlot80.KWP
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
open Formalism.MainNotions.LocalTheoryWindows
namespace Formalism.MainNotions.UnusedSlot80.KWP
theorem _root_.solution [IsDomain O] (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hKL : KillerLevCore W)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5 : 5 ≤ PD.p) (hS : PsStable W)
    (hπ : W.π₀ ∈ W.AΔ) (hRAT : Formalism.MainNotions.UnusedSlot80.CutU.RATCore W) (A : ArcP n) (hOK : A.OK) {c : ZMod n}
    (hc : c ∈ A.cuts) {f : W.EE} (h1 : InFr W c 1 (abelian₂ W A c (A.len c)) f)
    (h2 : InFr W c 1 (mmDen W A c) f)
    (h3 : InFr W c (W.π₀ * downB W A c) (mmDen W A c) (W.γE W.gam f - f)) :
    InFr W c (W.π₀ * nnNum W A c) (nnDen W A c)
      (W.γE W.gam (PPγ W (A.len c) (A.JS c) f) - PPγ W (A.len c) (A.JS c) f) := by
  obtain ⟨hl1, hl2, -⟩ := hOK.2.2.1 c hc
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨F, hFdef⟩ : ∃ F : W.EE,
      F = W.γE W.gam (PPγ W (A.len c) (A.JS c) f) - PPγ W (A.len c) (A.JS c) f := ⟨_, rfl⟩
  rw [← hFdef]
  obtain ⟨α₂, hα₂_def⟩ : ∃ α : ℕ → ℤ,
      α = fun t : ℕ => ((0 : ℕ) : ℤ) - (mmF A (A.ty (c - (t : ZMod n))) : ℕ) := ⟨_, rfl⟩
  obtain ⟨α₃, hα₃_def⟩ : ∃ α : ℕ → ℤ, α = fun t : ℕ =>
      (dnF (A.ty (c - (t : ZMod n))) : ℤ) - (mmF A (A.ty (c - (t : ZMod n))) : ℕ) := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E : ℕ → ℤ, E = fun t : ℕ =>
      (nnNF A (A.ty (c - (t : ZMod n))) : ℤ) - (nnDF (A.ty (c - (t : ZMod n))) : ℕ) := ⟨_, rfl⟩
  have hα₂t : ∀ t : ℕ, α₂ t = ((0 : ℕ) : ℤ) - (mmF A (A.ty (c - (t : ZMod n))) : ℕ) :=
    fun t => by rw [hα₂_def]
  have hα₃t : ∀ t : ℕ, α₃ t =
      (dnF (A.ty (c - (t : ZMod n))) : ℤ) - (mmF A (A.ty (c - (t : ZMod n))) : ℕ) := fun t => by rw [hα₃_def]
  have hEt : ∀ t : ℕ, E t =
      (nnNF A (A.ty (c - (t : ZMod n))) : ℤ) - (nnDF (A.ty (c - (t : ZMod n))) : ℕ) := fun t => by rw [hE_def]
  have hF1 : F = Polynomial.aeval (γL W) (∏ i ∈ insert 0 ((A.JS c).erase 0), fac W (A.len c) i) f := by
    rw [hFdef, gsub_eq, show PPγ W (A.len c) (A.JS c) f =
      Polynomial.aeval (γL W) (PPO W (A.len c) (A.JS c)) f from rfl, ← aeval_mul_apply, xsub_ppo]
  have hF2' : F = Polynomial.aeval (γL W) (PPO W (A.len c) (A.JS c)) (W.γE W.gam f - f) := by
    rw [hFdef, gsub_eq, show PPγ W (A.len c) (A.JS c) f =
      Polynomial.aeval (γL W) (PPO W (A.len c) (A.JS c)) f from rfl, ← aeval_mul_apply, mul_comm,
      aeval_mul_apply, ← gsub_eq]
  have hF2 : F = Polynomial.aeval (γL W) (∏ i ∈ (A.JS c).erase 0, fac W (A.len c) i)
      (Polynomial.aeval (γL W) (∑ k ∈ Finset.range (PD.p ^ A.len c), (Polynomial.X : Polynomial O) ^ k)
        (W.γE W.gam f - f)) := by
    rw [hF2']; exact ppγ_eq W (A.len c) (A.JS c) _
  have hLamF : InFr W c 1 (abelian₂ W A c (A.len c)) F := by
    have h' : InId W c (A.len c) (fun s => ((0 : ℕ) : ℤ) - (A.Hs c (A.len c) s : ℕ)) F := by
      rw [hF1]
      exact Formalism.MainNotions.UnusedSlot80.KL.inId_aeval (W := W) hS _ f (inId_Lam W h1)
    exact inFr_Lam W h'
  have hf2 : InId W c (A.len c) α₂ f := by
    rw [hα₂_def]
    refine inId_of_inFr W (A.len c) (fun _ => 0) (fun t => mmF A (A.ty (c - (t : ZMod n))))
      (fun _ _ => Or.inl rfl) ?_
    simp only [pow_zero, Finset.prod_const_one]
    have h2' := h2
    rw [mmDen_eq] at h2'
    exact h2'
  have hdn : downB W A c ∈ W.AΔ := by rw [downB_eq]; exact prod_ps_mem W hπ _ _
  have hnn : nnDen W A c ∈ W.AΔ := by rw [nnDen_eq]; exact prod_ps_mem W hπ _ _
  have hf3 : InId W c (A.len c) α₃ (W.γE W.gam f - f) := by
    have h3' := h3
    rw [mul_comm] at h3'
    have h3'' := inFr_num_drop W hπ h3'
    rw [downB_eq, mmDen_eq] at h3''
    rw [hα₃_def]
    exact inId_of_inFr W (A.len c) (fun t => dnF (A.ty (c - (t : ZMod n))))
      (fun t => mmF A (A.ty (c - (t : ZMod n)))) (fun t _ => dnF_eq_zero_or_mmF_eq_zero A (A.ty (c - (t : ZMod n)))) h3''
  have hg3 : InId W c (A.len c) α₃ (Polynomial.aeval (γL W)
      (∑ k ∈ Finset.range (PD.p ^ A.len c), (Polynomial.X : Polynomial O) ^ k) (W.γE W.gam f - f)) :=
    Formalism.MainNotions.UnusedSlot80.KL.inId_aeval (W := W) hS _ _ hf3
  have hH2 : ∀ t < A.len c, -(A.Hs c (A.len c) t : ℤ) ≤ α₂ t := fun t ht => by
    have := mmF_le_H A hOK hc ht; rw [hα₂t]; omega
  have hH3 : ∀ t < A.len c, -(A.Hs c (A.len c) t : ℤ) ≤ α₃ t := fun t ht => by
    have := mmF_le_H A hOK hc ht; rw [hα₃t]; omega
  have hnum3 : numI W (A.len c) α₃ = downB W A c := by
    unfold numI
    rw [downB_eq]
    exact Finset.prod_congr rfl fun t _ => by
      rw [hα₃t, (toNat_sub_of _ _ (dnF_eq_zero_or_mmF_eq_zero A (A.ty (c - (t : ZMod n))))).1]
  have hden3 : denI W (A.len c) α₃ = mmDen W A c := by
    unfold denI
    rw [mmDen_eq]
    exact Finset.prod_congr rfl fun t _ => by
      rw [hα₃t, (toNat_sub_of _ _ (dnF_eq_zero_or_mmF_eq_zero A (A.ty (c - (t : ZMod n))))).2]
  have hπ3 : InIdπ W c (A.len c) α₃ (W.γE W.gam f - f) := by
    have h3' := h3
    unfold InFr at h3'
    obtain ⟨u, hu, e⟩ := h3'
    unfold InIdπ
    refine ⟨u, hu, ?_⟩
    rw [hnum3, hden3, e]
    congr 1; ring
  have hLamM : abelian₂ W A c (A.len c) = mmDen W A c *
      ∏ s ∈ Finset.range (A.len c), ps W s ^ (A.Hs c (A.len c) s - mmF A (A.ty (c - (s : ZMod n)))) := by
    unfold abelian₂
    rw [mmDen_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [← pow_add]
    congr 1
    have := mmF_le_H A hOK hc (Finset.mem_range.1 ht)
    omega
  have hπF : InFr W c W.π₀ (abelian₂ W A c (A.len c)) F := by
    have hP := inIdπ_aeval W hR hS (PPO W (A.len c) (A.JS c)) (W.γE W.gam f - f) hπ3
    unfold InIdπ at hP
    obtain ⟨u, hu, e⟩ := hP
    rw [hnum3, hden3] at e
    unfold InFr
    refine ⟨(∏ s ∈ Finset.range (A.len c),
        ps W s ^ (A.Hs c (A.len c) s - mmF A (A.ty (c - (s : ZMod n))))) * downB W A c * u,
      mul_mem (mul_mem (prod_ps_mem W hπ _ _) hdn) hu, ?_⟩
    rw [hF2', hLamM, map_mul, mul_right_comm, e, ← map_mul]
    congr 1; ring
  have step : ∀ s < A.len c, ∀ (α : ℕ → ℤ) (g : W.EE) (T : Finset ℤ) (N : ℕ),
      InId W c (A.len c) α g → Finset.Ico (α s) (α s + N) ⊆ T → α s + N = E s →
      (∀ t < A.len c, -(A.Hs c (A.len c) t : ℤ) ≤ α t) →
      F = Polynomial.aeval (γL W) (∏ i ∈ T, fac W (A.len c) i) g →
      ∃ κ : ℕ, ∃ f₁ f₂ : W.EE, lE W κ * F = f₁ + f₂ ∧
        InFr W c (ps W s ^ (E s).toNat)
          (ps W s ^ (-(E s)).toNat * ∏ t ∈ (Finset.range (A.len c)).erase s, ps W t ^ A.Hs c (A.len c) t) f₁ ∧
        InFr W c (W.π₀ * abelian₂ W A c (A.len c)) 1 f₂ := by
    intro s hs α g T N hg hT hN hH hFg
    obtain ⟨κ, hκ⟩ := raise W hKL hCA hS hg hs N T hT
    rw [hN, ← hFg] at hκ
    exact ⟨κ, _, 0, (add_zero _).symm,
      level_form W hπ (Finset.mem_range.2 hs) α (E s) (A.Hs c (A.len c))
        (fun t ht => hH t (Finset.mem_range.1 (Finset.mem_of_mem_erase ht))) hκ, inFr_zero W c _ _⟩
  have hdec : ∀ s < A.len c, ∃ κ : ℕ, ∃ f₁ f₂ : W.EE, lE W κ * F = f₁ + f₂ ∧
      InFr W c (ps W s ^ (E s).toNat)
        (ps W s ^ (-(E s)).toNat * ∏ t ∈ (Finset.range (A.len c)).erase s, ps W t ^ A.Hs c (A.len c) t) f₁ ∧
      InFr W c (W.π₀ * abelian₂ W A c (A.len c)) 1 f₂ := by
    intro s hs
    cases hty : A.ty (c - (s : ZMod n)) with
    | thin =>
      refine step s hs α₂ f _ (2 * A.G₀) hf2 ?_ ?_ hH2 hF1
      · intro i hi
        rw [Finset.mem_Ico, hα₂t, hty] at hi
        simp only [mmF] at hi
        by_cases h0 : i = 0
        · rw [h0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨h0, mem_JS_thin A hs hty (by omega) (by omega)⟩)
      · rw [hα₂t, hEt, hty]; simp only [mmF, nnNF, nnDF]; omega
    | up b =>
      refine step s hs α₃ _ _ A.S hg3 ?_ ?_ hH3 hF2
      · intro i hi
        rw [Finset.mem_Ico, hα₃t, hty] at hi
        simp only [dnF, mmF] at hi
        exact Finset.mem_erase.2 ⟨by omega, mem_JS_up A hs hty (Finset.mem_Ico.2 ⟨by omega, by omega⟩)⟩
      · rw [hα₃t, hEt, hty]; simp only [dnF, mmF, nnNF, nnDF]; omega
    | down b =>
      have hb : 1 ≤ b := by
        have h' := size_pos A hOK (c - (s : ZMod n)) (by rw [hty]; rfl)
        rw [hty] at h'
        exact h'
      refine step s hs α₃ _ _ A.S hg3 ?_ ?_ hH3 hF2
      · intro i hi
        rw [Finset.mem_Ico, hα₃t, hty] at hi
        simp only [dnF, mmF] at hi
        exact Finset.mem_erase.2 ⟨by omega, mem_JS_down A hs hty (Finset.mem_Ico.2 ⟨by omega, by omega⟩)⟩
      · rw [hα₃t, hEt, hty]; simp only [dnF, mmF, nnNF, nnDF]; omega
  have hE : ∀ s < A.len c, -(A.Hs c (A.len c) s : ℤ) ≤ E s ∧ E s ≤ A.Hs c (A.len c) s := by
    intro s hs
    have h₁ := nnDF_le_H A hOK hc hs
    have h₂ := nnNF_le_H A hOK hc hs
    rw [hEt]
    constructor <;> omega
  obtain ⟨f₁, f₂, hsum, hf₁, hf₂⟩ := hRAT hCA h5 A c (A.len c) 1 E le_rfl hE F hLamF hdec
    (fun _ => ⟨0, F, 0, by simp [lE], hπF, inFr_zero W c _ _⟩)
  have hf₁' : InFr W c (W.π₀ * nnNum W A c) (nnDen W A c) f₁ := by
    rw [pow_one] at hf₁
    refine inFr_congr W ?_ ?_ hf₁
    · rw [nnNum_eq]
      congr 1
      exact Finset.prod_congr rfl fun t _ => by
        rw [hEt, (toNat_sub_of _ _ (nnNF_eq_zero_or_nnDF_eq_zero A (A.ty (c - (t : ZMod n))))).1]
    · rw [nnDen_eq]
      exact Finset.prod_congr rfl fun t _ => by
        rw [hEt, (toNat_sub_of _ _ (nnNF_eq_zero_or_nnDF_eq_zero A (A.ty (c - (t : ZMod n))))).2]
  have hLamN : abelian₂ W A c (A.len c) = nnNum W A c *
      ∏ s ∈ Finset.range (A.len c), ps W s ^ (A.Hs c (A.len c) s - nnNF A (A.ty (c - (s : ZMod n)))) := by
    unfold abelian₂
    rw [nnNum_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [← pow_add]
    congr 1
    have := nnNF_le_H A hOK hc (Finset.mem_range.1 ht)
    omega
  have hf₂' : InFr W c (W.π₀ * nnNum W A c) (nnDen W A c) f₂ := by
    have h' := inFr_den_mul W hnn hf₂
    rw [one_mul, hLamN, ← mul_assoc] at h'
    exact inFr_num_drop W (prod_ps_mem W hπ _ _) h'
  rw [hsum]
  exact inFr_add W hf₁' hf₂'
end Formalism.MainNotions.UnusedSlot80.KWP
