-- Prove2me | solution 1 for GlobalTheory.T.non_generic_corank_one_terms_family_cut_by_defect
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:37:16.701718+00:00
-- url     : https://prove2.me/submissions/bcae6744-529e-4ddf-b9f8-46e032e88bd0

import Mathlib
import Definitions.hex_63.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOneTermsFamilyCutByDefect
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_3d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOneTermsFamilyCutByDefectStatement
import Theorems.hex_df.hex_e4.Thm_Formalism_L2_SG_Closed_TermFun_holds
import Theorems.hex_05.hex_a3.Thm_Formalism_L2_SG_Corank_finrank_VS
import Theorems.hex_77.hex_df.Thm_Formalism_L2_SG_NGCut_CorankRelation_corankOne_equivalence_holds
import Theorems.hex_92.hex_07.Thm_Formalism_L2_SG_NGCut_CorankRelation_hT_eq_zero_of_mem_Hp
import Theorems.hex_dc.hex_6b.Thm_Formalism_L2_SG_NGCut_CorankRelation_mem_Hp_of_orth
import Theorems.hex_5a.hex_b6.Thm_Formalism_L2_SG_NGCut_CorankRelation_mem_ThPairs
import Theorems.hex_37.hex_64.Thm_Formalism_L2_SG_NGCut_CorankRelation_mem_Xsp_mapLF
import Theorems.hex_44.hex_b3.Thm_Formalism_L2_SG_NGCut_CorankRelation_s0_eq_one_iff_Th_eq_Hp
import Theorems.hex_40.hex_5e.Thm_GlobalTheory_NGClass_ngClass_rows
import Theorems.hex_81.hex_3b.Thm_GlobalTheory_Unfold_RowCls_frame_orth_Xsp
import Theorems.hex_eb.hex_81.Thm_GlobalTheory_Unfold_RowCls_mapLF_fvec
import Theorems.hex_17.hex_3b.Thm_GlobalTheory_Unfold_RowCls_mem_orth_Xsp
import Theorems.hex_36.hex_32.Thm_GlobalTheory_Unfold_RowCls_mem_orth_of
import Theorems.hex_6e.hex_5a.Thm_GlobalTheory_Unfold_RowCls_nrat_fvec_sub
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Unfold_RowCls_nrat_map_Xsp
import Theorems.hex_fb.hex_9a.Thm_GlobalTheory_Unfold_RowCls_one_mem_NRat
import Theorems.hex_53.hex_e3.Thm_GlobalTheory_Unfold_RowCls_orth_apply
import Theorems.hex_5d.hex_0e.Thm_PI_PairCorankPos_W_Th_le_Hp
import Theorems.hex_1c.hex_9f.Thm_PI_PairCorankPos_W_frame_mem_UUE
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped Classical TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.UG Formalism.UG.P Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
namespace Formalism.L2.SG.Pf.SatGram
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Corank
open Formalism.L2.SG.Full Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {D : D7} {X : HidaSetting D} (Y : Full X)
end Corank
end Formalism.L2.SG.Pf.SatGram
end
end
section
noncomputable section
open scoped Classical TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.UG Formalism.UG.P Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
namespace Formalism.L2.SG.Pf.SatGram
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Corank
open Formalism.L2.SG.Full Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {D : D7} {X : HidaSetting D} (Y : Full X)
end Corank
end Formalism.L2.SG.Pf.SatGram
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.RowCls
section Terms
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem nonGeneric_terms_same_coset_corank_one (t t' : TauC Y u u') (ht : t ∈ (Y.tO u u').ngSet) (hlam : t.lam = t'.lam)
    (hlam' : t.lam' = t'.lam') (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hn : n ∈ NRat (lf D (X.Fu u)))
    (n' : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hn' : n' ∈ NRat (lf D (X.Fu u'))) (he : t'.lin = n * t.lin * n') :
    (Y.tO u u').s0 t t' = 1 := by
  have hdim := Formalism.L2.SG.Corank.finrank_VS D
  have hGv : Gval (lf D (X.Fu u)) t.frame ≠ 0 := by
    intro h
    apply ht.1
    show Formalism.L2.SG.TermOp.Gt t = 0
    unfold Formalism.L2.SG.TermOp.Gt
    rw [if_pos ((Formalism.L2.SG.Pf.SatGram.gterm_G Y t).trans h)]
  have hlat : Submodule.IsLattice D.host.E t.lam := ((Y.rowsOK u).1 t.lam t.mem).2.1.1
  have hLF : IsLift t.lam (lf D (X.Fu u)) := ((Y.rowsOK u).1 t.lam t.mem).2.1.2.2.1
  have hLt : IsLift t.lam t.frame := t.rep.2.2.2.2.1
  have hL' : IsLift t.lam t'.frame := by rw [hlam]; exact t'.rep.2.2.2.2.1
  have hiso : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hiso' : t'.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t'.rep.2.2.1
  show Formalism.L2.SG.TermOp.s0T t t' = 1
  unfold Formalism.L2.SG.TermOp.s0T
  rw [if_pos ⟨hlam, hlam'⟩]
  refine (Formalism.L2.SG.NGCut.CorankRelation.s0_eq_one_iff_Th_eq_Hp D.R.k hdim t.lam hlat _ t.frame t'.frame _ hLF hLt hGv).2 ?_
  refine le_antisymm (PI.PairCorankPos.W.Th_le_Hp _ _ _ _ _) fun x hx => ?_
  have hxo : ∀ i, (VS D).hT (Sum.elim (lf D (X.Fu u)).fl.fvec t.frame.fl.fvec i) x = 0 := fun i =>
    Formalism.L2.SG.NGCut.CorankRelation.hT_eq_zero_of_mem_Hp t.lam _ t.frame hx
      (PI.PairCorankPos.W.frame_mem_UUE t.lam hlat _ t.frame hLF hLt i)
  have hxF : x ∈ orth (VS D) (Xsp (lf D (X.Fu u))) :=
    mem_orth_Xsp _ x fun a => by simpa [FlagG.fvec] using hxo (Sum.inl a.castSucc)
  have hxt : x ∈ orth (VS D) (Xsp t.frame) :=
    mem_orth_Xsp _ x fun a => by simpa [FlagG.fvec] using hxo (Sum.inr a.castSucc)

  have hXt : ∀ d ∈ Xsp (lf D (X.Fu u')), t.lin d ∈ Xsp t.frame := fun d hd =>
    (Formalism.L2.SG.NGCut.CorankRelation.mem_Xsp_mapLF t.lin hiso (lf D (X.Fu u')) _).2 (by simpa using hd)
  refine Submodule.mem_map.2 ⟨(x, n x), (Formalism.L2.SG.NGCut.CorankRelation.mem_ThPairs _ _ _ _ _ _).2 ⟨hx, ?_, ?_, ?_⟩, rfl⟩
  · refine Formalism.L2.SG.NGCut.CorankRelation.mem_Hp_of_orth t.lam _ t'.frame hLF hL' (n x) ?_
    rintro (a | b)
    · show (VS D).hT ((lf D (X.Fu u)).fl.fvec a) (n x) = 0
      have h1 : (VS D).hT ((lf D (X.Fu u)).fl.fvec a) x = 0 := hxo (Sum.inl a)
      have h2 := frame_orth_Xsp (lf D (X.Fu u)) a _ (hn.2.2 x hxF)
      have h3 : n x = x + (n x - x) := by abel
      rw [h3, map_add, h1, h2, add_zero]
    · show (VS D).hT (t'.frame.fl.fvec b) (n x) = 0
      have hf : t'.frame.fl.fvec b = n (t.lin (n' ((lf D (X.Fu u')).fl.fvec b))) := by
        show (mapLF t'.lin (lf D (X.Fu u'))).fl.fvec b = _
        rw [mapLF_fvec t'.lin hiso' _ b, he]
        rfl
      rw [hf, hn.1]
      have hd := nrat_fvec_sub (lf D (X.Fu u')) hn' b
      have h4 : n' ((lf D (X.Fu u')).fl.fvec b) =
          (lf D (X.Fu u')).fl.fvec b + (n' ((lf D (X.Fu u')).fl.fvec b) - (lf D (X.Fu u')).fl.fvec b) := by abel
      have h5 : (VS D).hT (t.lin ((lf D (X.Fu u')).fl.fvec b)) x = 0 := by
        have := hxo (Sum.inr b)
        simp only [Sum.elim_inr] at this
        rwa [show t.frame.fl.fvec b = t.lin ((lf D (X.Fu u')).fl.fvec b) from mapLF_fvec t.lin hiso _ b] at this
      rw [h4, map_add, map_add, LinearMap.add_apply, h5, orth_apply hxt (hXt _ hd), add_zero]
  · show x - n x ∈ Xsp (lf D (X.Fu u))
    have := (Xsp (lf D (X.Fu u))).neg_mem (hn.2.2 x hxF)
    simpa using this
  · show (t'.lin * t.lin⁻¹) x - n x ∈ Xsp t'.frame
    refine (Formalism.L2.SG.NGCut.CorankRelation.mem_Xsp_mapLF t'.lin hiso' (lf D (X.Fu u')) _).2 ?_
    set w := t.lin.symm x with hw
    have hwx : t.lin w = x := by simp [hw]
    have key : t'.lin (w - n'.symm w) = (t'.lin * t.lin⁻¹) x - n x := by
      rw [he]
      show n (t.lin (n' (w - n'.symm w))) = n (t.lin (n' (t.lin.symm x))) - n x
      rw [← hw, map_sub, LinearEquiv.apply_symm_apply, map_sub, map_sub, hwx]
    rw [← key, LinearEquiv.symm_apply_apply]

    have hwo : ∀ y ∈ Xsp (lf D (X.Fu u')), (VS D).hT y w = 0 := fun y hy => by
      rw [← hiso y w, hwx]
      exact orth_apply hxt (hXt y hy)
    have hv : n'.symm w ∈ orth (VS D) (Xsp (lf D (X.Fu u'))) := by
      refine mem_orth_of fun y hy => ?_
      rw [← hn'.1 y (n'.symm w), LinearEquiv.apply_symm_apply]
      exact hwo _ (nrat_map_Xsp _ hn' y hy)
    have h6 := hn'.2.2 _ hv
    rw [LinearEquiv.apply_symm_apply] at h6
    exact h6
end Terms
end GlobalTheory.Unfold.RowCls
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.RowCls
section Terms
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem clsRow_ngSet : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ConcTie X Y →
    ClsRow (Y.tO u u').ngSet (clsOf Y u u') := by
  intro D X Y u u' hT t ht t' ht' hn
  obtain ⟨hR, hS, hTr⟩ := Formalism.L2.SG.NGCut.CorankRelation.corankOne_equivalence_holds D X Y u u' hT
  have hiff : clsOf Y u u' t = clsOf Y u u' t' ↔
      ((Y.tO u u').rowOf t = (Y.tO u u').rowOf t' ∧ (Y.tO u u').s0 t t' = 1) := by
    constructor
    · intro heq
      have hm : t' ∈ clsOf Y u u' t' := ⟨ht', rfl, hR t' ht'⟩
      rw [← heq] at hm
      exact ⟨hm.2.1.symm, hm.2.2⟩
    · rintro ⟨hr, hs⟩
      ext x
      simp only [Formalism.L2.SG.RowsConc.clsOf, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx, hrx, hsx⟩
        exact ⟨hx, hrx.trans hr, hTr t' ht' t ht x hx hr.symm hrx.symm (hS t ht t' ht' hr hs) hsx⟩
      · rintro ⟨hx, hrx, hsx⟩
        exact ⟨hx, hrx.trans hr.symm, hTr t ht t' ht' x hx hr hrx.symm hs hsx⟩
  rw [hiff]
  refine ⟨fun h => h.1, fun hr => ⟨hr, ?_⟩⟩
  have hlam : t.lam = t'.lam := congrArg (fun r => (r.1 : Submodule (𝓞 D.host.E) (VS D).V)) hr
  have hlam' : t.lam' = t'.lam' := congrArg (fun r => (r.2.1 : Submodule (𝓞 D.host.E) (VS D).V)) hr
  have hmem : t'.lin ∈ nmlOf Y u u' t := by
    rw [hn]
    exact ⟨1, one_mem_NRat _, 1, one_mem_NRat _, by simp⟩
  obtain ⟨n, hnn, n', hnn', he⟩ := hmem
  exact nonGeneric_terms_same_coset_corank_one t t' ht hlam hlam' n hnn n' hnn' he
end Terms
end GlobalTheory.Unfold.RowCls
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.nonGeneric_term_classes_eq_rows_in_double_coset : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ConcTie X Y → ClsRow (Y.tO u u').ngSet (clsOf Y u u') := by
  first | exact @GlobalTheory.Unfold.RowCls.clsRow_ngSet | exact GlobalTheory.Unfold.RowCls.clsRow_ngSet | (intros; apply GlobalTheory.Unfold.RowCls.clsRow_ngSet <;> assumption)
end
section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
namespace GlobalTheory.SnFam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem famNG_holds : FamNG := by
  intro Cg cb Cw cT CT C0
  refine ⟨0, 0, fun C' Cl _ _ D large₂ X Y u u' hC => ?_⟩
  have hT : ConcTie X Y := hC.2.2
  exact ⟨rfl, GlobalTheory.T.nonGeneric_term_classes_eq_rows_in_double_coset D X Y u u' hT, (GlobalTheory.NGClass.ngClass_rows D X Y u u' hT).2.1⟩
end GlobalTheory.SnFam
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.SnFam.FamNG := by
  first | exact @GlobalTheory.SnFam.famNG_holds | exact GlobalTheory.SnFam.famNG_holds | (intros; apply GlobalTheory.SnFam.famNG_holds <;> assumption)
