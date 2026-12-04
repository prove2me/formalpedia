-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.liftTransNeed_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:21:16.650762+00:00
-- url     : https://prove2.me/submissions/1192ac81-0c19-4fb2-819e-cb932a16a1fc

import Mathlib
import Definitions.hex_33.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCoh
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_02.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohT
import Theorems.hex_a9.hex_c9.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_map_eq
import Theorems.hex_63.hex_35.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_map_mul
import Theorems.hex_19.hex_c2.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_xsp_mapLF
import Theorems.hex_5a.hex_b3.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_xsp_eq
import Theorems.hex_61.hex_a0.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_mem_gmap
import Theorems.hex_0b.hex_db.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_maps
import Theorems.hex_19.hex_26.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_iotaCompat
import Theorems.hex_05.hex_7f.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_grel_equiv
import Theorems.hex_20.hex_1b.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_grel_of_mk_eq
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_22.hex_35.Thm_Formalism_L2_SG_Closed_TermStable_holds
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_e8.hex_78.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_inv__61df5d0413f7
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_04.hex_7c.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_one__53f5c1665cca
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_9c.hex_4f.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_maps_X
import Theorems.hex_ec.hex_cf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_mul
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff
import Theorems.hex_03.hex_b7.Thm_PI_TCS_TrE_toO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open PI.DCRelEquiv.UnitaryGroupMassFormula (nlam_maps_X nlam_inv nlam_mul mem_orth_iff isom_app gmap_mul' gmap_inv' gmap_one')
open LiftRowCohT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (hR : RatPtNeed X) (hTR : ToTermRel X u u' (X.Fu u) (X.Fu u'))
    (hF : FrameFixNeed X Y u u') : LiftTransNeed X Y u u' := by
  intro s y β hs hy hP h1 h2
  obtain ⟨μ, hμi, hμΛ, hμX, hμo, hdc⟩ := hF s y β hs hy hP h1 h2
  have hRL : IsRowLat D (X.Fu u) s.lam := (Y.rowsOK u).1 s.lam s.mem
  have hγi : s.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := s.rep.2.2.1
  have hγΛ : Formalism.HermitianLatticesTheory.gmap s.lin s.lam' = s.lam := s.rep.2.2.2.1
  have hβi : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := hP.1.1
  have hβΛ : Formalism.HermitianLatticesTheory.gmap β s.lam = s.lam := hP.1.2
  have hδi : β * s.lin * μ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := mul_mem (mul_mem hβi hγi) hμi
  have hδΛ : Formalism.HermitianLatticesTheory.gmap (β * s.lin * μ) s.lam' = s.lam := by
    rw [gmap_mul', gmap_mul', hμΛ, hγΛ, hβΛ]
  have hPD : PD D s.lam (lf D (X.Fu u)) u' (mapLF (β * s.lin * μ) (lf D (X.Fu u'))) :=
    Formalism.L2.SG.Closed.TermStable_holds D u u' (X.Fu u) s.lam hRL y _ hdc
  obtain ⟨x, hx⟩ := hR _ hδi
  let q : GCar X u u' (X.Fu u) (X.Fu u') s.lam s.lam' := ⟨(x, β * s.lin * μ), hx, hδi, hδΛ, hPD⟩
  let s' : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') :=
    ⟨s.lam, s.mem, s.lam', s.mem', Quot.mk _ q⟩
  have hrel : GRel X u u' (X.Fu u) (X.Fu u') s.lam s.lam' s'.rep q :=
    liftT_grel_of_mk_eq (Quot.out_eq (Quot.mk (GRel X u u' (X.Fu u) (X.Fu u') s.lam s.lam') q))
  obtain ⟨n, hn, n', hn', hlin⟩ := (liftT_grel_equiv s.lam s.lam').symm hrel
  refine ⟨s', rfl, rfl, ?_, ?_⟩
  · show (⟨s.lam, s.mem, TermDef.mk _ _ _ ⟨s'.frame, s'.rep.2.2.2.2⟩⟩ : Term D u u' (X.Fu u) (Y.what₂ u)) =
      ⟨s.lam, s.mem, TermDef.mk _ _ _ y⟩
    have e1 : TermDef.mk s.lam (lf D (X.Fu u)) (PD D s.lam (lf D (X.Fu u)) u') ⟨s'.frame, s'.rep.2.2.2.2⟩ =
        TermDef.mk s.lam (lf D (X.Fu u)) (PD D s.lam (lf D (X.Fu u)) u') ⟨_, hPD⟩ :=
      Quot.sound (hTR s.lam s.lam' s'.rep q hrel)
    have e2 : TermDef.mk s.lam (lf D (X.Fu u)) (PD D s.lam (lf D (X.Fu u)) u') y =
        TermDef.mk s.lam (lf D (X.Fu u)) (PD D s.lam (lf D (X.Fu u)) u') ⟨_, hPD⟩ :=
      Quot.sound hdc
    exact congrArg (Term.mk s.lam s.mem) (e1.trans e2.symm)
  ·
    set A := Xsp (lf D (X.Fu u')) with hA
    have hs'i : s'.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := s'.rep.2.2.1
    have hlin' : s'.lin = n * (β * s.lin * μ) * n' := hlin
    have hAn' : A.map (n' : (VS D).V →ₗ[D.host.E] (VS D).V) = A := liftT_map_eq (nlam_maps_X hn')
    have hAμ : A.map (μ : (VS D).V →ₗ[D.host.E] (VS D).V) = A := liftT_map_eq hμX
    have hX3 : Xsp s'.frame = ((A.map (s.lin : (VS D).V →ₗ[D.host.E] (VS D).V)).map
        (β : (VS D).V →ₗ[D.host.E] (VS D).V)).map (n : (VS D).V →ₗ[D.host.E] (VS D).V) := by
      show Xsp (mapLF s'.lin (lf D (X.Fu u'))) = _
      rw [liftT_xsp_mapLF _ hs'i, hlin', liftT_map_mul, liftT_map_mul, hAn', liftT_map_mul, liftT_map_mul, hAμ]
    have hX2 : Xsp y.1 = (A.map (s.lin : (VS D).V →ₗ[D.host.E] (VS D).V)).map (β : (VS D).V →ₗ[D.host.E] (VS D).V) := by
      rw [liftT_xsp_eq, ← hP.2.1 D.R.rS, ← liftT_xsp_eq]
      show (Xsp (mapLF s.lin (lf D (X.Fu u')))).map _ = _
      rw [liftT_xsp_mapLF _ hγi]
    refine liftT_iotaCompat hP.2.2.2 hn (by rw [hX3, hX2]) (fun x' hx' => liftT_maps hβΛ hx'.1) ?_
    intro x' hx'
    have hw : s.lin (s.lin⁻¹ x') = x' := s.lin.apply_symm_apply x'
    set w := s.lin⁻¹ x' with hwdef
    have hwΛ : w ∈ s.lam' := by
      have := liftT_mem_gmap (n := s.lin⁻¹) (L := s.lam) (v := x') |>.2 hx'.1
      have hinv : Formalism.HermitianLatticesTheory.gmap s.lin⁻¹ s.lam = s.lam' := by
        rw [← hγΛ, ← gmap_mul', inv_mul_cancel, gmap_one']
      rw [hinv] at this
      exact this
    have hwo : w ∈ orth (VS D) A := by
      rw [mem_orth_iff]
      intro a ha
      have h0 := (mem_orth_iff.1 hx'.2) (s.lin a) (by
        show s.lin a ∈ Xsp (mapLF s.lin (lf D (X.Fu u')))
        rw [liftT_xsp_mapLF _ hγi]
        exact Submodule.mem_map_of_mem ha)
      rw [← hw, isom_app hγi] at h0
      exact h0
    have hn'w : n' w - w ∈ s.lam' ⊓ toO (VS D) A :=
      ⟨Submodule.sub_mem _ (liftT_maps hn'.1.2 hwΛ) hwΛ, hn'.2.2 w hwo⟩
    have hd : μ (n' w) - w ∈ s.lam' ⊓ toO (VS D) A := by
      have e : μ (n' w) - w = μ (n' w - w) + (μ w - w) := by
        rw [map_sub]
        abel
      rw [e]
      exact Submodule.add_mem _ ⟨liftT_maps hμΛ hn'w.1, hμX _ hn'w.2⟩
        ⟨Submodule.sub_mem _ (liftT_maps hμΛ hwΛ) hwΛ, hμo w hwo⟩
    have e : (s'.lin * s.lin⁻¹) x' - n (β x') = n (β (s.lin (μ (n' w) - w))) := by
      rw [map_sub, map_sub, map_sub, hw]
      congr 1
      show s'.lin w = _
      rw [hlin']
      rfl
    rw [e]
    have hγd : s.lin (μ (n' w) - w) ∈ s.lam := by
      rw [← hγΛ]
      exact liftT_mem_gmap.2 hd.1
    refine ⟨liftT_maps hn.1.2 (liftT_maps hβΛ hγd), ?_⟩
    show _ ∈ Xsp s'.frame
    rw [hX3]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hd.2))
end Formalism.L2.SG.Pf.RowForm
