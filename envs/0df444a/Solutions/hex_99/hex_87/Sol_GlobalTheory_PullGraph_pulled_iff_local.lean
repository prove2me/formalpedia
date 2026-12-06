-- Prove2me | solution 1 for GlobalTheory.PullGraph.pulled_iff_local
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:15:56.649979+00:00
-- url     : https://prove2.me/submissions/04bc74a6-20fe-4bea-9b7d-3ef8e6648c3f

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_fe.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdaptedIsometryOfFixingBothFrames
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_71.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActFrame
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_a9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PulledLocalGraphsEqIffIdentificationsCompatible
import Theorems.hex_e8.hex_a6.Thm_Formalism_L2_SG_Pf_Act_frame_mapLF
import Theorems.hex_d0.hex_13.Thm_Formalism_L2_SG_Pf_gmap_inv_gmap
import Theorems.hex_b4.hex_69.Thm_Formalism_L2_SG_Pf_gmap_mul_sat
import Theorems.hex_86.hex_9f.Thm_GlobalTheory_LocExt_locEquiv_ext
import Theorems.hex_a6.hex_e0.Thm_GlobalTheory_LocExt_locEquiv_img
import Theorems.hex_1c.hex_8e.Thm_GlobalTheory_LocExt_locEquiv_unique
import Theorems.hex_35.hex_62.Thm_GlobalTheory_LocExt_locEquiv_unitary
import Theorems.hex_91.hex_c5.Thm_GlobalTheory_PullGraph_X_iff_of_map
import Theorems.hex_57.hex_17.Thm_GlobalTheory_PullGraph_ext_symm
import Theorems.hex_68.hex_6b.Thm_GlobalTheory_PullGraph_ext_trans
import Theorems.hex_9a.hex_81.Thm_GlobalTheory_PullGraph_main_abs
import Theorems.hex_11.hex_38.Thm_GlobalTheory_PullGraph_nu_X_iff
import Theorems.hex_94.hex_44.Thm_GlobalTheory_PullGraph_nu_of_ext
import Theorems.hex_7d.hex_e8.Thm_GlobalTheory_PullGraph_perp_iff_of_map
import Theorems.hex_f6.hex_63.Thm_GlobalTheory_PullGraph_scaled_iso
import Theorems.hex_5f.hex_8d.Thm_GlobalTheory_StabCnt_adapt_mapLF
import Theorems.hex_d8.hex_67.Thm_GlobalTheory_StabCnt_nrat_conj
import Theorems.hex_55.hex_b6.Thm_GlobalTheory_StabCnt_nrat_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PullGraph
variable {D : D7}
theorem solution (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (Z : LocDat D) (t₀ t : TauC Y u u')
    (n m : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hl : t.lam = t₀.lam) (hl' : t.lam' = t₀.lam')
    (hn : n ∈ NRat (lf D (X.Fu u))) (hm : m ∈ NRat (lf D (X.Fu u'))) (ht : t.lin = n⁻¹ * t₀.lin * m)
    (p : PlF D) (gn : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p) (hgn : Ext p n gn) :
    (∀ a b, Fam (locH Z p) (lattice₂ D Z.M p t₀.lam) (scaled Z p (frame (lf D (X.Fu u)))) (scaled Z p (frame t.frame))
        (gn.symm a) (gn.symm b) ↔
      Fam (locH Z p) (lattice₂ D Z.M p t₀.lam) (scaled Z p (frame (lf D (X.Fu u)))) (scaled Z p (frame t₀.frame)) a b) ↔
    (∀ gβ, Ext p (t.lin * t₀.lin⁻¹) gβ → ∀ x' ∈ lattice₂ D Z.M p t₀.lam, ∀ x ∈ lattice₂ D Z.M p t₀.lam,
      x' ∈ (locH Z p).perp ((locH Z p).X (scaled Z p (frame t₀.frame))) →
      x ∈ (locH Z p).perp ((locH Z p).X (scaled Z p (frame (lf D (X.Fu u))))) →
      (Cong (locH Z p) (lattice₂ D Z.M p t₀.lam) (scaled Z p (frame (lf D (X.Fu u)))) (scaled Z p (frame t₀.frame)) (x - x') ↔
        Cong (locH Z p) (lattice₂ D Z.M p t₀.lam) (scaled Z p (frame (lf D (X.Fu u)))) (scaled Z p (frame t.frame))
          (x - gβ x'))) := by
  have hi0 : t₀.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t₀.rep.2.2.1
  have hi1 : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hβ : t.lin * t₀.lin⁻¹ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT :=
    (Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem hi1 ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem hi0)
  have hβΛ : Formalism.HermitianLatticesTheory.gmap (t.lin * t₀.lin⁻¹) t₀.lam = t₀.lam := by
    have hg0 : Formalism.HermitianLatticesTheory.gmap t₀.lin t₀.lam' = t₀.lam := t₀.rep.2.2.2.1
    have hg1 : Formalism.HermitianLatticesTheory.gmap t.lin t.lam' = t.lam := t.rep.2.2.2.1
    calc Formalism.HermitianLatticesTheory.gmap (t.lin * t₀.lin⁻¹) t₀.lam
        = Formalism.HermitianLatticesTheory.gmap t.lin (Formalism.HermitianLatticesTheory.gmap t₀.lin⁻¹ (Formalism.HermitianLatticesTheory.gmap t₀.lin t₀.lam')) := by
          rw [Formalism.L2.SG.Pf.gmap_mul_sat, hg0]
      _ = t₀.lam := by rw [Formalism.L2.SG.Pf.gmap_inv_gmap, ← hl', hg1, hl]
  have hfr : ∀ a, (t.lin * t₀.lin⁻¹) (frame t₀.frame a) = frame t.frame a := by
    intro a
    show (t.lin * t₀.lin⁻¹) (frame (mapLF t₀.lin (lf D (X.Fu u'))) a) = frame (mapLF t.lin (lf D (X.Fu u'))) a
    rw [Formalism.L2.SG.Pf.Act.frame_mapLF hi0, Formalism.L2.SG.Pf.Act.frame_mapLF hi1]
    show t.lin (t₀.lin.symm (t₀.lin _)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hm0 : n * (t.lin * t₀.lin⁻¹) ∈ NRat t₀.frame := by
    have e : n * (t.lin * t₀.lin⁻¹) = t₀.lin * m * t₀.lin⁻¹ := by rw [ht]; group
    rw [e]
    exact GlobalTheory.StabCnt.nrat_conj (GlobalTheory.StabCnt.adapt_mapLF hi0) hm
  have hgβ : Ext p (t.lin * t₀.lin⁻¹) (GlobalTheory.LocExt.locEquiv p (t.lin * t₀.lin⁻¹)) := GlobalTheory.LocExt.locEquiv_ext p _
  have huβ := GlobalTheory.LocExt.locEquiv_unitary Z p _ hβ
  have hgf : ∀ a, GlobalTheory.LocExt.locEquiv p (t.lin * t₀.lin⁻¹) (scaled Z p (frame t₀.frame) a) =
      scaled Z p (frame t.frame) a := by
    intro a
    simp only [scaled, map_smul, hgβ _, hfr]
  have hXβ := X_iff_of_map (H := locH Z p) hgf
  have hPβ := perp_iff_of_map huβ hXβ
  have hΛ : ∀ v, GlobalTheory.LocExt.locEquiv p (t.lin * t₀.lin⁻¹) v ∈ lattice₂ D Z.M p t₀.lam ↔ v ∈ lattice₂ D Z.M p t₀.lam := by
    have himg := GlobalTheory.LocExt.locEquiv_img Z p (t.lin * t₀.lin⁻¹) t₀.lam
    rw [hβΛ] at himg
    intro v
    constructor
    · intro hv
      rw [← himg] at hv
      obtain ⟨w, hw, e⟩ := Submodule.mem_map.1 hv
      have : w = v := (GlobalTheory.LocExt.locEquiv p (t.lin * t₀.lin⁻¹)).injective e
      rwa [← this]
    · intro hv
      rw [← himg]
      exact Submodule.mem_map_of_mem hv
  have hg0 := ext_trans hgn hgβ
  have hNU0 := nu_of_ext Z p hm0 hg0
  have hNU0' := nu_of_ext Z p (GlobalTheory.StabCnt.nrat_inv hm0) (ext_symm hg0)
  have hnN := nu_of_ext Z p hn hgn
  have hnN' := nu_of_ext Z p (GlobalTheory.StabCnt.nrat_inv hn) (ext_symm hgn)
  have hnX : ∀ z, gn z ∈ (locH Z p).X (scaled Z p (frame t₀.frame)) ↔ z ∈ (locH Z p).X (scaled Z p (frame t.frame)) := by
    intro z
    have e : gn z = ((GlobalTheory.LocExt.locEquiv p (t.lin * t₀.lin⁻¹)).trans gn)
        ((GlobalTheory.LocExt.locEquiv p (t.lin * t₀.lin⁻¹)).symm z) := by simp
    rw [e, nu_X_iff hNU0 hNU0', ← hXβ, LinearEquiv.apply_symm_apply]
  have hmm : ∀ x ∈ (locH Z p).perp ((locH Z p).X (scaled Z p (frame t₀.frame))),
      gn (GlobalTheory.LocExt.locEquiv p (t.lin * t₀.lin⁻¹) x) - x ∈ (locH Z p).X (scaled Z p (frame t₀.frame)) :=
    fun x hx => hNU0.2.2 x hx
  have key := main_abs (GlobalTheory.LocExt.locEquiv p (t.lin * t₀.lin⁻¹)) gn hΛ hXβ hPβ hnX hmm (nu_X_iff hnN hnN') hnN.2.2
    (scaled_iso Z p _) (scaled_iso Z p _)
  constructor
  · intro h gβ hgβ'
    rw [GlobalTheory.LocExt.locEquiv_unique p _ gβ hgβ']
    exact key.1 h
  · intro h
    exact key.2 (h _ hgβ)
