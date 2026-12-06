-- Prove2me | solution 1 for GlobalTheory.T.flagTerm_invariants_const_on_rationalDoubleCoset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:23:14.591656+00:00
-- url     : https://prove2.me/submissions/7cd2d754-0654-49ee-a62d-f54a188a3dc0

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagTermInvariantsConstOnRationalDoubleCoset
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagTermInvariantsConstOnRationalDoubleCosetStatement
import Theorems.hex_df.hex_e4.Thm_Formalism_L2_SG_Closed_TermFun_holds
import Theorems.hex_05.hex_a3.Thm_Formalism_L2_SG_Corank_finrank_VS
import Theorems.hex_44.hex_b3.Thm_Formalism_L2_SG_NGCut_CorankRelation_s0_eq_one_iff_Th_eq_Hp
import Theorems.hex_f2.hex_c9.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_NRat_inv
import Theorems.hex_e2.hex_5d.Thm_GlobalTheory_DcosetCompl_map_eq_of_sub_mem
import Theorems.hex_82.hex_82.Thm_GlobalTheory_DcosetCompl_mem_orth_iff
import Theorems.hex_43.hex_d0.Thm_GlobalTheory_DcosetCompl_orth_anti
import Theorems.hex_fa.hex_4c.Thm_GlobalTheory_DcosetCompl_uue_le
import Theorems.hex_96.hex_38.Thm_GlobalTheory_DcosetCompl_xa_eq_x_of_le
import Theorems.hex_6d.hex_63.Thm_GlobalTheory_DcosetCompl_z_mem_orth
import Theorems.hex_60.hex_f1.Thm_GlobalTheory_HL_CosetConst_Xflag_mapLF
import Theorems.hex_88.hex_71.Thm_GlobalTheory_HL_CosetConst_Xsp_mapLF
import Theorems.hex_0d.hex_b3.Thm_GlobalTheory_HL_CosetConst_atPt_iff
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_HL_CosetConst_frame_mapLF
import Theorems.hex_19.hex_1f.Thm_GlobalTheory_HL_CosetConst_gmap_top
import Theorems.hex_02.hex_64.Thm_GlobalTheory_HL_CosetConst_nlam_top_of_nrat
import Theorems.hex_6c.hex_87.Thm_GlobalTheory_HL_CosetConst_nml_eq
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_HL_CosetConst_pt_eq
import Theorems.hex_0e.hex_b5.Thm_GlobalTheory_HL_CosetConst_relevant_iff
import Theorems.hex_b5.hex_3b.Thm_GlobalTheory_HL_CosetConst_zt_mapLF
import Theorems.hex_7a.hex_f0.Thm_GlobalTheory_SnFam_CvScal_Xsp_le_Xplus
import Theorems.hex_84.hex_aa.Thm_GlobalTheory_SnFam_CvScal_nrat_map
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_SnFam_CvScal_orth_anti
import Theorems.hex_50.hex_7f.Thm_GlobalTheory_SnFam_CvScal_sgRel_iff
import Theorems.hex_41.hex_56.Thm_GlobalTheory_SnFam_CvScal_z_mem_orth
import Theorems.hex_b9.hex_ee.Thm_GlobalTheory_SnFamCoset_conj_mem_NRat
import Theorems.hex_e6.hex_1e.Thm_GlobalTheory_SnFamCoset_frame_mapLF
import Theorems.hex_e9.hex_5f.Thm_GlobalTheory_SpanInfDenominators_le_spanE_inf_toO
import Theorems.hex_5c.hex_49.Thm_P2M_GlobalTheory_HL_CosetConst_mem_orth_iff__af71b0e448cf
import Theorems.hex_f3.hex_ed.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_cellFun_all
import Theorems.hex_47.hex_29.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gFun_all
import Theorems.hex_3e.hex_e1.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_relFun_all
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HL.CosetConst
section D
variable {D : D7}
theorem conj_nlam_top {T : D.host.E} {G : LFlag (VS D) D.R.rS T} {γ m : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hm : m ∈ NRat G) :
    γ * m * γ⁻¹ ∈ NLam (⊤ : Submodule (𝓞 D.host.E) (VS D).V) (mapLF γ G) := by
  obtain ⟨hi, hf, hp⟩ := hm
  have happ : ∀ y, (γ * m * γ⁻¹) (γ y) = γ (m y) := fun y => by
    show γ (m (γ.symm (γ y))) = γ (m y)
    rw [γ.symm_apply_apply]
  refine ⟨⟨(Formalism.HermitianLatticesTheory.isom _).mul_mem ((Formalism.HermitianLatticesTheory.isom _).mul_mem hγ hi) ((Formalism.HermitianLatticesTheory.isom _).inv_mem hγ),
    gmap_top _⟩, ?_, ?_⟩
  · intro j x hx
    rw [Xflag_mapLF hγ] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    have e : (γ * m * γ⁻¹) ((γ : (VS D).V →ₗ[D.host.E] (VS D).V) y) - (γ : (VS D).V →ₗ[D.host.E] (VS D).V) y =
        (γ : (VS D).V →ₗ[D.host.E] (VS D).V) (m y - y) := by
      rw [map_sub]
      exact congrArg (· - _) (happ y)
    rw [e]
    exact Submodule.mem_map_of_mem (hf j y hy)
  · intro x hx
    have hXs := Xsp_mapLF hγ G
    have hy : γ.symm x ∈ orth (VS D) (Xsp G) := by
      rw [mem_orth_iff'] at hx ⊢
      intro w hw
      have h1 := hx (γ w) (by rw [hXs]; exact Submodule.mem_map_of_mem hw)
      have h2 := hγ w (γ.symm x)
      rw [γ.apply_symm_apply] at h2
      rw [← h2]
      exact h1
    have h3 := hp _ hy
    have e : (γ * m * γ⁻¹) x - x = (γ : (VS D).V →ₗ[D.host.E] (VS D).V) (m (γ.symm x) - γ.symm x) := by
      show γ (m (γ.symm x)) - x = γ (m (γ.symm x) - γ.symm x)
      rw [map_sub, γ.apply_symm_apply]
    rw [e, hXs]
    exact Submodule.mem_map_of_mem h3
end D
end GlobalTheory.HL.CosetConst
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HL.CosetConst
section Terms
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem dcrel_of_coset (t₀ t : TauC Y u u') {n m : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NRat (lf D (X.Fu u))) (hm : m ∈ NRat (lf D (X.Fu u'))) (h : t.lin = n⁻¹ * t₀.lin * m) :
    Formalism.L2.SG.TermDef.DCRel (⊤ : Submodule (𝓞 D.host.E) (VS D).V) (lf D (X.Fu u)) t₀.frame t.frame := by
  have h0 : t₀.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t₀.rep.2.2.1
  have h1 : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hn' : n⁻¹ ∈ NRat (lf D (X.Fu u)) := Formalism.L2.SG.NGCut.NormalVectorPairings.NRat_inv _ hn
  refine ⟨n⁻¹, nlam_top_of_nrat hn', t₀.lin * m * t₀.lin⁻¹, conj_nlam_top h0 hm, fun a => ?_, ?_⟩
  · show frame (mapLF t.lin (lf D (X.Fu u'))) a =
      n⁻¹ ((t₀.lin * m * t₀.lin⁻¹) (frame (mapLF t₀.lin (lf D (X.Fu u'))) a))
    rw [frame_mapLF h1, frame_mapLF h0, h]
    show n.symm (t₀.lin (m _)) = n.symm (t₀.lin (m (t₀.lin.symm (t₀.lin _))))
    rw [LinearEquiv.symm_apply_apply]
  · show (mapLF t.lin (lf D (X.Fu u'))).zt =
      n⁻¹ ((t₀.lin * m * t₀.lin⁻¹) (mapLF t₀.lin (lf D (X.Fu u'))).zt)
    rw [zt_mapLF h1, zt_mapLF h0, h]
    show n.symm (t₀.lin (m _)) = n.symm (t₀.lin (m (t₀.lin.symm (t₀.lin _))))
    rw [LinearEquiv.symm_apply_apply]
end Terms
end GlobalTheory.HL.CosetConst
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HL.CosetConst
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem G_eq_frames (t₀ t : TauC Y u u') {n m : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NRat (lf D (X.Fu u))) (hm : m ∈ NRat (lf D (X.Fu u'))) (h : t.lin = n⁻¹ * t₀.lin * m) :
    Gval (lf D (X.Fu u)) t₀.frame = Gval (lf D (X.Fu u)) t.frame :=
  PI.TermAttrConst.UnitaryGroupMassFormula.gFun_all (⊤ : Submodule (𝓞 D.host.E) (VS D).V) (lf D (X.Fu u))
    (fun _ => True) ⟨t₀.frame, trivial⟩ ⟨t.frame, trivial⟩ (dcrel_of_coset t₀ t hn hm h)
end GlobalTheory.HL.CosetConst
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HL.CosetConst
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem cell_iff_frames (t₀ t : TauC Y u u') {n m : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NRat (lf D (X.Fu u))) (hm : m ∈ NRat (lf D (X.Fu u'))) (h : t.lin = n⁻¹ * t₀.lin * m)
    (w : Point D.host.E (D.R.rS + 1)) :
    IsInCell (ZhatOM (ZhatL (lf D (X.Fu u)) t₀.frame)) w ↔ IsInCell (ZhatOM (ZhatL (lf D (X.Fu u)) t.frame)) w :=
  PI.TermAttrConst.UnitaryGroupMassFormula.cellFun_all (⊤ : Submodule (𝓞 D.host.E) (VS D).V) (lf D (X.Fu u))
    (fun _ => True) ⟨t₀.frame, trivial⟩ ⟨t.frame, trivial⟩ (dcrel_of_coset t₀ t hn hm h) w
end GlobalTheory.HL.CosetConst
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HL.CosetConst
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
theorem rel_iff_frames (t₀ t : TauC Y u u') {n m : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NRat (lf D (X.Fu u))) (hm : m ∈ NRat (lf D (X.Fu u'))) (h : t.lin = n⁻¹ * t₀.lin * m) :
    Relevant D.host.F (lf D (X.Fu u)).fl t₀.frame.fl ↔ Relevant D.host.F (lf D (X.Fu u)).fl t.frame.fl :=
  PI.TermAttrConst.UnitaryGroupMassFormula.relFun_all D.host.F (⊤ : Submodule (𝓞 D.host.E) (VS D).V) (lf D (X.Fu u))
    (fun _ => True) ⟨t₀.frame, trivial⟩ ⟨t.frame, trivial⟩ (dcrel_of_coset t₀ t hn hm h)
end GlobalTheory.HL.CosetConst
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SnFam.CvScal
variable {D : D7}
theorem pair_scalar (D : D7) {T T' : D.host.E} (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F : LFlag (VS D) D.R.rS T)
    (F' F'' : LFlag (VS D) D.R.rS T') (_hΛ : Submodule.IsLattice D.host.E Λ) (hF : F.zt = F.fl.z)
    (hF' : F'.zt = F'.fl.z) (hF'' : F''.zt = F''.fl.z) (n) (hn : n ∈ NRat F) (m) (hm : m ∈ NRat F')
    (hfr : ∀ a, frame F'' a = (n * m) (frame F' a)) : IsScalar Λ F F' F'' (n * m) := by
  have hnm : ∀ v, (n * m) v = n (m v) := fun v => rfl
  have he : ∀ a, F''.fl.e a = n (m (F'.fl.e a)) := by
    intro a
    have := hfr (Fin.castSucc a)
    simpa [frame, FlagG.fvec, Fin.snoc_castSucc, hnm] using this
  have hz : F''.fl.z = n (m F'.fl.z) := by
    have := hfr (Fin.last _)
    simpa [frame, FlagG.fvec, Fin.snoc_last, hnm] using this

  have hX'' : Xsp F'' = (Xsp F').map (n : (VS D).V →ₗ[D.host.E] (VS D).V) := by
    have h1 : Xsp F'' = (Xsp F').map ((n : (VS D).V →ₗ[D.host.E] (VS D).V) ∘ₗ (m : (VS D).V →ₗ[D.host.E] (VS D).V)) := by
      show Submodule.span _ _ = Submodule.map _ (Submodule.span _ _)
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2
      funext a
      exact he a
    rw [h1, Submodule.map_comp, nrat_map hm]
  have hsup : (Xsp F ⊔ Xsp F').map (n : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp F ⊔ Xsp F'' := by
    rw [Submodule.map_sup, nrat_map hn, hX'']
  have nX' : ∀ v ∈ Xsp F', n v ∈ Xsp F'' := fun v hv => hX'' ▸ Submodule.mem_map_of_mem hv
  intro y1 hy1 y2 _ y1' hy1' y2'' _ h12 h12' al al'
  rw [sgRel_iff, sgRel_iff, hF, hF', hF'']
  have oy1 : y1 ∈ orth (VS D) (Xsp F) := orth_anti (Xsp_le_Xplus F) hy1.2
  have oy1' : y1' ∈ orth (VS D) (Xsp F') := orth_anti (Xsp_le_Xplus F') hy1'.2
  have A : y2 - n y1 ∈ Xsp F := by
    have := add_mem h12 (hn.2.2 y1 oy1)
    rw [← neg_mem_iff]; convert this using 1; abel
  have B : y2'' - n y1' ∈ Xsp F'' := by
    have := add_mem h12' (nX' _ (hm.2.2 y1' oy1'))
    convert this using 1; rw [hnm, map_sub]; abel
  have C : F.fl.z - n F.fl.z ∈ Xsp F := by
    have := hn.2.2 _ (z_mem_orth F)
    rw [← neg_mem_iff]; convert this using 1; abel
  have Dd : F''.fl.z - n F'.fl.z ∈ Xsp F'' := by
    have := nX' _ (hm.2.2 _ (z_mem_orth F'))
    convert this using 1; rw [hz, map_sub]
  set d1 := y1 - y1' - (al • F.fl.z + al' • F'.fl.z) with hd1
  set d2 := y2 - y2'' - (al • F.fl.z + al' • F''.fl.z) with hd2
  have key : d2 = n d1 + ((y2 - n y1) - (y2'' - n y1') - al • (F.fl.z - n F.fl.z) - al' • (F''.fl.z - n F'.fl.z)) := by
    simp only [hd1, hd2, map_sub, map_add, map_smul, smul_sub]; abel
  have kmem : (y2 - n y1) - (y2'' - n y1') - al • (F.fl.z - n F.fl.z) - al' • (F''.fl.z - n F'.fl.z) ∈ Xsp F ⊔ Xsp F'' :=
    sub_mem (sub_mem (sub_mem (Submodule.mem_sup_left A) (Submodule.mem_sup_right B))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left C))) (Submodule.smul_mem _ _ (Submodule.mem_sup_right Dd))
  rw [key, Submodule.add_mem_iff_left _ kmem, ← hsup]
  constructor
  · intro h; exact Submodule.mem_map_of_mem h
  · rintro ⟨w, hw, hw'⟩
    have : w = d1 := n.injective hw'
    exact this ▸ hw
end GlobalTheory.SnFam.CvScal
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.pair_isScalar_in_unipotentRadical_doubleCoset : ∀ (D : D7) {T T' : D.host.E} (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F : LFlag (VS D) D.R.rS T) (F' F'' : LFlag (VS D) D.R.rS T'), Submodule.IsLattice D.host.E Λ → F.zt = F.fl.z → F'.zt = F'.fl.z → F''.zt = F''.fl.z → ∀ n ∈ NRat F, ∀ m ∈ NRat F', (∀ a, frame F'' a = (n * m) (frame F' a)) → IsScalar Λ F F' F'' (n * m) := by
  first | exact @GlobalTheory.SnFam.CvScal.pair_scalar | exact GlobalTheory.SnFam.CvScal.pair_scalar | (intros; apply GlobalTheory.SnFam.CvScal.pair_scalar <;> assumption)
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DcosetCompl
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
theorem le_spanE_inf (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (U : Submodule E S.V) :
    U ≤ spanE S (Λ ⊓ toO S U) := by
  first
  | exact @_root_.GlobalTheory.SpanInfDenominators.le_spanE_inf_toO
  | exact _root_.GlobalTheory.SpanInfDenominators.le_spanE_inf_toO
  | (apply _root_.GlobalTheory.SpanInfDenominators.le_spanE_inf_toO <;> assumption)
  | (intros; apply _root_.GlobalTheory.SpanInfDenominators.le_spanE_inf_toO <;> assumption)
  | (intros; apply @_root_.GlobalTheory.SpanInfDenominators.le_spanE_inf_toO <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.SpanInfDenominators.le_spanE_inf_toO ..)
end Gen
end GlobalTheory.DcosetCompl
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DcosetCompl
section Main
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
theorem sub_le_uue {T T' : E} (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ)
    (F : LFlag S r T) (F' : LFlag S r T') :
    Xsp F ≤ UUE Λ F F' ∧ Xsp F' ≤ UUE Λ F F' ∧ F.zt ∈ UUE Λ F F' ∧ F'.zt ∈ UUE Λ F F' := by
  have hUU : UU Λ F F' = XLam Λ F ⊔ Submodule.span (𝓞 E) {F.zt} ⊔ XLam Λ F' ⊔ Submodule.span (𝓞 E) {F'.zt} := rfl
  have h1 : XLam Λ F ≤ UU Λ F F' := by
    rw [hUU]; exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  have h2 : XLam Λ F' ≤ UU Λ F F' := by
    rw [hUU]; exact le_sup_right.trans le_sup_left
  have h3 : F.zt ∈ UU Λ F F' := by
    rw [hUU]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have h4 : F'.zt ∈ UU Λ F F' := by
    rw [hUU]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hs1 : spanE S (XLam Λ F) ≤ UUE Λ F F' := Submodule.span_mono (fun x hx => h1 hx)
  have hs2 : spanE S (XLam Λ F') ≤ UUE Λ F F' := Submodule.span_mono (fun x hx => h2 hx)
  have hl1 : Xsp F ≤ spanE S (XLam Λ F) := le_spanE_inf Λ hΛ _
  have hl2 : Xsp F' ≤ spanE S (XLam Λ F') := le_spanE_inf Λ hΛ _
  exact ⟨hl1.trans hs1, hl2.trans hs2, Submodule.subset_span h3, Submodule.subset_span h4⟩
end Main
end GlobalTheory.DcosetCompl
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DcosetCompl
section Main
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
theorem th_eq_hp_gen {T T' : E} (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ)
    (F : LFlag S r T) (F' F'' : LFlag S r T')
    (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hz'' : F''.zt = F''.fl.z)
    (n m : S.V ≃ₗ[E] S.V) (hni : ∀ x y, S.hT (n x) (n y) = S.hT x y)
    (hnX : ∀ x ∈ Xsp F, n x - x ∈ Xsp F) (hnP : ∀ x ∈ orth S (Xsp F), n x - x ∈ Xsp F)
    (hmX : ∀ x ∈ Xsp F', m x - x ∈ Xsp F') (hmP : ∀ x ∈ orth S (Xsp F'), m x - x ∈ Xsp F')
    (hfr : ∀ a, frame F'' a = (n * m) (frame F' a)) :
    Th Λ F F' F'' (n * m) = Hp Λ F F' := by
  obtain ⟨hXU, hX'U, hzU, hz'U⟩ := sub_le_uue Λ hΛ F F'
  rw [hz] at hzU; rw [hz'] at hz'U
  have hcomp : ((n * m : S.V ≃ₗ[E] S.V) : S.V →ₗ[E] S.V) = (n : S.V →ₗ[E] S.V).comp (m : S.V →ₗ[E] S.V) := by
    ext x; rfl
  have he : ∀ i, F''.fl.e i = n (m (F'.fl.e i)) := by
    intro i
    have := hfr (Fin.castSucc i)
    simpa [frame, Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_castSucc] using this
  have hzz : F''.fl.z = n (m F'.fl.z) := by
    have := hfr (Fin.last r)
    simpa [frame, Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_last] using this
  have hmX' : (Xsp F').map (m : S.V →ₗ[E] S.V) = Xsp F' := map_eq_of_sub_mem m _ hmX
  have hnXF : (Xsp F).map (n : S.V →ₗ[E] S.V) = Xsp F := map_eq_of_sub_mem n _ hnX
  have hX'' : Xsp F'' = (Xsp F').map (n : S.V →ₗ[E] S.V) := by
    have h0 : Xsp F'' = (Xsp F').map ((n * m : S.V ≃ₗ[E] S.V) : S.V →ₗ[E] S.V) := by
      show F''.fl.X = F'.fl.X.map _
      unfold Formalism.MainNotions.S.FlagG.X
      rw [Submodule.map_span, ← Set.range_comp]
      have hfun : F''.fl.e = (((n * m : S.V ≃ₗ[E] S.V) : S.V →ₗ[E] S.V) ∘ F'.fl.e) := funext fun i => he i
      rw [hfun]
    rw [h0, hcomp, Submodule.map_comp, hmX']
  have hUle : UUE Λ F F'' ≤ (UUE Λ F F').map (n : S.V →ₗ[E] S.V) := by
    refine uue_le Λ F F'' hz hz'' _ ?_ ?_ ?_ ?_
    · rw [← hnXF]; exact Submodule.map_mono hXU
    · rw [hX'']; exact Submodule.map_mono hX'U
    · have h1 : n F.fl.z ∈ (UUE Λ F F').map (n : S.V →ₗ[E] S.V) := Submodule.mem_map_of_mem hzU
      have h2 : n F.fl.z - F.fl.z ∈ (UUE Λ F F').map (n : S.V →ₗ[E] S.V) := by
        have h3 := hnP _ (z_mem_orth F.fl)
        rw [← hnXF] at h3
        exact Submodule.map_mono hXU h3
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    · rw [hzz]
      apply Submodule.mem_map_of_mem
      have hm1 : m F'.fl.z - F'.fl.z ∈ UUE Λ F F' := hX'U (hmP _ (z_mem_orth F'.fl))
      have := Submodule.add_mem _ hm1 hz'U
      simpa using this
  apply le_antisymm
  · rw [Th, Submodule.map_le_iff_le_comap]
    rintro ⟨a, b⟩ hp
    exact hp.1.1.1
  · intro x hx
    have hxP : x ∈ orth S (Xsp F) := orth_anti hXU hx
    have hxP' : x ∈ orth S (Xsp F') := orth_anti hX'U hx
    refine ⟨(x, n x), ⟨⟨⟨hx, ?_⟩, ?_⟩, ?_⟩, rfl⟩
    · show n x ∈ orth S (UUE Λ F F'')
      rw [mem_orth_iff]
      intro w hw
      obtain ⟨w0, hw0, rfl⟩ := hUle hw
      show S.hT (n w0) (n x) = 0
      rw [hni]
      exact (mem_orth_iff _ _).1 hx w0 hw0
    · show x - n x ∈ Xsp F
      have := neg_mem (hnP x hxP)
      simpa using this
    · show n (m x) - n x ∈ Xsp F''
      rw [hX'']
      refine ⟨m x - x, hmP x hxP', ?_⟩
      simp [map_sub]
end Main
end GlobalTheory.DcosetCompl
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DcosetCompl
theorem th_eq_hp : ∀ (D : D7) {T T' : D.host.E} (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F : LFlag (VS D) D.R.rS T) (F' F'' : LFlag (VS D) D.R.rS T'), Submodule.IsLattice D.host.E Λ → F.zt = F.fl.z → F'.zt = F'.fl.z → F''.zt = F''.fl.z → ∀ n ∈ NRat F, ∀ m ∈ NRat F', (∀ a, frame F'' a = (n * m) (frame F' a)) → Th Λ F F' F'' (n * m) = Hp Λ F F' := by
  intro D T T' Λ F F' F'' hΛ hz hz' hz'' n hn m hm hfr
  have hnX : ∀ x ∈ Xsp F, n x - x ∈ Xsp F := by
    intro x hx
    have h := hn.2.1 D.R.rS x (by
      show x ∈ F.fl.Xa (D.R.rS + 1)
      rw [xa_eq_x_of_le F.fl (Nat.le_succ _)]; exact hx)
    change n x - x ∈ F.fl.Xa D.R.rS at h
    rwa [xa_eq_x_of_le F.fl (le_refl _)] at h
  have hmX : ∀ x ∈ Xsp F', m x - x ∈ Xsp F' := by
    intro x hx
    have h := hm.2.1 D.R.rS x (by
      show x ∈ F'.fl.Xa (D.R.rS + 1)
      rw [xa_eq_x_of_le F'.fl (Nat.le_succ _)]; exact hx)
    change m x - x ∈ F'.fl.Xa D.R.rS at h
    rwa [xa_eq_x_of_le F'.fl (le_refl _)] at h
  exact th_eq_hp_gen Λ hΛ F F' F'' hz hz' hz'' n m (fun x y => hn.1 x y) hnX hn.2.2 hmX hm.2.2 hfr
end GlobalTheory.DcosetCompl
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.theta_cocycle_product_of_rational_unipotents : ∀ (D : D7) {T T' : D.host.E} (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F : LFlag (VS D) D.R.rS T) (F' F'' : LFlag (VS D) D.R.rS T'), Submodule.IsLattice D.host.E Λ → F.zt = F.fl.z → F'.zt = F'.fl.z → F''.zt = F''.fl.z → ∀ n ∈ NRat F, ∀ m ∈ NRat F', (∀ a, frame F'' a = (n * m) (frame F' a)) → Th Λ F F' F'' (n * m) = Hp Λ F F' := by
  first | exact @GlobalTheory.DcosetCompl.th_eq_hp | exact GlobalTheory.DcosetCompl.th_eq_hp | (intros; apply GlobalTheory.DcosetCompl.th_eq_hp <;> assumption)
end
section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
namespace GlobalTheory.SnFamCoset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem scalar_of_same_coset : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    ∀ t t' : TauC Y u u', t.G ≠ 0 → (Y.tO u u').rowOf t = (Y.tO u u').rowOf t' →
      nmlOf Y u u' t = nmlOf Y u u' t' → (Y.tO u u').s0 t t' = 1 ∧ (Y.tO u u').scal t t' := by
  intro D X Y u u' t t' hG hr hn
  have hlam : t.lam = t'.lam := congrArg (fun r => (r.1 : Submodule (𝓞 D.host.E) (VS D).V)) hr
  have hlam' : t.lam' = t'.lam' := congrArg (fun r => (r.2.1 : Submodule (𝓞 D.host.E) (VS D).V)) hr
  have hdim := Formalism.L2.SG.Corank.finrank_VS D
  have hrow := (Y.rowsOK u).1 t.lam t.mem
  have hlat : Submodule.IsLattice D.host.E t.lam := hrow.2.1.1
  have hLF : IsLift t.lam (lf D (X.Fu u)) := hrow.2.1.2.2.1
  have hLt : IsLift t.lam t.frame := t.rep.2.2.2.2.1
  have hLt' : IsLift t'.lam t'.frame := t'.rep.2.2.2.2.1
  have hGv : Gval (lf D (X.Fu u)) t.frame ≠ 0 := by
    rw [← Formalism.L2.SG.Pf.SatGram.gterm_G Y t]; exact hG
  have hone : ∀ {T : D.host.E} (F : LFlag (VS D) D.R.rS T), (1 : (VS D).V ≃ₗ[D.host.E] (VS D).V) ∈ NRat F :=
    fun F => ⟨(Formalism.HermitianLatticesTheory.isom _).one_mem, fun j x _ => by simp, fun x _ => by simp⟩
  have hmem : t'.lin ∈ nmlOf Y u u' t := by
    rw [hn]; exact ⟨1, hone _, 1, hone _, by simp⟩
  obtain ⟨n, hn1, n', hn2, heq⟩ := hmem
  have hm : t.lin * n' * t.lin⁻¹ ∈ NRat t.frame := conj_mem_NRat t.lin t.rep.2.2.1 _ n' hn2
  have hβ : t'.lin * t.lin⁻¹ = n * (t.lin * n' * t.lin⁻¹) := by rw [heq]; group
  have hfr : ∀ a, frame t'.frame a = (n * (t.lin * n' * t.lin⁻¹)) (frame t.frame a) := by
    intro a
    unfold GTerm.frame
    rw [frame_mapLF t'.lin t'.rep.2.2.1, frame_mapLF t.lin t.rep.2.2.1, ← hβ]
    show t'.lin _ = t'.lin (t.lin.symm (t.lin _))
    simp
  have hTh := GlobalTheory.T.theta_cocycle_product_of_rational_unipotents D t.lam (lf D (X.Fu u)) t.frame t'.frame hlat rfl hLt.2 hLt'.2 n hn1 _ hm hfr
  have hsc := GlobalTheory.T.pair_isScalar_in_unipotentRadical_doubleCoset D t.lam (lf D (X.Fu u)) t.frame t'.frame hlat rfl hLt.2 hLt'.2 n hn1 _ hm hfr
  rw [← hβ] at hTh hsc
  have hs0 : Lat.s0 t.lam (lf D (X.Fu u)) t.frame t'.frame (t'.lin * t.lin⁻¹) D.R.k = 1 :=
    (Formalism.L2.SG.NGCut.CorankRelation.s0_eq_one_iff_Th_eq_Hp D.R.k hdim t.lam hlat _ t.frame t'.frame _ hLF hLt hGv).2 hTh
  refine ⟨?_, ?_⟩
  · show s0T t t' = 1
    unfold s0T
    rw [if_pos ⟨hlam, hlam'⟩]
    exact hs0
  · show scalT t t'
    exact ⟨⟨hlam, hlam'⟩, hs0, hsc⟩
end GlobalTheory.SnFamCoset
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.same_row_same_coset_scalar_corank_one : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ t t' : TauC Y u u', t.G ≠ 0 → (Y.tO u u').rowOf t = (Y.tO u u').rowOf t' → nmlOf Y u u' t = nmlOf Y u u' t' → (Y.tO u u').s0 t t' = 1 ∧ (Y.tO u u').scal t t' := by
  first | exact @GlobalTheory.SnFamCoset.scalar_of_same_coset | exact GlobalTheory.SnFamCoset.scalar_of_same_coset | (intros; apply GlobalTheory.SnFamCoset.scalar_of_same_coset <;> assumption)
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
theorem GlobalTheory.HL.CosetConst.coset_const : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    Formalism.MainNotions.S.Cnt.Stand D u u' →
    ∀ (t₀ t : TauC Y u u') (n m : ((VS D).V ≃ₗ[D.host.E] (VS D).V)), t₀.relevant → t₀.G ≠ 0 →
      n ∈ NRat (lf D (X.Fu u)) ∧ m ∈ NRat (lf D (X.Fu u')) ∧ t.lin = n⁻¹ * t₀.lin * m →
      t.relevant ∧ t.G = t₀.G ∧ Formalism.L2.SG.PairVal.ptOf t.toTerm = Formalism.L2.SG.PairVal.ptOf t₀.toTerm ∧
        nmlOf Y u u' t = nmlOf Y u u' t₀ ∧
        ((Y.tO u u').rowOf t = (Y.tO u u').rowOf t₀ → (Y.tO u u').s0 t₀ t = 1 ∧ (Y.tO u u').scal t₀ t) := by
  intro D X Y u u' _ t₀ t n m hrel hG hnm
  obtain ⟨hn, hm, h⟩ := hnm
  have eG := GlobalTheory.HL.CosetConst.G_eq_frames t₀ t hn hm h
  have hrl : t.relevant ↔ t₀.relevant := by
    rw [GlobalTheory.HL.CosetConst.relevant_iff, GlobalTheory.HL.CosetConst.relevant_iff]
    exact (GlobalTheory.HL.CosetConst.rel_iff_frames t₀ t hn hm h).symm
  have hat : ∀ w, t.toTerm.atPt w ↔ t₀.toTerm.atPt w := fun w => by
    rw [GlobalTheory.HL.CosetConst.atPt_iff, GlobalTheory.HL.CosetConst.atPt_iff, eG,
      GlobalTheory.HL.CosetConst.cell_iff_frames t₀ t hn hm h w]
  have hnml := GlobalTheory.HL.CosetConst.nml_eq t₀ t hn hm h
  refine ⟨hrl.2 hrel, ?_, GlobalTheory.HL.CosetConst.pt_eq t₀ t hrl hat, hnml,
    fun hr => GlobalTheory.T.same_row_same_coset_scalar_corank_one D X Y u u' t₀ t hG hr.symm hnml.symm⟩
  rw [Formalism.L2.SG.Pf.SatGram.gterm_G (X := X) (Y := Y) (t := t),
    Formalism.L2.SG.Pf.SatGram.gterm_G (X := X) (Y := Y) (t := t₀), eG]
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Formalism.MainNotions.S.Cnt.Stand D u u' → ∀ (t₀ t : TauC Y u u') (n m : ((VS D).V ≃ₗ[D.host.E] (VS D).V)), t₀.relevant → t₀.G ≠ 0 → n ∈ NRat (lf D (X.Fu u)) ∧ m ∈ NRat (lf D (X.Fu u')) ∧ t.lin = n⁻¹ * t₀.lin * m → t.relevant ∧ t.G = t₀.G ∧ Formalism.L2.SG.PairVal.ptOf t.toTerm = Formalism.L2.SG.PairVal.ptOf t₀.toTerm ∧ nmlOf Y u u' t = nmlOf Y u u' t₀ ∧ ((Y.tO u u').rowOf t = (Y.tO u u').rowOf t₀ → (Y.tO u u').s0 t₀ t = 1 ∧ (Y.tO u u').scal t₀ t) := by
  first | exact @GlobalTheory.HL.CosetConst.coset_const | exact GlobalTheory.HL.CosetConst.coset_const | (intros; apply GlobalTheory.HL.CosetConst.coset_const <;> assumption)
