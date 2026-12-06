-- Prove2me | solution 1 for GlobalTheory.T.rows_eq_of_stabilizer_conjugate_lattices
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:11:00.402132+00:00
-- url     : https://prove2.me/submissions/41802cfc-6caf-4ba2-8cca-75b64d4a5c7b

import Mathlib
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_2a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLatticesStatement
import Theorems.hex_7b.hex_8d.Thm_GlobalTheory_RowsOrb_Uniq_P_P
import Theorems.hex_4c.hex_90.Thm_GlobalTheory_RowsOrb_Uniq_P_apply
import Theorems.hex_17.hex_6d.Thm_GlobalTheory_RowsOrb_Uniq_P_mem
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_RowsOrb_Uniq_dual_symm
import Theorems.hex_c1.hex_c1.Thm_GlobalTheory_RowsOrb_Uniq_gam_e
import Theorems.hex_db.hex_7c.Thm_GlobalTheory_RowsOrb_Uniq_gam_f
import Theorems.hex_18.hex_5e.Thm_GlobalTheory_RowsOrb_Uniq_gam_inj
import Theorems.hex_bf.hex_89.Thm_GlobalTheory_RowsOrb_Uniq_gam_iso
import Theorems.hex_45.hex_e9.Thm_GlobalTheory_RowsOrb_Uniq_gam_orth
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_RowsOrb_Uniq_hh
import Theorems.hex_da.hex_e3.Thm_GlobalTheory_RowsOrb_Uniq_hnd
import Theorems.hex_fa.hex_61.Thm_GlobalTheory_RowsOrb_Uniq_lmap_char
import Theorems.hex_37.hex_48.Thm_GlobalTheory_RowsOrb_Uniq_map_latSpan
import Theorems.hex_50.hex_3e.Thm_GlobalTheory_RowsOrb_Uniq_pi_mem
import Theorems.hex_31.hex_d1.Thm_GlobalTheory_RowsOrb_zb_coe
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowsOrb.Uniq
theorem GlobalTheory.RowsOrb.rows_eq_of_conj : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word),
    GlobalTheory.TypeAsm.Std D large₂ → ∀ Λ₁ ∈ Y.what₂ u, ∀ Λ₂ ∈ Y.what₂ u, ∀ g : GlobalTheory.RowsOrb.Gz X u,
      g • GlobalTheory.RowsOrb.Lmap X u Λ₁ = GlobalTheory.RowsOrb.Lmap X u Λ₂ → Λ₁ = Λ₂ := by
  intro D large₂ X Y u _ Λ₁ h1 Λ₂ h2 g hg
  obtain ⟨f1, L1, hff1, hd1, hL1, hz1, hΛ1⟩ := Y.split u Λ₁ h1
  obtain ⟨f2, L2, hff2, hd2, hL2, hz2, hΛ2⟩ := Y.split u Λ₂ h2
  simp only [HidaSetting.Fu_e, HidaSetting.flagZVector] at hd1 hL1 hz1 hΛ1 hd2 hL2 hz2 hΛ2
  have hdY := dual_symm hh X.ef
  have hd1' := dual_symm hh hd1
  have hcod : ∀ v, P (VS D).hT X.eX X.fY (pi (VS D).hT X.eX f1 v) ∈ GlobalTheory.RowsOrb.Wb X :=
    fun v a => P_mem X.ee hdY (fun b => (pi_mem X.ee hff1 hd1 hd1' v b).1) a
  have hiso := gam_iso hh X.ee (fun v hv a => (hv a).1) hff1 hd1 hff2 hd2 hcod g.1.1 (fun x y => g.1.2 x y)
  let γ := LinearEquiv.ofInjectiveEndo _ (gam_inj hnd hiso)
  have hγ : ∀ v, γ v = gam (VS D).hT X.eX X.fY f1 f2 (GlobalTheory.RowsOrb.Wb X) hcod g.1.1 v := fun v => rfl
  have hP2 := dual_symm hh hd2
  have hγe : ∀ b, γ (X.eX b) = X.eX b := fun b => by rw [hγ]; exact gam_e hh X.ee hd1 hcod _ b
  have hγf : ∀ b, γ (f1 b) = f2 b := fun b => by rw [hγ]; exact gam_f hh hff1 hd1 hcod _ b
  have hz : γ (X.zu u) = X.zu u := by
    obtain ⟨hm, hgz⟩ := gam_orth hcod g.1.1 (hL1 _ hz1)
    have hPz : P (VS D).hT X.eX X.fY (X.zu u) = X.zu u := by
      rw [P_apply]; simp [(X.zu_orth u _).2]
    have e1 : (⟨P (VS D).hT X.eX X.fY (X.zu u), hm⟩ : GlobalTheory.RowsOrb.Wb X) = GlobalTheory.RowsOrb.zb X u := Subtype.ext hPz
    have hs : (g.1.1 : GlobalTheory.RowsOrb.Wb X ≃ₗ[D.host.E] GlobalTheory.RowsOrb.Wb X) (GlobalTheory.RowsOrb.zb X u) = GlobalTheory.RowsOrb.zb X u := g.2
    rw [hγ, hgz, e1, hs, GlobalTheory.RowsOrb.zb_coe, P_apply]
    simp [(hL2 _ hz2 _).2]
  have hγL : Submodule.map ((γ : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) L1 = L2 := by
    ext v
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨hm, hgl⟩ := gam_orth hcod g.1.1 (hL1 l hl)
      have hin : (⟨_, hm⟩ : GlobalTheory.RowsOrb.Wb X) ∈ GlobalTheory.RowsOrb.Lmap X u Λ₁ :=
        (lmap_char X u Λ₁ _ _ hd1 hL1 hΛ1 _).2 ⟨l, hl, rfl⟩
      have hin2 : g.1.1 ⟨_, hm⟩ ∈ GlobalTheory.RowsOrb.Lmap X u Λ₂ := by
        rw [← hg]; exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨_, hin, rfl⟩
      obtain ⟨l2, hl2, hPl2⟩ := (lmap_char X u Λ₂ _ _ hd2 hL2 hΛ2 _).1 hin2
      rw [hγ, hgl, ← hPl2, P_P hP2, P_apply]
      simpa [(hL2 l2 hl2 _).2] using hl2
    · intro hv
      have hm : P (VS D).hT X.eX X.fY v ∈ GlobalTheory.RowsOrb.Wb X :=
        fun a => P_mem X.ee hdY (fun b => (hL2 v hv b).1) a
      have hin2 : (⟨_, hm⟩ : GlobalTheory.RowsOrb.Wb X) ∈ GlobalTheory.RowsOrb.Lmap X u Λ₂ :=
        (lmap_char X u Λ₂ _ _ hd2 hL2 hΛ2 _).2 ⟨v, hv, rfl⟩
      rw [← hg] at hin2
      obtain ⟨b, hb, hgb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hin2
      obtain ⟨l1, hl1, hPl1⟩ := (lmap_char X u Λ₁ _ _ hd1 hL1 hΛ1 _).1 hb
      refine ⟨l1, hl1, ?_⟩
      obtain ⟨hm1, hgl1⟩ := gam_orth hcod g.1.1 (hL1 l1 hl1)
      have e1 : (⟨_, hm1⟩ : GlobalTheory.RowsOrb.Wb X) = b := Subtype.ext hPl1
      have hgb' : g.1.1 b = ⟨_, hm⟩ := hgb
      rw [hγ, hgl1, e1, hgb']
      show P (VS D).hT X.eX f2 (P (VS D).hT X.eX X.fY v) = v
      rw [P_P hP2, P_apply]
      simp [(hL2 v hv _).2]
  have hstab : γ ∈ stabF D (X.Fu u) := by
    refine ⟨fun x y => hiso x y, fun j => ?_, ?_⟩
    · simp only [Formalism.MainNotions.S.FlagG.Xa, HidaSetting.Fu_e]
      rw [Submodule.map_span, Set.image_image]
      simp only [LinearEquiv.coe_coe, hγe]
    · rw [HidaSetting.flagZVector]; exact hz
  have hmap : Formalism.HermitianLatticesTheory.gmap γ Λ₁ = Λ₂ := by
    unfold Formalism.HermitianLatticesTheory.gmap
    rw [hΛ1, hΛ2, Submodule.map_sup, Submodule.map_sup, map_latSpan, map_latSpan, hγL]
    simp only [hγe, hγf]
  have hR := Y.rowsOK u
  refine (hR.2 Λ₂ (hR.1 Λ₂ h2)).unique ⟨h1, γ, hstab, hmap⟩ ⟨h2, 1, ?_, ?_⟩
  · refine ⟨fun x y => rfl, fun j => ?_, rfl⟩
    simp
  · ext v; simp [Formalism.HermitianLatticesTheory.gmap]
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ → ∀ Λ₁ ∈ Y.what₂ u, ∀ Λ₂ ∈ Y.what₂ u, ∀ g : GlobalTheory.RowsOrb.Gz X u, g • GlobalTheory.RowsOrb.Lmap X u Λ₁ = GlobalTheory.RowsOrb.Lmap X u Λ₂ → Λ₁ = Λ₂ := by
  first | exact @GlobalTheory.RowsOrb.rows_eq_of_conj | exact GlobalTheory.RowsOrb.rows_eq_of_conj | (intros; apply GlobalTheory.RowsOrb.rows_eq_of_conj <;> assumption)
