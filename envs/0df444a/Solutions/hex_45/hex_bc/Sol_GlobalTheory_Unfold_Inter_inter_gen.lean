-- Prove2me | solution 1 for GlobalTheory.Unfold.Inter.inter_gen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:05:31.752363+00:00
-- url     : https://prove2.me/submissions/d80336db-a56a-4015-af45-2fdd379b6a98

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
import Theorems.hex_10.hex_ca.Thm_GlobalTheory_Unfold_Inter_Fix_onM
import Theorems.hex_3b.hex_61.Thm_GlobalTheory_Unfold_Inter_X_le_range
import Theorems.hex_6a.hex_fd.Thm_GlobalTheory_Unfold_Inter_fvec_mem
import Theorems.hex_d9.hex_44.Thm_GlobalTheory_Unfold_Inter_gram_inj
import Theorems.hex_f8.hex_22.Thm_GlobalTheory_Unfold_Inter_half
import Theorems.hex_e3.hex_8b.Thm_GlobalTheory_Unfold_Inter_hsymm
import Theorems.hex_c6.hex_a2.Thm_GlobalTheory_Unfold_Inter_map_M
import Theorems.hex_47.hex_84.Thm_GlobalTheory_Unfold_Inter_mapsTo_twoFlagFramesOrthogonal_of_isometry
import Theorems.hex_67.hex_96.Thm_GlobalTheory_Unfold_Inter_mem_W
import Theorems.hex_79.hex_8b.Thm_GlobalTheory_Unfold_Inter_mem_orth
import Theorems.hex_18.hex_e3.Thm_GlobalTheory_Unfold_Inter_range_le_M
import Theorems.hex_ce.hex_8b.Thm_GlobalTheory_Unfold_Inter_unip_of
import Theorems.hex_9b.hex_f8.Thm_GlobalTheory_Unfold_Inter_zhat_swap
import Theorems.hex_48.hex_1e.Thm_P2M_GlobalTheory_Unfold_Inter_range_le_M__78b95d25fa7e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.Inter
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
lemma isCompl_MW (F : FlagG S r T) (F' : FlagG S r T') (hD : (Zhat F F').det ≠ 0) (hG : Gflag F F' ≠ 0) :
    IsCompl (Msp F F') (Wsp F F') := by
  set Φ := ((pair F).prod (pair F')) ∘ₗ ((comb F).coprod (comb F')) with hΦ
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, c'⟩ hc
    have := gram_inj F F' hD hG c c' (congrArg Prod.fst hc) (congrArg Prod.snd hc)
    rw [this.1, this.2]; rfl
  have hsurj : Function.Surjective Φ := LinearMap.injective_iff_surjective.mp hinj
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨c, rfl⟩ hx
    have : c = 0 := hinj (by rw [map_zero]; exact hx)
    rw [this, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨c, hc⟩ := hsurj (((pair F).prod (pair F')) v)
    refine Submodule.mem_sup.mpr ⟨_, ⟨c, rfl⟩, v - ((comb F).coprod (comb F')) c, ?_, by abel⟩
    rw [Wsp, LinearMap.mem_ker, map_sub, ← hc]
    exact sub_self _
end Gen
end GlobalTheory.Unfold.Inter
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
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Inter
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
theorem solution (F : FlagG S r T) (F' : FlagG S r T') (hD : (Zhat F F').det ≠ 0) (hG : Gflag F F' ≠ 0)
    (s : S.V ≃ₗ[E] S.V) (hi : s ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hs : Stab s F) (hs' : Stab s F') :
    ∃! h, Fix F F' h ∧ Unip F (h⁻¹ * s) ∧ Unip F' (h⁻¹ * s) := by
  have hc := isCompl_MW F F' hD hG
  have hD' : (Zhat F' F).det ≠ 0 := by
    rw [zhat_swap F F', Matrix.det_conjTranspose]; exact star_ne_zero.mpr hD
  have hsW := mapsTo_twoFlagFramesOrthogonal_of_isometry hi (map_M hs hs')
  have hdec : ∀ x, ∃ m ∈ Msp F F', ∃ w ∈ Wsp F F', m + w = x := fun x =>
    Submodule.mem_sup.mp (by rw [hc.sup_eq_top]; trivial)
  have hMW : ∀ w ∈ Wsp F F', ∀ m ∈ Msp F F', S.hT m w = 0 := fun w hw => (mem_W F F' w).mp hw
  have hWM : ∀ w ∈ Wsp F F', ∀ m ∈ Msp F F', S.hT w m = 0 := fun w hw m hm => by
    rw [hsymm, hMW w hw m hm, star_zero]
  have hXM : F.X ≤ Msp F F' := (X_le_range F).trans (range_le_M F F')
  have hXM' : F'.X ≤ Msp F F' := (X_le_range F').trans (range_le_M' F F')
  let h0 : S.V →ₗ[E] S.V :=
    LinearMap.ofIsCompl hc (Msp F F').subtype ((s : S.V →ₗ[E] S.V) ∘ₗ (Wsp F F').subtype)
  have h0M : ∀ m ∈ Msp F F', h0 m = m := fun m hm => LinearMap.ofIsCompl_apply_left hc ⟨m, hm⟩
  have h0W : ∀ w ∈ Wsp F F', h0 w = s w := fun w hw => LinearMap.ofIsCompl_apply_right hc ⟨w, hw⟩
  have hiso : ∀ x y, S.hT (h0 x) (h0 y) = S.hT x y := by
    intro x y
    obtain ⟨m, hm, w, hw, rfl⟩ := hdec x
    obtain ⟨m', hm', w', hw', rfl⟩ := hdec y
    simp only [map_add, LinearMap.add_apply, h0M _ hm, h0M _ hm', h0W _ hw, h0W _ hw', hi w w',
      hMW _ hw' _ hm, hMW _ (hsW _ hw') _ hm, hWM _ hw _ hm', hWM _ (hsW _ hw) _ hm']
  have hinj : Function.Injective h0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine S.nondeg.1 x fun y => ?_
    rw [← hiso, hx]; simp
  let h : S.V ≃ₗ[E] S.V := LinearEquiv.ofInjectiveEndo h0 hinj
  have hh : h ∈ Formalism.HermitianLatticesTheory.isom S.hT := hiso
  refine ⟨h, ⟨⟨hh, fun a => h0M _ (range_le_M F F' (fvec_mem F a)),
    fun a => h0M _ (range_le_M' F F' (fvec_mem F' a))⟩, ?_, ?_⟩, ?_⟩
  · refine unip_of hi hh hs _ _ hc hXM h0M h0W hMW ?_
    rintro _ ⟨⟨c, c'⟩, rfl⟩ ho
    exact half hi hD hs hs' c c' ho
  · refine unip_of hi hh hs' _ _ hc hXM' h0M h0W hMW ?_
    rintro _ ⟨⟨c, c'⟩, rfl⟩ ho
    rw [LinearMap.coprod_apply, add_comm (comb F c)] at ho ⊢
    exact half hi hD' hs' hs c' c ho
  · rintro g ⟨hg, hn, -⟩
    ext x
    obtain ⟨m, hm, w, hw, rfl⟩ := hdec x
    have hgM : ∀ m ∈ Msp F F', g⁻¹ m = m := fun m hm => by
      rw [LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq, hg.onM m hm]
    have h1 : g⁻¹ (s w) ∈ Wsp F F' :=
      mapsTo_twoFlagFramesOrthogonal_of_isometry (inv_mem hg.1) (fun m hm => by rw [hgM m hm]; exact hm) _ (hsW w hw)
    have h2 : g⁻¹ (s w) - w ∈ F.X := hn.2.2 w ((mem_orth _ _).mpr fun u hu => hMW w hw u (hXM hu))
    have h3 : g⁻¹ (s w) - w = 0 := Submodule.disjoint_def.mp hc.disjoint _ (hXM h2) (sub_mem h1 hw)
    rw [sub_eq_zero, LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq] at h3
    show g (m + w) = h0 (m + w)
    rw [map_add, map_add, h0M m hm, h0W w hw, hg.onM m hm, h3]
