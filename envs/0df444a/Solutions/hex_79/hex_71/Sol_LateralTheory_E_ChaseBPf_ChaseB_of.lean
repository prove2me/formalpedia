-- Prove2me | solution 1 for LateralTheory.E.ChaseBPf.ChaseB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T20:44:20.763374+00:00
-- url     : https://prove2.me/submissions/cfaed6fe-724a-4309-9823-33c1279f800a

import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Definitions.hex_00.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_ChaseBPf
import Theorems.hex_d2.hex_ae.Thm_LateralTheory_E_ChaseBPf_pc
import Theorems.hex_bb.hex_46.Thm_LateralTheory_E_ChaseBPf_cover
import Theorems.hex_06.hex_26.Thm_LateralTheory_E_ChaseBPf_lv_sup
import Theorems.hex_65.hex_b6.Thm_LateralTheory_E_ChaseBPf_lm_sup
import Theorems.hex_e0.hex_b3.Thm_LateralTheory_E_ChaseBPf_pL_pm
import Theorems.hex_33.hex_1d.Thm_LateralTheory_E_ChaseBPf_km_pL
import Theorems.hex_55.hex_b4.Thm_LateralTheory_E_ChaseBPf_kv_pm
import Theorems.hex_ea.hex_6b.Thm_LateralTheory_E_ChaseBPf_pL_fst
import Theorems.hex_8c.hex_ff.Thm_LateralTheory_E_ChaseBPf_pL_snd
import Theorems.hex_27.hex_fe.Thm_LateralTheory_E_ChaseBPf_liftR
import Theorems.hex_4e.hex_79.Thm_LateralTheory_E_ChaseBPf_cone3
import Theorems.hex_52.hex_cd.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
import Theorems.hex_6f.hex_cb.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
  LateralTheory.E.StepKPf.ChasePf
open LateralTheory LateralTheory.E LateralTheory.E.ChaseBPf
variable {J : Type} [SmallCategory J]
namespace LateralTheory.E.ChaseBPf
theorem _root_.solution : ChaseB := by
  intro h hmv q J _ _ D c hc j0 X e U V hUV rU rV rW n i k f y hy hyU hyV
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  obtain ⟨δ, hex, hnat⟩ := hmv h (ZMod q) (tw q i)
  have cv : ∀ {l : J} (φ : l ⟶ j0), Set.range (lv D e U φ).ι ∪ Set.range (lv D e V φ).ι = Set.univ :=
    fun φ => cover _ _ (lv_sup D e U V hUV φ)
  have cL : Set.range (lm c e U).ι ∪ Set.range (lm c e V).ι = Set.univ := cover _ _ (lm_sup c e U V hUV)
  have hpm : ∀ {k l : J} (f : k ⟶ j0) (g : l ⟶ k) w, δ _ _ m (pull _ (sch.map (pm D e U V f g)) _ _ w) =
      pull _ (sch.map (D.map g)) _ _ (δ _ _ m w) := fun f g w =>
    hnat _ _ _ _ (cv _) (cv f) _ _ _ (rD_ι D e U f g).symm (rD_ι D e V f g).symm m w
  obtain ⟨w, hw⟩ := ((hex _ _ (cv f) m).2.2 y).1 ⟨hyU, hyV⟩
  have hinf : δ (lm c e U).ι (lm c e V).ι m (pull _ (sch.map (pL c e U V f)) _ _ w) = 0 :=
    (hnat _ _ _ _ cL (cv f) _ _ _ (rL_ι c e U f).symm (rL_ι c e V f).symm m w).trans (by rw [hw]; exact hy)
  obtain ⟨a, b, hab⟩ := ((hex _ _ cL m).2.1 _).1 hinf
  obtain ⟨k1, f1, a1, ha1⟩ := (rU m i).1 a
  obtain ⟨k2, f2, b1, hb1⟩ := (rV m i).1 b
  obtain ⟨l, g, g1, g2, h1, h2⟩ := cone3 f f1 f2
  obtain ⟨a', ha'⟩ := liftR c e U f1 a1 g1 (g ≫ f) h1
  obtain ⟨b', hb'⟩ := liftR c e V f2 b1 g2 (g ≫ f) h2
  set z := pull _ (sch.map (pm D e U V f g)) _ _ w - (pull _ (sch.map (pullback.fst _ _)) _ _ a' -
    pull _ (sch.map (pullback.snd _ _)) _ _ b') with hz_def
  have hz : pull _ (sch.map (pL c e U V (g ≫ f))) _ _ z = 0 := by
    rw [hz_def, map_sub, map_sub, ← pc, pL_pm, ← pc, ← pc, pL_fst, pL_snd, pc, pc, ha', hb', ha1, hb1, hab, sub_self]
  have hδz : δ _ _ m z = pull _ (sch.map (D.map g)) _ _ y := by
    rw [hz_def, map_sub, ((hex _ _ (cv (g ≫ f)) m).2.1 _).2 ⟨a', b', rfl⟩, sub_zero, hpm, hw]
  have hz' : pull _ (sch.map (rL c e (U ⊓ V) (g ≫ f))) _ _ (pull _ (sch.map (kv D e U V (g ≫ f)).hom) _ _ z) = 0 := by
    rw [← pc, ← km_pL, pc, hz, map_zero]
  obtain ⟨l2, g', hg'⟩ := (rW m i).2 l (g ≫ f) _ hz'
  have hzz : pull _ (sch.map (pm D e U V (g ≫ f) g')) _ _ z = 0 := by
    have e0 : pm D e U V (g ≫ f) g' =
        (kv D e U V (g' ≫ g ≫ f)).inv ≫ rD D e (U ⊓ V) (g ≫ f) g' ≫ (kv D e U V (g ≫ f)).hom := by
      rw [← kv_pm, Iso.inv_hom_id_assoc]
    rw [e0, pc, pc, hg', map_zero]
  refine ⟨l2, g' ≫ g, ?_⟩
  have e1 := hpm (g ≫ f) g' z
  rw [hzz, map_zero, hδz, ← pc] at e1
  rw [D.map_comp]
  exact e1.symm
end LateralTheory.E.ChaseBPf
