-- Prove2me | solution 1 for CrystallineSemistableComparison.B.resLe_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:45:46.314323+00:00
-- url     : https://prove2.me/submissions/a3cf3e2f-bad1-4bfe-8065-61384d481018

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_0a.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FResLe
import Theorems.hex_5c.hex_51.Thm_CrystallineSemistableComparison_B_resLe_cls_zero
import Theorems.hex_e8.hex_f9.Thm_CrystallineSemistableComparison_B_resLe_cls_smul
import Theorems.hex_e8.hex_1b.Thm_CrystallineSemistableComparison_B_eq_zero_of_mem_boundaries_zero
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
theorem _root_.solution {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} (φ : Cx.Hom K L (RingHom.id R))
    {M : Type u''} [AddCommGroup M] [Module R M] (ε : M →ₗ[R] K.X 0) (hK : K.ResUpTo 1 ε) (s : R) :
    UpTo s (φ.mapH 0) ↔ InjUpTo s (φ.f 0 ∘ₗ ε) ∧ ExactUpTo s (φ.f 0 ∘ₗ ε) (L.d 0) := by
  obtain ⟨hd, hi, he, -⟩ := hK
  have hLd : ∀ x, L.d 0 (φ.f 0 (ε x)) = 0 := fun x => by rw [φ.comm, hd, map_zero]
  constructor
  · rintro ⟨hI, hS⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h1 : φ.mapH 0 (K.cls (ε x) (hd x)) = 0 := by
        rw [CrystallineSemistableComparison.P.mapH_cls φ 0 _ _ (hLd x)]
        exact resLe_cls_zero L 0 _ _ (by rw [show φ.f 0 (ε x) = 0 from hx]; exact Submodule.zero_mem _)
      have h2 := hI _ h1
      have hs' : K.d 0 (s • ε x) = 0 := by rw [map_smul, hd, smul_zero]
      rw [← resLe_cls_smul K 0 s _ _ hs'] at h2
      have h3 : s • ε x = 0 := eq_zero_of_mem_boundaries_zero _ _ (((CrystallineSemistableComparison.P.cls_surj K 0).2.1 _ hs').1 h2)
      rw [← map_smul] at h3
      have := hi _ h3
      rwa [one_smul] at this
    · obtain ⟨x, hx⟩ := hS (L.cls y hy)
      obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K 0).1 x
      obtain ⟨m, hm⟩ := he a ha
      rw [one_smul] at hm
      refine ⟨m, ?_⟩
      have hy' : L.d 0 (s • y) = 0 := by rw [map_smul, hy, smul_zero]
      have hfa : L.d 0 (φ.f 0 a) = 0 := by rw [φ.comm, ha, map_zero]
      rw [CrystallineSemistableComparison.P.mapH_cls φ 0 a ha hfa, ← resLe_cls_smul L 0 s y hy hy'] at hx
      have := ((CrystallineSemistableComparison.P.cls_surj L 0).2.2.1 _ _ hfa hy').1 hx
      change φ.f 0 (ε m) = s • y
      rw [hm]
      exact sub_eq_zero.1 (eq_zero_of_mem_boundaries_zero _ _ this)
  · rintro ⟨hI, hE⟩
    refine ⟨fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K 0).1 x
      have hfa : L.d 0 (φ.f 0 a) = 0 := by rw [φ.comm, ha, map_zero]
      rw [CrystallineSemistableComparison.P.mapH_cls φ 0 a ha hfa] at hx
      have h0 : φ.f 0 a = 0 := eq_zero_of_mem_boundaries_zero _ _ (((CrystallineSemistableComparison.P.cls_surj L 0).2.1 _ hfa).1 hx)
      obtain ⟨m, hm⟩ := he a ha
      rw [one_smul] at hm
      have h1 : s • m = 0 := hI m (by change φ.f 0 (ε m) = 0; rw [hm, h0])
      have hs' : K.d 0 (s • a) = 0 := by rw [map_smul, ha, smul_zero]
      rw [← resLe_cls_smul K 0 s a ha hs']
      exact resLe_cls_zero K 0 _ hs' (by rw [← hm, ← map_smul, h1, map_zero]; exact Submodule.zero_mem _)
    · obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L 0).1 y
      obtain ⟨m, hm⟩ := hE b hb
      refine ⟨K.cls (ε m) (hd m), ?_⟩
      have hb' : L.d 0 (s • b) = 0 := by rw [map_smul, hb, smul_zero]
      rw [CrystallineSemistableComparison.P.mapH_cls φ 0 _ _ (hLd m), ← resLe_cls_smul L 0 s b hb hb']
      exact ((CrystallineSemistableComparison.P.cls_surj L 0).2.2.1 _ _ _ hb').2 (by
        rw [show φ.f 0 (ε m) = s • b from hm, sub_self]; exact Submodule.zero_mem _)
end CrystallineSemistableComparison.B
