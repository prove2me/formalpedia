-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:26.141436+00:00
-- url     : https://prove2.me/submissions/6a07d6cf-cbd5-4dc5-836c-9cb3f6c7a767

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_d2.hex_94.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_add
import Theorems.hex_d3.hex_43.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_sub
import Theorems.hex_c2.hex_7e.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_add
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_sub
import Theorems.hex_48.hex_29.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_D_mem
import Theorems.hex_d5.hex_ce.Thm_GlobalTheory_CompanionTheory_OneSurjC_kill
import Theorems.hex_b5.hex_e4.Thm_GlobalTheory_CompanionTheory_OneSurjC_cut
import Theorems.hex_76.hex_9c.Thm_GlobalTheory_CompanionTheory_OneSurjC_dv_top
import Theorems.hex_bb.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_OneSurjC_DD__ec828d7952d5
import Theorems.hex_e4.hex_87.Thm_GlobalTheory_CompanionTheory_OneSurjC_down
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_CompanionTheory_OneSurjC_up
import Theorems.hex_a2.hex_6d.Thm_GlobalTheory_CompanionTheory_OneSurjC_lift
import Theorems.hex_1d.hex_dd.Thm_GlobalTheory_CompanionTheory_OneSurjC_dh_bd
import Theorems.hex_ad.hex_20.Thm_GlobalTheory_CompanionTheory_OneSurjC_prevB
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {L : DCx.{w'} R} (φ : DCx.Hom K L (RingHom.id R)) (a : ℕ)
    (hK : ∀ s, s ≠ a → ∀ p (y : K.X p s), K.dv p s y = 0 → y ∈ (K.col p).B s)
    (hL : ∀ s, s ≠ a → ∀ p (y : L.X p s), L.dv p s y = 0 → y ∈ (L.col p).B s)
    (S : ∀ p (y : L.X p a), L.dv p a y = 0 → L.dh p a y ∈ (L.col (p + 1)).B a →
      ∃ x : K.X p a, K.dv p a x = 0 ∧ K.dh p a x ∈ (K.col (p + 1)).B a ∧ φ.f p a x - y ∈ (L.col p).B a)
    (n : ℕ) : Function.Surjective (φ.tot.mapH n) := by
  intro c
  obtain ⟨y, hy, rfl⟩ := (P.cls_surj L.tot n).1 c
  have hyD : L.D y.1 = 0 := congrArg Subtype.val hy
  obtain ⟨y', w, t1, t2, t3, t4, t5⟩ := up a (fun s hs => hL s (by omega)) n y.2 hyD (fun p q h => y.2 p q (by omega))
  by_cases hn : n < a
  · have hv : Vn L a y' := fun p q h => t1 p q (by omega)
    obtain ⟨w', u1, u2, u3⟩ := down a (fun s hs => hL s (by omega)) t1 t2 hv
    refine ⟨0, ?_⟩
    rw [map_zero]
    symm
    rw [(P.cls_surj L.tot n).2.1]
    exact prevB y (w + w') (t4.add u1) (by rw [map_add, u3, ← t5]; abel)
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + a := ⟨n - a, by omega⟩
    obtain ⟨x₀, s1, s2, s3⟩ := S p _ (dv_top t2 t3 p) (dh_bd t2 p a)
    obtain ⟨x, x1, x2, x3, x4⟩ := lift (fun s hs => hK s (by omega)) x₀ s1 s2
    let X : K.tot.X (p + a) := ⟨x, x1⟩
    have hX : K.tot.d (p + a) X = 0 := Subtype.ext x2
    have hb : L.tot.d _ (φ.tot.f _ X) = 0 := by rw [φ.tot.comm, hX, map_zero]
    refine ⟨K.tot.cls X hX, ?_⟩
    rw [P.mapH_cls φ.tot _ X hX hb, (P.cls_surj L.tot _).2.2.1]
    obtain ⟨z, hz⟩ : ∃ z, z = (φ.tot.f _ X).1 - y' := ⟨_, rfl⟩
    have hz1 : z ∈ L.T (p + a) := hz ▸ Submodule.sub_mem _ (φ.tot.f _ X).2 t1
    have hzD : L.D z = 0 := by
      rw [hz, map_sub, t2, sub_zero]
      exact congrArg Subtype.val hb
    have hzv : Vn L (a + 1) z := fun p' q h => by
      rw [hz]
      change φ.f p' q (x p' q) - y' p' q = 0
      rw [x3 p' q h, t3 p' q h, map_zero, sub_zero]
    have hzp : z p a = φ.f p a x₀ - y' p a := by
      rw [hz]
      change φ.f p a (x p a) - y' p a = _
      rw [x4]
    obtain ⟨g, g1, g2, g3⟩ := kill p a (z p a) (hzp ▸ s3)
    have hv : Vn L a (z - L.D g) := by
      have e : z - L.D g = (z - L.sgl p a (z p a)) - (L.D g - L.sgl p a (z p a)) := by abel
      rw [e]
      exact (cut rfl hz1 hzv).sub g3
    obtain ⟨w', u1, u2, u3⟩ := down a (fun s hs => hL s (by omega)) (Submodule.sub_mem _ hz1 g1.D_mem)
      (by rw [map_sub, hzD, DD', sub_zero]) hv
    refine prevB _ (g + w' - w) ((g1.add u1).sub t4) ?_
    rw [map_sub, map_add, u3, ← t5]
    change (φ.tot.f _ X).1 - y.1 = _
    have e1 : (φ.tot.f _ X).1 = z + y' := by rw [hz]; abel
    rw [e1]
    abel
end GlobalTheory.CompanionTheory.OneSurjC
