-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.surjS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:44.716268+00:00
-- url     : https://prove2.me/submissions/28c0ae8e-18a5-4fd9-9650-27dfd331316d

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_a3.hex_da.Thm_GlobalTheory_CompanionTheory_OneSurjC_surj
import Theorems.hex_a6.hex_17.Thm_GlobalTheory_CompanionTheory_OneSurjC_colEx
import Theorems.hex_69.hex_1d.Thm_GlobalTheory_CompanionTheory_OneSurjC_sprop
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_4d.hex_45.Thm_CrystallineSemistableComparison_P_dc_row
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
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {A : Sy.{w} R ι} {B : Sy.{w'} R ι} (m : A.Hom B) (a : ℕ) (hA : A.Desc) (hB : B.Desc) (oA : A.One a) (oB : B.One a)
    (σ : ∀ S : Finset ι, S.Nonempty → ((B.K S).H a →ₗ[R] (A.K S).H a))
    (h1 : ∀ S hS x, (m.φ S).mapH a (σ S hS x) = x)
    (h2 : ∀ {S T : Finset ι} (h : S ⊆ T) hS hT x, σ T hT ((B.res h).mapH a x) = (A.res h).mapH a (σ S hS x))
    (n : ℕ) : Function.Surjective ((m.φ ∅).mapH n) := by
  intro b
  have eA := P.dc_row (augR A hA) 1 (fun q => hA q) n
  have eB := P.dc_row (augR B hB) 1 (fun q => hB q) n
  have ht := surj (hm m) a (colEx A oA) (colEx B oB) (sprop m a σ h1 h2) n
  have hc : ∀ c : (A.K ∅).H n, (augR B hB).edge.mapH n ((m.φ ∅).mapH n c) =
      (hm m).tot.mapH n ((augR A hA).edge.mapH n c) := by
    intro c
    obtain ⟨u, hu, rfl⟩ := (P.cls_surj _ n).1 c
    have hm1 : (B.K ∅).d n ((m.φ ∅).f n u) = 0 := by rw [(m.φ ∅).comm, hu, map_zero]
    have he1 : (cc A).dcx.tot.d n ((augR A hA).edge.f n u) = 0 := by rw [(augR A hA).edge.comm, hu, map_zero]
    have he2 : (cc B).dcx.tot.d n ((augR B hB).edge.f n ((m.φ ∅).f n u)) = 0 := by
      rw [(augR B hB).edge.comm, hm1, map_zero]
    have he3 : (cc B).dcx.tot.d n ((hm m).tot.f n ((augR A hA).edge.f n u)) = 0 := by
      rw [(hm m).tot.comm, he1, map_zero]
    have e : (augR B hB).edge.f n ((m.φ ∅).f n u) = (hm m).tot.f n ((augR A hA).edge.f n u) := by
      refine Subtype.ext (funext fun p => funext fun q => ?_)
      change (cc B).dcx.sgl 0 n ((B.term n).aug ((m.φ ∅).f n u)) p q = (hm m).f p q ((cc A).dcx.sgl 0 n ((A.term n).aug u) p q)
      by_cases h : p = 0 ∧ q = n
      · obtain ⟨rfl, rfl⟩ := h
        rw [DCx.sgl_self, DCx.sgl_self]
        funext i
        exact (m.nat (Finset.empty_subset _) _ u).symm
      · rw [DCx.sgl_ne _ _ (by omega), DCx.sgl_ne _ _ (by omega), map_zero]
    rw [P.mapH_cls (m.φ ∅) n u hu hm1, P.mapH_cls _ n _ hm1 he2, P.mapH_cls _ n u hu he1, P.mapH_cls _ n _ he1 he3]
    simp only [e]
  obtain ⟨c₁, hc₁⟩ := ht ((augR B hB).edge.mapH n b)
  obtain ⟨b', hb'⟩ := eA.2 c₁
  rw [one_pow, one_smul] at hb'
  refine ⟨b', ?_⟩
  have h0 : (augR B hB).edge.mapH n ((m.φ ∅).mapH n b' - b) = 0 := by
    rw [map_sub, hc, hb', hc₁, sub_self]
  have h3 := eB.1 _ h0
  rw [one_pow, one_smul] at h3
  exact sub_eq_zero.1 h3
end GlobalTheory.CompanionTheory.OneSurjC
