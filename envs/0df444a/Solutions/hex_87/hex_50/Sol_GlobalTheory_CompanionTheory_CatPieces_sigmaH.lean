-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPieces.sigmaH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:28:05.383283+00:00
-- url     : https://prove2.me/submissions/fd52d605-fdb5-44fb-96ac-6a40c20ecf5e

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Theorems.hex_79.hex_e1.Thm_GlobalTheory_CompanionTheory_CatPieces_pullC_glue
import Theorems.hex_86.hex_f0.Thm_GlobalTheory_CompanionTheory_CatPieces_cochain_ext
import Theorems.hex_9e.hex_f9.Thm_GlobalTheory_CompanionTheory_CatPieces_d_glue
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
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory.CompanionTheory.CatPieces
namespace GlobalTheory.CompanionTheory.CatPieces
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {ι : Type t} (c : C → ι) (hc : ∀ {T T' : C}, (T ⟶ T') → c T = c T') (n : ℕ) : Function.Bijective fun (x : H F n) (i : ι) => (Mor.restrict F (ObjectProperty.ι fun T => c T = i)).pull n x := by
  have hz : ∀ (i : ι) (a : Cn F n), d F n a = 0 →
      d _ n ((res F c i).pullC n a) = 0 := fun i a ha => by
    rw [Mor.d_pullC, ha, map_zero]
  have hp : ∀ (i : ι) (a : Cn F n) (ha : d F n a = 0),
      (res F c i).pull n ((cx F).cls a ha) = (cx _).cls ((res F c i).pullC n a) (hz i a ha) :=
    fun i a ha => CrystallineSemistableComparison.P.mapH_cls (res F c i).hom n a ha (hz i a ha)
  constructor
  · intro x y hxy
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (cx F) n).1 x
    obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (cx F) n).1 y
    have hi : ∀ i, (res F c i).pullC n (a - b) ∈ (cx ((ObjectProperty.ι (piece c i)) ⋙ F)).B n := fun i => by
      have h1 := congrFun hxy i
      change (res F c i).pull n _ = (res F c i).pull n _ at h1
      rw [hp i a ha, hp i b hb, (CrystallineSemistableComparison.P.cls_surj _ n).2.2.1] at h1
      rwa [map_sub]
    rw [(CrystallineSemistableComparison.P.cls_surj (cx F) n).2.2.1]
    cases n with
    | zero =>
      have : a - b = 0 := cochain_ext hc fun i => by
        rw [map_zero]; exact hi i
      rw [this]; exact Submodule.zero_mem _
    | succ n =>
      choose h hh using hi
      refine ⟨glue hc h, ?_⟩
      change d F n (glue hc h) = a - b
      rw [d_glue]
      refine cochain_ext hc fun i => ?_
      rw [pullC_glue]
      exact hh i
  · intro y
    choose a ha hy using fun i => (CrystallineSemistableComparison.P.cls_surj (cx ((ObjectProperty.ι (piece c i)) ⋙ F)) n).1 (y i)
    have hg : d F n (glue hc a) = 0 := by
      rw [d_glue]
      have : (fun i => d _ n (a i)) = fun i => (0 : Cn ((ObjectProperty.ι (piece c i)) ⋙ F) (n + 1)) :=
        funext ha
      rw [this]
      exact cochain_ext hc fun i => by rw [pullC_glue, map_zero]
    refine ⟨(cx F).cls _ hg, funext fun i => ?_⟩
    change (res F c i).pull n _ = _
    rw [hp i _ hg, hy i, (CrystallineSemistableComparison.P.cls_surj _ n).2.2.1, pullC_glue, sub_self]
    exact Submodule.zero_mem _
end GlobalTheory.CompanionTheory.CatPieces
