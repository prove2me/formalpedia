-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.exists_dominating_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:33.402193+00:00
-- url     : https://prove2.me/submissions/5a78d960-16db-48fb-b7f9-b55625159caf

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_exists_lift
import Theorems.hex_7f.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_inChart_genPt
import Theorems.hex_16.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_isOpen_chart
import Theorems.hex_0e.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_inChart_pull
import Theorems.hex_f9.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_glue_compat
import Theorems.hex_b4.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_exists_chart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (o : Type) [CommRing o] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (i : Ω →+* Ω'), CoordTie o ξ x → IsCptGen ξ' → (∀ q : X', genPt ξ' ⤳ q) → (∀ (r : o) (p' : Cpt ξ'), i (algebraMap o Ω r) ∈ regAt ξ' p') → (∀ p' : Cpt ξ', ∃ c, InChart ξ' (fun k => i (x k)) c p') → ∃ f : X' ⟶ X, Dominates ξ' ξ f i ∧ ∀ (p' : Cpt ξ') (c : κ) (h : genPt ξ ⤳ f p'.1), InChart ξ x c ⟨f p'.1, h⟩ ↔ InChart ξ' (fun k => i (x k)) c p' := by
  intro X Ω _ ξ o _ _ κ _ x X' Ω' _ ξ' i tie hg' hall ho hcov
  let I := {c : κ // x c ≠ 0}
  have hne : ∀ c : I, i (x c.1) ≠ 0 := fun c => (map_ne_zero i).2 c.2
  choose U hU hUmem using fun c : I => tie.affine c.1 c.2
  let V : I → X'.Opens := fun c =>
    ⟨_, isOpen_chart hall (fun k => i (x k)) c.1⟩
  have hVmem : ∀ (c : I) (q : X'), q ∈ V c ↔ InChart ξ' (fun k => i (x k)) c.1 ⟨q, hall q⟩ :=
    fun c q => Iff.rfl
  have hξV : ∀ c : I, genPt ξ' ∈ V c := fun c =>
    (hVmem c _).2 (inChart_genPt hg' _ c.1 (hne c) (hall _))
  have hξU : ∀ c : I, genPt ξ ∈ U c := fun c =>
    (hUmem c _).2 ⟨specializes_rfl, inChart_genPt tie.gen _ c.1 c.2 specializes_rfl⟩
  choose ζ hζ using fun c : I => exists_lift (V c) ξ' (hξV c)
  choose θ hθ using fun c : I => exists_lift (U c) ξ (hξU c)
  choose g hg using fun c : I => exists_chart_map tie hg' hall ho c.1 c.2 (U c) (hU c) (hUmem c)
    (V c) (fun q hq => (hVmem c q).1 hq) (ζ c) (hζ c) (θ c) (hθ c)
  let G : ∀ c : I, (V c).toScheme ⟶ X := fun c => g c ≫ (U c).ι
  have hdom : ∀ c : I, Dominates (ζ c) ξ (G c) i := fun c => by
    show ζ c ≫ g c ≫ (U c).ι = _
    rw [reassoc_of% (hg c), hθ c]
  have hGU : ∀ (c : I) (w : (V c).toScheme), G c w ∈ U c := fun c w => by
    show (U c).ι (g c w) ∈ U c
    exact (g c w).2
  have hcover : TopologicalSpace.IsOpenCover V := by
    refine top_le_iff.1 fun q _ => TopologicalSpace.Opens.mem_iSup.2 ?_
    obtain ⟨c, hc⟩ := hcov ⟨q, hall q⟩
    have hxc : x c ≠ 0 := fun e => hc.1 (by simp [e])
    exact ⟨⟨c, hxc⟩, (hVmem ⟨c, hxc⟩ q).2 hc⟩
  let 𝒰 := X'.openCoverOfIsOpenCover V hcover
  have hcomp : ∀ c d : I, pullback.fst (𝒰.f c) (𝒰.f d) ≫ G c = pullback.snd (𝒰.f c) (𝒰.f d) ≫ G d :=
    fun c d => glue_compat hg' hall (V c) (V d) (ζ c) (ζ d) (hζ c) (hζ d)
      (fun q hq => (hVmem c q).1 hq) (U c) (hU c) (hUmem c) (G c) (G d) (hGU c)
      (fun w => (hUmem d _).1 (hGU d w)) (hdom c) (hdom d)
  let f : X' ⟶ X := 𝒰.glueMorphisms G hcomp
  have hf : ∀ c : I, (V c).ι ≫ f = G c := fun c => 𝒰.ι_glueMorphisms G hcomp c
  have hfd : Dominates ξ' ξ f i := by
    obtain ⟨c, hc⟩ := hcov ⟨genPt ξ', hall _⟩
    have hxc : x c ≠ 0 := fun e => hc.1 (by simp [e])
    show ξ' ≫ f = _
    rw [← hζ ⟨c, hxc⟩, Category.assoc, hf]
    exact hdom ⟨c, hxc⟩
  refine ⟨f, hfd, fun p' c h => ⟨inChart_pull hfd p' h c, fun hc => ?_⟩⟩
  have hxc : x c ≠ 0 := fun e => hc.1 (by simp [e])
  have hp : p'.1 ∈ V ⟨c, hxc⟩ := hc
  have e : f p'.1 = G ⟨c, hxc⟩ ⟨p'.1, hp⟩ := by
    have := congrArg (fun m : (V ⟨c, hxc⟩).toScheme ⟶ X => m ⟨p'.1, hp⟩) (hf ⟨c, hxc⟩)
    exact this
  have hm : f p'.1 ∈ U ⟨c, hxc⟩ := by
    rw [e]; exact hGU _ _
  obtain ⟨_, hin⟩ := (hUmem ⟨c, hxc⟩ _).1 hm
  exact hin
end GlobalTheory.CompanionTheory.Ar.CoordMap
