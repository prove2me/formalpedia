-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.exists_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:54.636125+00:00
-- url     : https://prove2.me/submissions/532db441-d534-43bc-a5b4-7dfa7f49b4f2

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_val_eq
import Theorems.hex_26.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_genMap_germ_eq_genMap_germ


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
theorem _root_.solution {ζ : Spec (CommRingCat.of Ω) ⟶ W} (hg : IsCptGen ζ)
    (hall : ∀ q : W, genPt ζ ⤳ q) (a : Ω) (ha : ∀ q : Cpt ζ, a ∈ regAt ζ q) :
    ∃ s, (val ζ).hom s = a := by
  have h : ∀ q : W, ∃ (O : W.Opens) (_ : q ∈ O) (s : Γ(W, O)),
      ∀ (r : Cpt ζ) (hr : r.1 ∈ O), genMap ζ r (W.presheaf.germ O r.1 hr s) = a := by
    intro q
    obtain ⟨g, hgq⟩ := ha ⟨q, hall q⟩
    obtain ⟨O, hO, s, rfl⟩ := W.presheaf.exists_germ_eq g
    refine ⟨O, hO, s, fun r hr => ?_⟩
    rw [← hgq]
    exact genMap_germ_eq_genMap_germ ζ O r ⟨q, hall q⟩ hr hO s
  choose O hO s hs using h
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' W.sheaf O ⊤ (fun i => homOfLE le_top)
    (fun q _ => TopologicalSpace.Opens.mem_iSup.2 ⟨q, hO q⟩) s (fun i j => by
      refine TopCat.Presheaf.section_ext W.sheaf _ _ _ fun r hr => ?_
      apply hg.inj ⟨r, hall r⟩
      have e1 := TopCat.Presheaf.germ_res_apply W.presheaf (TopologicalSpace.Opens.infLELeft (O i) (O j)) r hr (s i)
      have e2 := TopCat.Presheaf.germ_res_apply W.presheaf (TopologicalSpace.Opens.infLERight (O i) (O j)) r hr (s j)
      refine (congrArg (genMap ζ ⟨r, hall r⟩) e1).trans (Eq.trans ?_ (congrArg (genMap ζ ⟨r, hall r⟩) e2).symm)
      rw [hs i ⟨r, hall r⟩, hs j ⟨r, hall r⟩])
  refine ⟨t, ?_⟩
  have hq := hO (genPt ζ)
  refine (val_eq ζ ⟨genPt ζ, specializes_rfl⟩ t).trans (Eq.trans ?_ (hs (genPt ζ) ⟨genPt ζ, specializes_rfl⟩ hq))
  rw [← ht (genPt ζ)]
  exact congrArg (genMap ζ ⟨genPt ζ, specializes_rfl⟩)
    (TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE le_top) (genPt ζ) hq t).symm
end GlobalTheory.CompanionTheory.Ar.CoordMap
