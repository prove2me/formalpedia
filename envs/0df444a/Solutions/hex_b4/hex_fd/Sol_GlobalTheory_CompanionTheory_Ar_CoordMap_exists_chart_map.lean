-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.exists_chart_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:27.410893+00:00
-- url     : https://prove2.me/submissions/0e3f42f5-c86b-42ca-aadd-7778413f7f41

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_val_eq
import Theorems.hex_ff.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_exists_map_affine
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_mem_regAt_open_iff
import Theorems.hex_e2.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_open_data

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
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
  {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}
variable {o : Type} [CommRing o] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution (tie : CoordTie o ξ x) (hg' : IsCptGen ξ') (hall : ∀ q, genPt ξ' ⤳ q)
    (ho : ∀ (r : o) (p' : Cpt ξ'), i (algebraMap o Ω r) ∈ regAt ξ' p') (c : κ) (hc : x c ≠ 0)
    (U : X.Opens) (hU : IsAffineOpen U) (hmem : ∀ q, q ∈ U ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩)
    (V : X'.Opens) (hV : ∀ q, q ∈ V → InChart ξ' (fun k => i (x k)) c ⟨q, hall q⟩)
    (ζ : Spec (CommRingCat.of Ω') ⟶ V.toScheme) (hζ : ζ ≫ V.ι = ξ')
    (θ : Spec (CommRingCat.of Ω) ⟶ U.toScheme) (hθ : θ ≫ U.ι = ξ) :
    ∃ g : V.toScheme ⟶ U.toScheme, ζ ≫ g = Spec.map (CommRingCat.ofHom i) ≫ θ := by
  have : IsAffine U.toScheme := hU
  obtain ⟨hgV, hallV⟩ := open_data V.ι hζ hg' hall
  refine exists_map_affine θ hgV hallV i fun s q => ?_
  have hreg : (val θ).hom s ∈ Algebra.adjoin o (Set.range fun j => x j / x c) := by
    refine (tie.ring c hc _).2 ?_
    rintro ⟨q, hq⟩ hin
    subst hθ
    have hqU : q ∈ U := (hmem q).2 ⟨hq, hin⟩
    have hu : genPt θ ⤳ (⟨q, hqU⟩ : U.toScheme) := specializes_comp_iff (j := U.ι).1 hq
    exact (mem_regAt_open_iff (j := U.ι) ⟨q, hqU⟩ hu _).1 ⟨_, (val_eq θ ⟨⟨q, hqU⟩, hu⟩ s).symm⟩
  have hadj : ∀ a ∈ Algebra.adjoin o (Set.range fun j => x j / x c), ∀ r : X', r ∈ V →
      i a ∈ regAt ξ' ⟨r, hall r⟩ := by
    intro a ha r hr
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      rw [map_div₀]
      exact (hV r hr).2 j
    | algebraMap s => exact ho s _
    | add a b _ _ iha ihb => rw [map_add]; exact add_mem iha ihb
    | mul a b _ _ iha ihb => rw [map_mul]; exact mul_mem iha ihb
  obtain ⟨w, hw⟩ := q
  subst hζ
  exact (mem_regAt_open_iff (j := V.ι) w hw _).2 (hadj _ hreg _ w.2)
end GlobalTheory.CompanionTheory.Ar.CoordMap
