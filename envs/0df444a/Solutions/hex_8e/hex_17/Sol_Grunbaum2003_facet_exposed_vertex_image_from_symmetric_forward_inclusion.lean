-- Prove2me | solution 1 for Grunbaum2003.facet_exposed_vertex_image_from_symmetric_forward_inclusion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-08T03:46:58.909204+00:00
-- url     : https://prove2.me/submissions/46d80df4-2da7-4b8f-9e5d-5e3cdffe8341
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_01.hex_37.Def_Grunbaum2003_IsDPolytope
import Definitions.hex_00.hex_20.Def_Grunbaum2003_PolytopeFace
import Definitions.hex_60.hex_6c.Def_Grunbaum2003_SkeletonFace
import Theorems.hex_2a.hex_b5.Thm_Grunbaum2003_symmetric_upper_interval_and_skeleton_visibility_iff
import Theorems.hex_83.hex_15.Thm_Grunbaum2003_facet_exposed_vertex_visibility_from_vertex_figure_lift
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

set_option autoImplicit false

namespace Grunbaum2003

theorem facet_exposed_vertex_image_from_symmetric_forward_inclusion_sol (d : ℕ) (hd : 3 ≤ d)
    (P Q : Set (Fin d → ℝ)) (hP : IsDPolytope P) (hQ : IsDPolytope Q)
    (hHullP : {x : Fin d → ℝ | IsExposed ℝ P {x}}.Finite ∧
      ∀ E : PolytopeFace P, E.val = convexHull ℝ (E.val ∩ {x : Fin d → ℝ | IsExposed ℝ P {x}}))
    (hHullQ : {x : Fin d → ℝ | IsExposed ℝ Q {x}}.Finite ∧
      ∀ E : PolytopeFace Q, E.val = convexHull ℝ (E.val ∩ {x : Fin d → ℝ | IsExposed ℝ Q {x}}))
    (hCutP :
      (∀ v : Fin d → ℝ, IsExposed ℝ P {v} →
        ∃ (l : StrongDual ℝ (Fin d → ℝ)) (α : ℝ),
          α < l v ∧ (∀ x ∈ P, l x ≤ l v) ∧
          ∀ w : Fin d → ℝ, IsExposed ℝ P {w} → w ≠ v →
            l w < α ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ l (AffineMap.lineMap v w t) = α) ∧
      (∀ (v : Fin d → ℝ) (l : StrongDual ℝ (Fin d → ℝ)) (α : ℝ),
        α < l v →
        (∀ w : Fin d → ℝ, IsExposed ℝ P {w} → w ≠ v → l w < α) →
        ∀ (G : Set (Fin d → ℝ)), IsExposed ℝ P G → v ∈ G →
          affineSpan ℝ (insert v (G ∩ l ⁻¹' {α})) = affineSpan ℝ G ∧
          ((G ∩ l ⁻¹' {α}).Nonempty ↔ G ≠ {v}) ∧
          (G ≠ {v} →
            (G ∩ l ⁻¹' {α}).Nonempty ∧
              Module.finrank ℝ (affineSpan ℝ G).direction =
                Module.finrank ℝ (affineSpan ℝ (G ∩ l ⁻¹' {α})).direction + 1)))
    (hCutQ :
      (∀ v : Fin d → ℝ, IsExposed ℝ Q {v} →
        ∃ (l : StrongDual ℝ (Fin d → ℝ)) (α : ℝ),
          α < l v ∧ (∀ x ∈ Q, l x ≤ l v) ∧
          ∀ w : Fin d → ℝ, IsExposed ℝ Q {w} → w ≠ v →
            l w < α ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ l (AffineMap.lineMap v w t) = α) ∧
      (∀ (v : Fin d → ℝ) (l : StrongDual ℝ (Fin d → ℝ)) (α : ℝ),
        α < l v →
        (∀ w : Fin d → ℝ, IsExposed ℝ Q {w} → w ≠ v → l w < α) →
        ∀ (G : Set (Fin d → ℝ)), IsExposed ℝ Q G → v ∈ G →
          affineSpan ℝ (insert v (G ∩ l ⁻¹' {α})) = affineSpan ℝ G ∧
          ((G ∩ l ⁻¹' {α}).Nonempty ↔ G ≠ {v}) ∧
          (G ≠ {v} →
            (G ∩ l ⁻¹' {α}).Nonempty ∧
              Module.finrank ℝ (affineSpan ℝ G).direction =
                Module.finrank ℝ (affineSpan ℝ (G ∩ l ⁻¹' {α})).direction + 1)))
    (hEdgeIso : ∀ {e f k l : ℕ} {R : Set (Fin e → ℝ)} {S : Set (Fin f → ℝ)},
      ({x : Fin e → ℝ | IsExposed ℝ R {x}}.Finite ∧
        ∀ E : PolytopeFace R,
          E.val = convexHull ℝ (E.val ∩ {x : Fin e → ℝ | IsExposed ℝ R {x}})) →
      ({y : Fin f → ℝ | IsExposed ℝ S {y}}.Finite ∧
        ∀ E : PolytopeFace S,
          E.val = convexHull ℝ (E.val ∩ {y : Fin f → ℝ | IsExposed ℝ S {y}})) →
      ∀ (ψ : SkeletonFace R k ≃o SkeletonFace S l) (T : SkeletonFace R k),
        ((ψ T).val.val.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ (ψ T).val.val).direction = 1) ↔
        (T.val.val.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ T.val.val).direction = 1))
    (hVertFigSkel : ∀ (e : ℕ), 0 < e → ∀ (R : Set (Fin e → ℝ)), IsDPolytope R →
      ({x : Fin e → ℝ | IsExposed ℝ R {x}}.Finite ∧
        ∀ E : PolytopeFace R,
          E.val = convexHull ℝ (E.val ∩ {x : Fin e → ℝ | IsExposed ℝ R {x}})) →
      ((∀ v : Fin e → ℝ, IsExposed ℝ R {v} →
          ∃ (l : StrongDual ℝ (Fin e → ℝ)) (α : ℝ),
            α < l v ∧ (∀ x ∈ R, l x ≤ l v) ∧
            ∀ w : Fin e → ℝ, IsExposed ℝ R {w} → w ≠ v →
              l w < α ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ l (AffineMap.lineMap v w t) = α) ∧
        (∀ (v : Fin e → ℝ) (l : StrongDual ℝ (Fin e → ℝ)) (α : ℝ),
          α < l v →
          (∀ w : Fin e → ℝ, IsExposed ℝ R {w} → w ≠ v → l w < α) →
          ∀ (G : Set (Fin e → ℝ)), IsExposed ℝ R G → v ∈ G →
            affineSpan ℝ (insert v (G ∩ l ⁻¹' {α})) = affineSpan ℝ G ∧
            ((G ∩ l ⁻¹' {α}).Nonempty ↔ G ≠ {v}) ∧
            (G ≠ {v} →
              (G ∩ l ⁻¹' {α}).Nonempty ∧
                Module.finrank ℝ (affineSpan ℝ G).direction =
                  Module.finrank ℝ (affineSpan ℝ (G ∩ l ⁻¹' {α})).direction + 1))) →
      ∀ (v : Fin e → ℝ), IsExposed ℝ R {v} →
        ∃ (l : StrongDual ℝ (Fin e → ℝ)) (α : ℝ)
          (Q₀ : Set (Fin (e - 1) → ℝ))
          (f : (Fin (e - 1) → ℝ) →ᵃ[ℝ] (Fin e → ℝ))
          (Ψ : {G : PolytopeFace R // v ∈ G.val} ≃o PolytopeFace Q₀),
          α < l v ∧
          (∀ w : Fin e → ℝ, IsExposed ℝ R {w} → w ≠ v → l w < α) ∧
          IsDPolytope Q₀ ∧
          Function.Injective f ∧
          f '' Q₀ = R ∩ l ⁻¹' {α} ∧
          (∀ G : {G : PolytopeFace R // v ∈ G.val},
            f '' (Ψ G).val = G.val.val ∩ (R ∩ l ⁻¹' {α}) ∧
            ((Ψ G).val = ∅ ↔ G.val.val = {v}) ∧
            (G.val.val ≠ {v} →
              (Ψ G).val.Nonempty ∧
                Module.finrank ℝ (affineSpan ℝ G.val.val).direction =
                  Module.finrank ℝ (affineSpan ℝ (Ψ G).val).direction + 1)) ∧
          (∀ k : ℕ,
            ∃ Ψ_skel : {S : SkeletonFace R (k + 1) // v ∈ S.val.val} ≃o
                SkeletonFace Q₀ k,
              ∀ S : {S : SkeletonFace R (k + 1) // v ∈ S.val.val},
                (Ψ_skel S).val = Ψ ⟨S.val.val, S.property⟩))
    (vertexSkeletonFace : ∀ {e : ℕ} (R : Set (Fin e → ℝ)) (k : ℕ)
      (x : Fin e → ℝ), IsExposed ℝ R {x} → SkeletonFace R k)
    (hVertexVal : ∀ {e : ℕ} (R : Set (Fin e → ℝ)) (k : ℕ) (x : Fin e → ℝ) (hx : IsExposed ℝ R {x}),
      (vertexSkeletonFace R k x hx).val.val = {x})
    (φ : SkeletonFace P (d - 2) ≃o SkeletonFace Q (d - 2))
    (hEmpty : ∀ S : SkeletonFace P (d - 2), (φ S).val.val = ∅ ↔ S.val.val = ∅)
    (hMapVert : ∀ (x : Fin d → ℝ) (hx : IsExposed ℝ P {x}),
      ∃ (y : Fin d → ℝ) (hy : IsExposed ℝ Q {y}),
        φ (vertexSkeletonFace P (d - 2) x hx) = vertexSkeletonFace Q (d - 2) y hy)
    (F : PolytopeFace P)
    (hFacet : F.val.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ F.val).direction = d - 1)
    (v : Fin d → ℝ) (hv : IsExposed ℝ P {v}) (hvF : v ∈ F.val)
    (v' : Fin d → ℝ) (hv' : IsExposed ℝ Q {v'})
    (hφv : φ (vertexSkeletonFace P (d - 2) v hv) = vertexSkeletonFace Q (d - 2) v' hv')
    (P_v Q_v' : Set (Fin (d - 1) → ℝ))
    (hP_v : IsDPolytope P_v) (hQ_v' : IsDPolytope Q_v')
    (Ψ_P : {G : PolytopeFace P // v ∈ G.val} ≃o PolytopeFace P_v)
    (Ψ_Q : {H : PolytopeFace Q // v' ∈ H.val} ≃o PolytopeFace Q_v')
    (hFacet_v : (Ψ_P ⟨F, hvF⟩).val.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ (Ψ_P ⟨F, hvF⟩).val).direction = d - 2)
    (φ_v : SkeletonFace P_v (d - 3) ≃o SkeletonFace Q_v' (d - 3))
    (hLiftAdj : ∀ G_v' : PolytopeFace Q_v',
      (∀ T₀ : SkeletonFace Q_v' (d - 3),
        T₀.val ≤ G_v' ↔ (φ_v.symm T₀).val ≤ Ψ_P ⟨F, hvF⟩) →
      let G : PolytopeFace Q := (Ψ_Q.symm G_v').val
      v' ∈ G.val ∧
      (∀ (S : SkeletonFace P (d - 2)), v ∈ S.val.val →
        ((φ S).val ≤ G ↔ S.val ≤ F)) ∧
      ((φ (vertexSkeletonFace P (d - 2) v hv)).val ≤ G ↔ v ∈ F.val) ∧
      (∀ (w : Fin d → ℝ) (hw : IsExposed ℝ P {w}) (E : SkeletonFace P (d - 2)),
        (E.val.val.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ E.val.val).direction = 1) →
        v ∈ E.val.val → w ∈ E.val.val →
        ((φ (vertexSkeletonFace P (d - 2) w hw)).val ≤ G ↔ w ∈ F.val)))
    (hPropagate :
      (∀ (u w : Fin d → ℝ) (G_u G_w : PolytopeFace Q),
        (∀ S : SkeletonFace P (d - 2), u ∈ S.val.val → ((φ S).val ≤ G_u ↔ S.val ≤ F)) →
        (∀ S : SkeletonFace P (d - 2), w ∈ S.val.val → ((φ S).val ≤ G_w ↔ S.val ≤ F)) →
        ∀ R : SkeletonFace P (d - 2), u ∈ R.val.val → w ∈ R.val.val →
          (((φ R).val ≤ G_u ↔ (φ R).val ≤ G_w) ∧
            (R.val ≤ F → (φ R).val ≤ G_u ∧ (φ R).val ≤ G_w))) ∧
      (∀ (u w : Fin d → ℝ) (hw : IsExposed ℝ P {w}) (G : PolytopeFace Q),
        (∀ S : SkeletonFace P (d - 2), u ∈ S.val.val → ((φ S).val ≤ G ↔ S.val ≤ F)) →
        ∀ E : SkeletonFace P (d - 2), E.val ≤ F → u ∈ E.val.val → w ∈ E.val.val →
          (φ (vertexSkeletonFace P (d - 2) w hw)).val ≤ G) ∧
      (∀ (G : PolytopeFace Q),
        (∀ (x : Fin d → ℝ) (hx : IsExposed ℝ P {x}),
          x ∈ F.val → (φ (vertexSkeletonFace P (d - 2) x hx)).val ≤ G) →
        (∀ (y : Fin d → ℝ) (hy : IsExposed ℝ Q {y}),
          y ∈ G.val → (φ.symm (vertexSkeletonFace Q (d - 2) y hy)).val ≤ F) →
        ∀ (x : Fin d → ℝ) (hx : IsExposed ℝ P {x}),
          ((φ (vertexSkeletonFace P (d - 2) x hx)).val ≤ G ↔ x ∈ F.val))) :
    ∃ G : PolytopeFace Q,
      ∀ (x : Fin d → ℝ) (hx : IsExposed ℝ P {x}),
        (φ (vertexSkeletonFace P (d - 2) x hx)).val ≤ G ↔ x ∈ F.val := by
  obtain ⟨G, hUpper, hVisFn⟩ :=
    facet_exposed_vertex_visibility_from_vertex_figure_lift d hd
      P Q hP hQ hHullP hHullQ hCutP hCutQ
      (fun hR hS ψ T => hEdgeIso hR hS ψ T)
      hVertFigSkel vertexSkeletonFace hVertexVal φ hEmpty hMapVert
      F hFacet v hv hvF v' hv' hφv P_v Q_v' hP_v hQ_v' Ψ_P Ψ_Q hFacet_v φ_v
      hLiftAdj hPropagate
  have hSymmPkg := symmetric_upper_interval_and_skeleton_visibility_iff
    hHullP hHullQ vertexSkeletonFace hVertexVal φ v hv v' hv' hφv F G hUpper
  have hVis := hVisFn hSymmPkg.1 hSymmPkg.2.1
  exact ⟨G, hSymmPkg.2.2 hVis.1 hVis.2⟩

end Grunbaum2003

open Grunbaum2003 in
theorem solution (d : ℕ) (hd : 3 ≤ d)
    (P Q : Set (Fin d → ℝ)) (hP : IsDPolytope P) (hQ : IsDPolytope Q)
    (hHullP : {x : Fin d → ℝ | IsExposed ℝ P {x}}.Finite ∧
      ∀ E : PolytopeFace P, E.val = convexHull ℝ (E.val ∩ {x : Fin d → ℝ | IsExposed ℝ P {x}}))
    (hHullQ : {x : Fin d → ℝ | IsExposed ℝ Q {x}}.Finite ∧
      ∀ E : PolytopeFace Q, E.val = convexHull ℝ (E.val ∩ {x : Fin d → ℝ | IsExposed ℝ Q {x}}))
    (hCutP :
      (∀ v : Fin d → ℝ, IsExposed ℝ P {v} →
        ∃ (l : StrongDual ℝ (Fin d → ℝ)) (α : ℝ),
          α < l v ∧ (∀ x ∈ P, l x ≤ l v) ∧
          ∀ w : Fin d → ℝ, IsExposed ℝ P {w} → w ≠ v →
            l w < α ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ l (AffineMap.lineMap v w t) = α) ∧
      (∀ (v : Fin d → ℝ) (l : StrongDual ℝ (Fin d → ℝ)) (α : ℝ),
        α < l v →
        (∀ w : Fin d → ℝ, IsExposed ℝ P {w} → w ≠ v → l w < α) →
        ∀ (G : Set (Fin d → ℝ)), IsExposed ℝ P G → v ∈ G →
          affineSpan ℝ (insert v (G ∩ l ⁻¹' {α})) = affineSpan ℝ G ∧
          ((G ∩ l ⁻¹' {α}).Nonempty ↔ G ≠ {v}) ∧
          (G ≠ {v} →
            (G ∩ l ⁻¹' {α}).Nonempty ∧
              Module.finrank ℝ (affineSpan ℝ G).direction =
                Module.finrank ℝ (affineSpan ℝ (G ∩ l ⁻¹' {α})).direction + 1)))
    (hCutQ :
      (∀ v : Fin d → ℝ, IsExposed ℝ Q {v} →
        ∃ (l : StrongDual ℝ (Fin d → ℝ)) (α : ℝ),
          α < l v ∧ (∀ x ∈ Q, l x ≤ l v) ∧
          ∀ w : Fin d → ℝ, IsExposed ℝ Q {w} → w ≠ v →
            l w < α ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ l (AffineMap.lineMap v w t) = α) ∧
      (∀ (v : Fin d → ℝ) (l : StrongDual ℝ (Fin d → ℝ)) (α : ℝ),
        α < l v →
        (∀ w : Fin d → ℝ, IsExposed ℝ Q {w} → w ≠ v → l w < α) →
        ∀ (G : Set (Fin d → ℝ)), IsExposed ℝ Q G → v ∈ G →
          affineSpan ℝ (insert v (G ∩ l ⁻¹' {α})) = affineSpan ℝ G ∧
          ((G ∩ l ⁻¹' {α}).Nonempty ↔ G ≠ {v}) ∧
          (G ≠ {v} →
            (G ∩ l ⁻¹' {α}).Nonempty ∧
              Module.finrank ℝ (affineSpan ℝ G).direction =
                Module.finrank ℝ (affineSpan ℝ (G ∩ l ⁻¹' {α})).direction + 1)))
    (hEdgeIso : ∀ {e f k l : ℕ} {R : Set (Fin e → ℝ)} {S : Set (Fin f → ℝ)},
      ({x : Fin e → ℝ | IsExposed ℝ R {x}}.Finite ∧
        ∀ E : PolytopeFace R,
          E.val = convexHull ℝ (E.val ∩ {x : Fin e → ℝ | IsExposed ℝ R {x}})) →
      ({y : Fin f → ℝ | IsExposed ℝ S {y}}.Finite ∧
        ∀ E : PolytopeFace S,
          E.val = convexHull ℝ (E.val ∩ {y : Fin f → ℝ | IsExposed ℝ S {y}})) →
      ∀ (ψ : SkeletonFace R k ≃o SkeletonFace S l) (T : SkeletonFace R k),
        ((ψ T).val.val.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ (ψ T).val.val).direction = 1) ↔
        (T.val.val.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ T.val.val).direction = 1))
    (hVertFigSkel : ∀ (e : ℕ), 0 < e → ∀ (R : Set (Fin e → ℝ)), IsDPolytope R →
      ({x : Fin e → ℝ | IsExposed ℝ R {x}}.Finite ∧
        ∀ E : PolytopeFace R,
          E.val = convexHull ℝ (E.val ∩ {x : Fin e → ℝ | IsExposed ℝ R {x}})) →
      ((∀ v : Fin e → ℝ, IsExposed ℝ R {v} →
          ∃ (l : StrongDual ℝ (Fin e → ℝ)) (α : ℝ),
            α < l v ∧ (∀ x ∈ R, l x ≤ l v) ∧
            ∀ w : Fin e → ℝ, IsExposed ℝ R {w} → w ≠ v →
              l w < α ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ l (AffineMap.lineMap v w t) = α) ∧
        (∀ (v : Fin e → ℝ) (l : StrongDual ℝ (Fin e → ℝ)) (α : ℝ),
          α < l v →
          (∀ w : Fin e → ℝ, IsExposed ℝ R {w} → w ≠ v → l w < α) →
          ∀ (G : Set (Fin e → ℝ)), IsExposed ℝ R G → v ∈ G →
            affineSpan ℝ (insert v (G ∩ l ⁻¹' {α})) = affineSpan ℝ G ∧
            ((G ∩ l ⁻¹' {α}).Nonempty ↔ G ≠ {v}) ∧
            (G ≠ {v} →
              (G ∩ l ⁻¹' {α}).Nonempty ∧
                Module.finrank ℝ (affineSpan ℝ G).direction =
                  Module.finrank ℝ (affineSpan ℝ (G ∩ l ⁻¹' {α})).direction + 1))) →
      ∀ (v : Fin e → ℝ), IsExposed ℝ R {v} →
        ∃ (l : StrongDual ℝ (Fin e → ℝ)) (α : ℝ)
          (Q₀ : Set (Fin (e - 1) → ℝ))
          (f : (Fin (e - 1) → ℝ) →ᵃ[ℝ] (Fin e → ℝ))
          (Ψ : {G : PolytopeFace R // v ∈ G.val} ≃o PolytopeFace Q₀),
          α < l v ∧
          (∀ w : Fin e → ℝ, IsExposed ℝ R {w} → w ≠ v → l w < α) ∧
          IsDPolytope Q₀ ∧
          Function.Injective f ∧
          f '' Q₀ = R ∩ l ⁻¹' {α} ∧
          (∀ G : {G : PolytopeFace R // v ∈ G.val},
            f '' (Ψ G).val = G.val.val ∩ (R ∩ l ⁻¹' {α}) ∧
            ((Ψ G).val = ∅ ↔ G.val.val = {v}) ∧
            (G.val.val ≠ {v} →
              (Ψ G).val.Nonempty ∧
                Module.finrank ℝ (affineSpan ℝ G.val.val).direction =
                  Module.finrank ℝ (affineSpan ℝ (Ψ G).val).direction + 1)) ∧
          (∀ k : ℕ,
            ∃ Ψ_skel : {S : SkeletonFace R (k + 1) // v ∈ S.val.val} ≃o
                SkeletonFace Q₀ k,
              ∀ S : {S : SkeletonFace R (k + 1) // v ∈ S.val.val},
                (Ψ_skel S).val = Ψ ⟨S.val.val, S.property⟩))
    (vertexSkeletonFace : ∀ {e : ℕ} (R : Set (Fin e → ℝ)) (k : ℕ)
      (x : Fin e → ℝ), IsExposed ℝ R {x} → SkeletonFace R k)
    (hVertexVal : ∀ {e : ℕ} (R : Set (Fin e → ℝ)) (k : ℕ) (x : Fin e → ℝ) (hx : IsExposed ℝ R {x}),
      (vertexSkeletonFace R k x hx).val.val = {x})
    (φ : SkeletonFace P (d - 2) ≃o SkeletonFace Q (d - 2))
    (hEmpty : ∀ S : SkeletonFace P (d - 2), (φ S).val.val = ∅ ↔ S.val.val = ∅)
    (hMapVert : ∀ (x : Fin d → ℝ) (hx : IsExposed ℝ P {x}),
      ∃ (y : Fin d → ℝ) (hy : IsExposed ℝ Q {y}),
        φ (vertexSkeletonFace P (d - 2) x hx) = vertexSkeletonFace Q (d - 2) y hy)
    (F : PolytopeFace P)
    (hFacet : F.val.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ F.val).direction = d - 1)
    (v : Fin d → ℝ) (hv : IsExposed ℝ P {v}) (hvF : v ∈ F.val)
    (v' : Fin d → ℝ) (hv' : IsExposed ℝ Q {v'})
    (hφv : φ (vertexSkeletonFace P (d - 2) v hv) = vertexSkeletonFace Q (d - 2) v' hv')
    (P_v Q_v' : Set (Fin (d - 1) → ℝ))
    (hP_v : IsDPolytope P_v) (hQ_v' : IsDPolytope Q_v')
    (Ψ_P : {G : PolytopeFace P // v ∈ G.val} ≃o PolytopeFace P_v)
    (Ψ_Q : {H : PolytopeFace Q // v' ∈ H.val} ≃o PolytopeFace Q_v')
    (hFacet_v : (Ψ_P ⟨F, hvF⟩).val.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ (Ψ_P ⟨F, hvF⟩).val).direction = d - 2)
    (φ_v : SkeletonFace P_v (d - 3) ≃o SkeletonFace Q_v' (d - 3))
    (hLiftAdj : ∀ G_v' : PolytopeFace Q_v',
      (∀ T₀ : SkeletonFace Q_v' (d - 3),
        T₀.val ≤ G_v' ↔ (φ_v.symm T₀).val ≤ Ψ_P ⟨F, hvF⟩) →
      let G : PolytopeFace Q := (Ψ_Q.symm G_v').val
      v' ∈ G.val ∧
      (∀ (S : SkeletonFace P (d - 2)), v ∈ S.val.val →
        ((φ S).val ≤ G ↔ S.val ≤ F)) ∧
      ((φ (vertexSkeletonFace P (d - 2) v hv)).val ≤ G ↔ v ∈ F.val) ∧
      (∀ (w : Fin d → ℝ) (hw : IsExposed ℝ P {w}) (E : SkeletonFace P (d - 2)),
        (E.val.val.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ E.val.val).direction = 1) →
        v ∈ E.val.val → w ∈ E.val.val →
        ((φ (vertexSkeletonFace P (d - 2) w hw)).val ≤ G ↔ w ∈ F.val)))
    (hPropagate :
      (∀ (u w : Fin d → ℝ) (G_u G_w : PolytopeFace Q),
        (∀ S : SkeletonFace P (d - 2), u ∈ S.val.val → ((φ S).val ≤ G_u ↔ S.val ≤ F)) →
        (∀ S : SkeletonFace P (d - 2), w ∈ S.val.val → ((φ S).val ≤ G_w ↔ S.val ≤ F)) →
        ∀ R : SkeletonFace P (d - 2), u ∈ R.val.val → w ∈ R.val.val →
          (((φ R).val ≤ G_u ↔ (φ R).val ≤ G_w) ∧
            (R.val ≤ F → (φ R).val ≤ G_u ∧ (φ R).val ≤ G_w))) ∧
      (∀ (u w : Fin d → ℝ) (hw : IsExposed ℝ P {w}) (G : PolytopeFace Q),
        (∀ S : SkeletonFace P (d - 2), u ∈ S.val.val → ((φ S).val ≤ G ↔ S.val ≤ F)) →
        ∀ E : SkeletonFace P (d - 2), E.val ≤ F → u ∈ E.val.val → w ∈ E.val.val →
          (φ (vertexSkeletonFace P (d - 2) w hw)).val ≤ G) ∧
      (∀ (G : PolytopeFace Q),
        (∀ (x : Fin d → ℝ) (hx : IsExposed ℝ P {x}),
          x ∈ F.val → (φ (vertexSkeletonFace P (d - 2) x hx)).val ≤ G) →
        (∀ (y : Fin d → ℝ) (hy : IsExposed ℝ Q {y}),
          y ∈ G.val → (φ.symm (vertexSkeletonFace Q (d - 2) y hy)).val ≤ F) →
        ∀ (x : Fin d → ℝ) (hx : IsExposed ℝ P {x}),
          ((φ (vertexSkeletonFace P (d - 2) x hx)).val ≤ G ↔ x ∈ F.val))) :
    ∃ G : PolytopeFace Q,
      ∀ (x : Fin d → ℝ) (hx : IsExposed ℝ P {x}),
        (φ (vertexSkeletonFace P (d - 2) x hx)).val ≤ G ↔ x ∈ F.val :=
  Grunbaum2003.facet_exposed_vertex_image_from_symmetric_forward_inclusion_sol d hd
    P Q hP hQ hHullP hHullQ hCutP hCutQ hEdgeIso hVertFigSkel
    vertexSkeletonFace hVertexVal φ hEmpty hMapVert
    F hFacet v hv hvF v' hv' hφv P_v Q_v' hP_v hQ_v' Ψ_P Ψ_Q hFacet_v φ_v hLiftAdj hPropagate
