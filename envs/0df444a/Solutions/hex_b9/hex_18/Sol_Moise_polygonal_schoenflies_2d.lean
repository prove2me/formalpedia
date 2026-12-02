-- Prove2me | solution 1 for Moise.polygonal_schoenflies_2d
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T09:53:44.239245+00:00
-- url     : https://prove2.me/submissions/23846eec-cdd2-455f-9f46-0905daa77bac

import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsor



import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Order.Fin.Finset
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Gauge
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Int.Parity

/- Portions are from DifferentialGeometry, fixed at revision
   https://github.com/qinz1yang/differential-geometry/tree/7a48598d35109aa99d1cc678e2724c213cdf4ff3
   The two ear-move statements are adapted to retain ambient finite PL witnesses.
   Selected finite-complex and cycle lemmas are also adapted.
   The bundle flattens module headers and delimits each group of declarations.

DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

The files under DifferentialGeometry/External/Schoenflies derive from
https://github.com/alonamaloh/schoenflies-lean
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under the Apache License 2.0.
See that directory's LICENSE, MODIFICATIONS.md and provenance records.

The selected source under DifferentialGeometry/External/TauCeti derives from
https://github.com/TauCetiProject/TauCeti
revision 3358033ba2fd35f321356dceaf2372a0fd6c0bfd.
Copyright (c) 2026 Joseph Tooby-Smith and The Tau Ceti contributors.
Authors include Joseph Tooby-Smith, Codex and The Tau Ceti contributors,
as recorded in the preserved original source headers.
Released under the Apache License 2.0.
See that directory's LICENSE, SOURCE_MAP.json and MODIFICATIONS.md.
Native Sard, Morse, embedding and extension modules consume this external API.

The source under DifferentialGeometry/External/CanonicalTopology is restored
from the canonical-topology/Poincare project by Ayush Khaitan and its
contributors. See its pinned source archives, SOURCE_MAP.json, LICENSE
and MODIFICATIONS.md for exact revisions and declaration-level adaptations.
The derivative homotopy includes adapted source from plby/HopfProblem,
Solution.lean at 9ac8a456b526527837d7082ff775213ca8bc9809, lines 62156–62228,
under Apache-2.0; the nested attribution and license are preserved.


and Kai Lam, as recorded in the original source and nested provenance.
Released under the Apache License 2.0. See its LICENSE and MODIFICATIONS.md.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices



          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents


      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

/- Source module: solution -/
section
namespace Moise

def EuclideanComplex.toGeometryComplex {n : ℕ} (K : EuclideanComplex n) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)) where
  faces := Simplex.vertices '' K.simplices
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := hs
    refine ⟨σ.nonempty, ?_⟩
    intro t hsub ht
    let embed : t ↪ σ.vertices :=
      ⟨fun x => ⟨x.1, hsub x.2⟩, fun x y h => Subtype.ext (congrArg (fun z : σ.vertices => z.val) h)⟩
    let τ : Simplex n := ⟨t, ht, σ.affineIndep.comp_embedding embed⟩
    exact ⟨τ, K.face_closed hσ hsub, rfl⟩
  indep := by
    rintro _ ⟨σ, _, rfl⟩
    exact σ.affineIndep
  inter_subset_convexHull := by
    classical
    rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩ x hx
    obtain ⟨ρ, _, hρσ, hρτ, hρ⟩ := K.inter_face hσ hτ ⟨x, hx⟩
    have hvertices : (ρ.vertices : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (σ.vertices : Set (EuclideanSpace ℝ (Fin n))) ∩ τ.vertices :=
      fun _ hy => ⟨hρσ hy, hρτ hy⟩
    have hxρ : x ∈ ρ.carrier := by rw [hρ]; exact hx
    exact convexHull_mono hvertices hxρ

theorem EuclideanComplex.toGeometryComplex_space {n : ℕ} (K : EuclideanComplex n) :
    K.toGeometryComplex.space = K.polyhedron := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  change (∃ s ∈ Simplex.vertices '' K.simplices,
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) ↔ _
  simp [EuclideanComplex.polyhedron, Simplex.carrier]

theorem EuclideanComplex.toGeometryComplex_finite {n : ℕ} {K : EuclideanComplex n}
    (hfin : K.IsFinite) : K.toGeometryComplex.faces.Finite :=
  hfin.image Simplex.vertices

theorem EuclideanComplex.toGeometryComplex_card {n : ℕ} {K : EuclideanComplex n}
    (hdim : ∀ σ ∈ K.simplices, σ.dim ≤ 1) {s : Finset (EuclideanSpace ℝ (Fin n))}
    (hs : s ∈ K.toGeometryComplex.faces) : s.card ≤ 2 := by
  obtain ⟨σ, hσ, rfl⟩ := hs
  have h := hdim σ hσ
  unfold Simplex.dim at h
  omega

private theorem Simplex.vertices_injective {n : ℕ} :
    Function.Injective (Simplex.vertices : Simplex n → Finset (EuclideanSpace ℝ (Fin n))) := by
  rintro ⟨s, hs₁, hs₂⟩ ⟨t, ht₁, ht₂⟩ h
  change s = t at h
  subst t
  rfl

set_option maxHeartbeats 1000000 in
private def EuclideanComplex.ofGeometryComplex {n : ℕ}
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hloc : LocallyFinite (fun s : L.faces => convexHull ℝ (↑s.val : Set (EuclideanSpace ℝ (Fin n))))) :
    EuclideanComplex n where
  simplices := {σ | σ.vertices ∈ L.faces}
  locallyFinite := by
    let toFace (σ : {σ : Simplex n // σ.vertices ∈ L.faces}) : L.faces :=
      ⟨σ.val.vertices, σ.property⟩
    have hinj : Function.Injective toFace := by
      intro x y hxy
      apply Subtype.ext
      exact Simplex.vertices_injective (congrArg (fun s : L.faces => s.val) hxy)
    change LocallyFinite (fun s : {σ : Simplex n // σ.vertices ∈ L.faces} =>
      convexHull ℝ (↑s.val.vertices : Set (EuclideanSpace ℝ (Fin n))))
    exact hloc.comp_injective hinj
  face_closed := by
    intro σ τ hσ hτ
    exact L.down_closed hσ hτ τ.nonempty
  inter_face := by
    classical
    intro σ τ hσ hτ hne
    have hset := L.convexHull_inter_convexHull hσ hτ
    have hne' : (convexHull ℝ (↑(σ.vertices ∩ τ.vertices) : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
      rw [Finset.coe_inter, ← hset]
      exact hne
    have hneVerts : (σ.vertices ∩ τ.vertices).Nonempty := by
      simpa only [Finset.coe_nonempty] using (convexHull_nonempty_iff.mp hne')
    have hface := L.down_closed hσ Finset.inter_subset_left hneVerts
    let ρ : Simplex n := ⟨σ.vertices ∩ τ.vertices, hneVerts, L.indep hface⟩
    refine ⟨ρ, hface, Finset.inter_subset_left, Finset.inter_subset_right, ?_⟩
    change convexHull ℝ (↑(σ.vertices ∩ τ.vertices) : Set (EuclideanSpace ℝ (Fin n))) = _
    rw [Finset.coe_inter, ← hset]
    rfl

private theorem EuclideanComplex.ofGeometryComplex_polyhedron {n : ℕ}
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hloc : LocallyFinite (fun s : L.faces => convexHull ℝ (↑s.val : Set (EuclideanSpace ℝ (Fin n))))) :
    (EuclideanComplex.ofGeometryComplex L hloc).polyhedron = L.space := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  simp only [EuclideanComplex.polyhedron, Set.mem_iUnion, exists_prop]
  change (∃ σ : Simplex n, σ.vertices ∈ L.faces ∧
    x ∈ convexHull ℝ (σ.vertices : Set _)) ↔ _
  constructor
  · rintro ⟨σ, hσ, hx⟩
    exact ⟨σ.vertices, hσ, hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨⟨s, L.nonempty_of_mem_faces hs, L.indep hs⟩, hs, hx⟩

private theorem lift_ambient_triangulation
    (L₁ L₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL₁ : L₁.space = Set.univ) (hL₂ : L₂.space = Set.univ)
    (hloc₁ : LocallyFinite (fun s : L₁.faces =>
      convexHull ℝ (↑s.val : Set (EuclideanSpace ℝ (Fin 2)))))
    (hloc₂ : LocallyFinite (fun s : L₂.faces =>
      convexHull ℝ (↑s.val : Set (EuclideanSpace ℝ (Fin 2)))))
    (H : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (X Y : Set (EuclideanSpace ℝ (Fin 2))) (himage : H '' X = Y)
    (hpiece : ∀ s ∈ L₁.faces, ∃ t ∈ L₂.faces,
      ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        (∀ v ∈ s, A v ∈ t) ∧
        ∀ x ∈ convexHull ℝ (↑s : Set (EuclideanSpace ℝ (Fin 2))), H x = A x) :
    ∃ (K₁ K₂ : EuclideanComplex 2), K₁.polyhedron = Set.univ ∧
      K₂.polyhedron = Set.univ ∧ ∃ f : K₁.polyhedron ≃ₜ K₂.polyhedron,
        IsPLHomeomorph K₁ K₂ f ∧ Subtype.val '' (f '' (Subtype.val ⁻¹' X)) = Y := by
  let K₁ := EuclideanComplex.ofGeometryComplex L₁ hloc₁
  let K₂ := EuclideanComplex.ofGeometryComplex L₂ hloc₂
  have hu₁ : K₁.polyhedron = Set.univ :=
    (EuclideanComplex.ofGeometryComplex_polyhedron L₁ hloc₁).trans hL₁
  have hu₂ : K₂.polyhedron = Set.univ :=
    (EuclideanComplex.ofGeometryComplex_polyhedron L₂ hloc₂).trans hL₂
  let ambient := EuclideanSpace ℝ (Fin 2)
  let e₁ : K₁.polyhedron ≃ₜ ambient :=
    (Homeomorph.setCongr hu₁).trans (Homeomorph.Set.univ ambient)
  let e₂ : K₂.polyhedron ≃ₜ ambient :=
    (Homeomorph.setCongr hu₂).trans (Homeomorph.Set.univ ambient)
  let f := e₁.trans (H.trans e₂.symm)
  have hf (x : K₁.polyhedron) : (f x).val = H x.val := rfl
  refine ⟨K₁, K₂, hu₁, hu₂, f, ?_, ?_⟩
  · have hrefl (K : EuclideanComplex 2) : K.IsSubdivision K :=
      ⟨rfl, fun σ h => ⟨σ, h, Set.Subset.rfl⟩⟩
    refine ⟨f.continuous, K₁, K₂, hrefl K₁, hrefl K₂, ?_⟩
    intro σ hσ
    obtain ⟨t, ht, A, hv, hx⟩ := hpiece σ.vertices hσ
    let τ : Simplex 2 := ⟨t, L₂.nonempty_of_mem_faces ht, L₂.indep ht⟩
    refine ⟨τ, ht, A, hv, ?_⟩
    intro x hxσ
    change H x.val = A x.val
    exact hx x.val hxσ
  · rw [← himage]
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      exact ⟨x.val, hx, (hf x).symm.trans hz⟩
    · rintro ⟨x, hx, rfl⟩
      let x₀ : K₁.polyhedron := ⟨x, by simp [hu₁]⟩
      exact ⟨f x₀, ⟨x₀, hx, rfl⟩, hf x₀⟩


theorem lift_from_affine_pieces
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : L.space = Set.univ)
    (hloc : LocallyFinite (fun s : L.faces =>
      convexHull ℝ (↑s.val : Set (EuclideanSpace ℝ (Fin 2)))))
    (H : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (X Y : Set (EuclideanSpace ℝ (Fin 2))) (himage : H '' X = Y)
    (hpiece : ∀ s ∈ L.faces,
      ∃ A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        Set.EqOn H A (convexHull ℝ (↑s : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ (K₁ K₂ : EuclideanComplex 2), K₁.polyhedron = Set.univ ∧
      K₂.polyhedron = Set.univ ∧ ∃ f : K₁.polyhedron ≃ₜ K₂.polyhedron,
        IsPLHomeomorph K₁ K₂ f ∧ Subtype.val '' (f '' (Subtype.val ⁻¹' X)) = Y := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let e : E ≃ E := H.toEquiv
  let fwd (s : Finset E) := s.map e.toEmbedding
  let rev (s : Finset E) := s.map e.symm.toEmbedding
  have hrev (s : Finset E) : fwd (rev s) = s := by simp [fwd, rev, Finset.map_map]
  have hHull (s : Finset E) (hs : s ∈ L.faces) :
      convexHull ℝ (↑(fwd s) : Set E) = H '' convexHull ℝ (↑s : Set E) := by
    obtain ⟨A, hA⟩ := hpiece s hs
    change convexHull ℝ (↑(s.map e.toEmbedding) : Set E) = _
    rw [Finset.coe_map]
    have hv : Set.EqOn H A (↑s : Set E) := hA.mono (subset_convexHull _ _)
    change convexHull ℝ (H '' (↑s : Set E)) = _
    rw [hv.image_eq]
    change convexHull ℝ (A.toAffineMap '' (↑s : Set E)) = _
    rw [← A.toAffineMap.image_convexHull]
    exact hA.image_eq.symm
  let L' : Geometry.SimplicialComplex ℝ E := {
    faces := fwd '' L.faces
    isRelLowerSet_faces := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨(L.nonempty_of_mem_faces hs).map, ?_⟩
      intro t hts ht
      refine ⟨rev t, L.down_closed hs ?_ ht.map, hrev t⟩
      apply (Finset.map_subset_map (f := e.toEmbedding)).mp
      change fwd (rev t) ⊆ fwd s
      rwa [hrev]
    indep := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨A, hA⟩ := hpiece s hs
      have hind := (L.indep hs).map' A.toAffineMap A.injective
      let q : s ≃ fwd s := Finset.equivMap e.toEmbedding s
      have he : (fun v : s => ((q v).val : E)) = A.toAffineMap ∘ (fun v : s => (v.val : E)) := by
        funext v
        exact hA (subset_convexHull _ _ v.property)
      rw [← he] at hind
      simpa only [Function.comp_def, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
        hind.comp_embedding q.symm.toEmbedding
    inter_subset_convexHull := by
      rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ x hx
      rw [hHull s hs, hHull t ht, ← Set.image_inter H.injective,
        L.convexHull_inter_convexHull hs ht] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [← Finset.coe_inter] at hy
      have hne : (s ∩ t).Nonempty :=
        Finset.coe_nonempty.mp ((convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨y, hy⟩)
      have hst := L.down_closed hs Finset.inter_subset_left hne
      rw [← Finset.coe_inter]
      change H y ∈ convexHull ℝ (↑((s.map e.toEmbedding) ∩ (t.map e.toEmbedding)) : Set E)
      rw [← Finset.map_inter, hHull (s ∩ t) hst]
      exact ⟨y, hy, rfl⟩ }
  have hspace : L'.space = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hy : H.symm x ∈ L.space := hL ▸ Set.mem_univ _
    obtain ⟨s, hs, hys⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
    refine Geometry.SimplicialComplex.mem_space_iff.mpr ⟨fwd s, ⟨s, hs, rfl⟩, ?_⟩
    rw [hHull s hs]
    exact ⟨H.symm x, hys, H.apply_symm_apply x⟩
  let mapFace (s : L.faces) : L'.faces := ⟨fwd s.val, ⟨s.val, s.property, rfl⟩⟩
  have hmapFace : Function.Surjective mapFace := by
    rintro ⟨_, s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  have hloc' : LocallyFinite (fun s : L'.faces => convexHull ℝ (↑s.val : Set E)) := by
    apply LocallyFinite.of_comp_surjective hmapFace
    have hh := hloc.preimage_continuous H.symm.continuous
    convert hh using 1
    funext s
    change convexHull ℝ (↑(fwd s.val) : Set E) = H.symm ⁻¹' convexHull ℝ (↑s.val : Set E)
    rw [hHull s.val s.property]
    exact (congrFun (Homeomorph.preimage_symm H) _).symm
  apply lift_ambient_triangulation L L' hL hspace hloc hloc' H X Y himage
  intro s hs
  obtain ⟨A, hA⟩ := hpiece s hs
  refine ⟨fwd s, ⟨s, hs, rfl⟩, A.toAffineMap, ?_, fun x hx => hA hx⟩
  intro x hx
  change A x ∈ fwd s
  rw [← hA (subset_convexHull ℝ (↑s : Set E) hx)]
  exact Finset.mem_map.mpr ⟨x, hx, rfl⟩

end Moise
end

/- Source module: IntervalBranches -/
section
set_option autoImplicit false

open Set Topology

namespace Moise

private theorem branch_side {x y z : ℝ} {A : Set ℝ}
    (hcon : IsPreconnected A) (hx : x ∉ A) (hy : y ∈ A) (hz : z ∈ A) :
    (x < y ↔ x < z) := by
  constructor <;> intro hlt <;> by_contra hnot
  · exact hx (hcon.ordConnected.out hz hy ⟨not_lt.mp hnot, hlt.le⟩)
  · exact hx (hcon.ordConnected.out hy hz ⟨not_lt.mp hnot, hlt.le⟩)

private theorem branch_right {x y z : ℝ} {A : Set ℝ}
    (hcon : IsPreconnected A) (hx : x ∈ closure A) (hy : y ∈ A) (hxy : x < z)
    (hzy : z ≤ y) : z ∈ A := by
  obtain ⟨t, htz, htA⟩ := mem_closure_iff.mp hx _ isOpen_Iio hxy
  exact hcon.ordConnected.out htA hy ⟨htz.le, hzy⟩

private theorem branch_left {x y z : ℝ} {A : Set ℝ}
    (hcon : IsPreconnected A) (hx : x ∈ closure A) (hy : y ∈ A) (hzx : z < x)
    (hyz : y ≤ z) : z ∈ A := by
  obtain ⟨t, hzt, htA⟩ := mem_closure_iff.mp hx _ isOpen_Ioi hzx
  exact hcon.ordConnected.out hy htA ⟨hyz, hzt.le⟩



theorem card_branches_in_real_chart {ι : Type*} {U : Set ℝ} {x : ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (A : ι → Set ℝ)
    (hcon : ∀ i, IsPreconnected (A i)) (hlimit : ∀ i, x ∈ closure (A i))
    (hnot : ∀ i, x ∉ A i) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hcover : ∀ y ∈ U, y ≠ x → ∃ i, y ∈ A i) : Nat.card ι = 2 := by
  classical
  have hne (i : ι) : (A i).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    simpa [he] using hlimit i
  let y : ι → ℝ := fun i => (hne i).some
  have hy (i : ι) : y i ∈ A i := (hne i).some_mem
  let side (i : ι) := decide (x < y i)
  have hinj : Function.Injective side := by
    intro i j hs
    by_contra hij
    have he : x < y i ↔ x < y j := by
      simpa only [side, decide_eq_decide] using hs
    by_cases hi : x < y i
    · have hj := he.mp hi
      let z := (x + min (y i) (y j)) / 2
      have hmin : x < min (y i) (y j) := lt_min hi hj
      have hz : x < z := by dsimp [z]; linarith
      have hzi : z ≤ y i := by dsimp [z]; linarith [min_le_left (y i) (y j)]
      have hzj : z ≤ y j := by dsimp [z]; linarith [min_le_right (y i) (y j)]
      exact Set.disjoint_left.mp (hdisj hij)
        (branch_right (hcon i) (hlimit i) (hy i) hz hzi)
        (branch_right (hcon j) (hlimit j) (hy j) hz hzj)
    · have hj : ¬ x < y j := fun h => hi (he.mpr h)
      have hiy : y i < x := lt_of_le_of_ne (not_lt.mp hi) (fun h => hnot i (h ▸ hy i))
      have hjy : y j < x := lt_of_le_of_ne (not_lt.mp hj) (fun h => hnot j (h ▸ hy j))
      let z := (x + max (y i) (y j)) / 2
      have hmax : max (y i) (y j) < x := max_lt hiy hjy
      have hz : z < x := by dsimp [z]; linarith
      have hzi : y i ≤ z := by dsimp [z]; linarith [le_max_left (y i) (y j)]
      have hzj : y j ≤ z := by dsimp [z]; linarith [le_max_right (y i) (y j)]
      exact Set.disjoint_left.mp (hdisj hij)
        (branch_left (hcon i) (hlimit i) (hy i) hz hzi)
        (branch_left (hcon j) (hlimit j) (hy j) hz hzj)
  have hsurj : Function.Surjective side := by
    have hmem := hU.mem_nhds hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hlt : x - r / 2 < x := by linarith
    have hgt : x < x + r / 2 := by linarith
    have hl : x - r / 2 ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos] <;> linarith)
    have hg : x + r / 2 ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg] <;> linarith)
    intro b
    cases b
    · obtain ⟨i, hi⟩ := hcover _ hl hlt.ne
      have hside : ¬ x < y i := fun h =>
        (not_lt_of_ge hlt.le) ((branch_side (hcon i) (hnot i) (hy i) hi).mp h)
      exact ⟨i, by simp [side, hside]⟩
    · obtain ⟨i, hi⟩ := hcover _ hg hgt.ne.symm
      have hside : x < y i := (branch_side (hcon i) (hnot i) (hy i) hi).mpr hgt
      exact ⟨i, by simp [side, hside]⟩
  simpa using Nat.card_congr (Equiv.ofBijective side ⟨hinj, hsurj⟩)

theorem card_branches_of_local_real_chart {ι X : Type*} [TopologicalSpace X]
    (chart : OpenPartialHomeomorph X ℝ) {U : Set X} {x : X}
    (hU : IsOpen U) (hx : x ∈ U) (hsource : U ⊆ chart.source) (A : ι → Set X)
    (hsub : ∀ i, A i ⊆ U) (hcon : ∀ i, IsPreconnected (A i)) (hlimit : ∀ i, x ∈ closure (A i))
    (hnot : ∀ i, x ∉ A i) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hcover : ∀ y ∈ U, y ≠ x → ∃ i, y ∈ A i) : Nat.card ι = 2 := by
  have hA (i : ι) : A i ⊆ chart.source := (hsub i).trans hsource
  apply card_branches_in_real_chart (chart.isOpen_image_of_subset_source hU hsource)
    ⟨x, hx, rfl⟩ (fun i => chart '' A i)
  · intro i
    exact (hcon i).image chart (chart.continuousOn.mono (hA i))
  · intro i
    exact ((chart.continuousOn x (hsource hx)).mono (hA i)).mem_closure_image (hlimit i)
  · rintro i ⟨y, hy, he⟩
    exact hnot i (chart.injOn (hA i hy) (hsource hx) he ▸ hy)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact Set.disjoint_left.mp (hdisj hij) hu (chart.injOn (hA j hv) (hA i hu) he ▸ hv)
  · rintro y ⟨z, hz, rfl⟩ hy
    obtain ⟨i, hi⟩ := hcover z hz (fun he => hy (congrArg chart he))
    exact ⟨i, z, hi, rfl⟩

end Moise
end

/- Source module: CircleEdgeGraph -/
section
set_option autoImplicit false

open Set Topology Metric

namespace Moise

abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

open Geometry (SimplicialComplex)

open Classical in
def circleEdgeGraph (K : SimplicialComplex ℝ EuclideanPlane) : SimpleGraph K.vertices where
  Adj v w := v ≠ w ∧ {(v : EuclideanPlane), (w : EuclideanPlane)} ∈ K.faces
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem point_face {K : SimplicialComplex ℝ EuclideanPlane} {s : Finset EuclideanPlane}
    (hs : s ∈ K.faces) {a : EuclideanPlane} (ha : a ∈ s) : a ∈ K.vertices :=
  K.down_closed hs (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)

private theorem mem_face_of_vertex_in_carrier {K : SimplicialComplex ℝ EuclideanPlane}
    {a : K.vertices} {s : Finset EuclideanPlane} (hs : s ∈ K.faces)
    (ha : a.val ∈ convexHull ℝ (s : Set EuclideanPlane)) : a.val ∈ s := by
  classical
  by_contra hna
  have he : ({a.val} : Set EuclideanPlane) ∩ (s : Set EuclideanPlane) = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hna)
  have hh := K.convexHull_inter_convexHull a.property hs
  rw [Finset.coe_singleton, convexHull_singleton, he, convexHull_empty] at hh
  have : a.val ∈ ({a.val} : Set EuclideanPlane) ∩ convexHull ℝ (s : Set EuclideanPlane) :=
    ⟨rfl, ha⟩
  simpa only [hh, Set.mem_empty_iff_false] using this

private instance dimension_plane : Fact (Module.finrank ℝ EuclideanPlane = 1 + 1) :=
  ⟨by simp [EuclideanPlane]⟩

private noncomputable def sphere_real_chart
    (q : sphere (0 : EuclideanPlane) 1) :
    OpenPartialHomeomorph (sphere (0 : EuclideanPlane) 1) ℝ :=
  (stereographic' 1 (-q)).trans
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph.toOpenPartialHomeomorph

private theorem mem_sphere_real_chart (q : sphere (0 : EuclideanPlane) 1) :
    q ∈ (sphere_real_chart q).source := by
  simp only [sphere_real_chart, OpenPartialHomeomorph.trans_source, stereographic'_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, inter_univ,
    mem_compl_iff, mem_singleton_iff]
  exact ne_neg_of_mem_unit_sphere ℝ q

private theorem vertex_in_small_ball (K : SimplicialComplex ℝ EuclideanPlane)
    [Finite K.faces] (v : K.vertices) (chart : OpenPartialHomeomorph K.space ℝ)
    (hv : (⟨v.val, K.vertices_subset_space v.property⟩ : K.space) ∈ chart.source) :
    ∃ r > 0, ball (⟨v.val, K.vertices_subset_space v.property⟩ : K.space) r ⊆ chart.source ∧
      ∀ {s : Finset EuclideanPlane}, s ∈ K.faces →
        ((convexHull ℝ (s : Set EuclideanPlane)) ∩ ball v.val r).Nonempty → v.val ∈ s := by
  classical
  let bad := ⋃ s : {s : K.faces // v.val ∉ s.val}, convexHull ℝ (s.val.val : Set EuclideanPlane)
  have hbadClosed : IsClosed bad := isClosed_iUnion_of_finite fun s =>
    (s.val.val.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hvbad : v.val ∉ bad := by
    intro h
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
    exact s.property (mem_face_of_vertex_in_carrier s.val.property hs)
  let p : K.space := ⟨v.val, K.vertices_subset_space v.property⟩
  let U : Set K.space := chart.source ∩ Subtype.val ⁻¹' badᶜ
  have hU : IsOpen U := chart.open_source.inter (hbadClosed.isOpen_compl.preimage continuous_subtype_val)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (show p ∈ U from ⟨hv, hvbad⟩))
  refine ⟨r, hr, fun x hx => (hball hx).1, ?_⟩
  intro s hs hxs
  by_contra hns
  obtain ⟨x, hxc, hxr⟩ := hxs
  have hxK : x ∈ K.space := K.convexHull_subset_space hs hxc
  exact (hball (show (⟨x, hxK⟩ : K.space) ∈ ball p r from hxr)).2
    (Set.mem_iUnion.mpr ⟨⟨⟨s, hs⟩, hns⟩, hxc⟩)

private theorem segment_without_initial_convex {p q : EuclideanPlane} (h : p ≠ q) :
    Convex ℝ (segment ℝ p q \ {p}) := by
  have hs : segment ℝ p q \ {p} =
      (AffineMap.lineMap p q) '' Ioc (0 : ℝ) 1 := by
    rw [segment_eq_image_lineMap]
    ext x
    constructor
    · rintro ⟨⟨t, ht₀, rfl⟩, htx⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht₀.1 ?_, ht₀.2⟩, rfl⟩
      rintro rfl
      exact htx (by simp)
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, ?_⟩
      intro he
      have hz : AffineMap.lineMap p q t = AffineMap.lineMap p q (0 : ℝ) := by
        rw [AffineMap.lineMap_apply_zero]
        exact he
      exact ht.1.ne ((AffineMap.lineMap_injective ℝ h) hz).symm
  rw [hs]
  exact (convex_Ioc _ _).affine_image _

private theorem pair_inter_eq_singleton {a b c : EuclideanPlane}
    (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c) :
    ({a, b} : Set EuclideanPlane) ∩ {a, c} = {a} := by
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  aesop

private theorem face_contains_initial_and_some_other
    {s : Finset EuclideanPlane} {p x : EuclideanPlane}
    (hp : p ∈ s) (hs : s.card ≤ 2) (hx : x ∈ convexHull ℝ (s : Set EuclideanPlane))
    (hn : x ≠ p) : ∃ q ≠ p, s = {p, q} := by
  classical
  by_cases h : ∃ q ∈ s, q ≠ p
  · obtain ⟨q, hq, hqp⟩ := h
    have hpq : ({p, q} : Finset EuclideanPlane) ⊆ s := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hp hq
    refine ⟨q, hqp, (Finset.eq_of_subset_of_card_le hpq ?_).symm⟩
    simpa [Finset.card_pair hqp.symm] using hs
  · push Not at h
    have hsingle : s = {p} := by
      ext y
      simp only [Finset.mem_singleton]
      constructor
      · exact h y
      · rintro rfl
        exact hp
    exact (hn (by simpa [hsingle] using hx)).elim

theorem circleEdgeGraph_degree_two (K : SimplicialComplex ℝ EuclideanPlane) [Finite K.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ 2)
    (e : K.space ≃ₜ sphere (0 : EuclideanPlane) 1) (v : K.vertices) :
    ((circleEdgeGraph K).neighborSet v).ncard = 2 := by
  classical
  let x : K.space := ⟨v.val, K.vertices_subset_space v.property⟩
  let chart := e.transOpenPartialHomeomorph (sphere_real_chart (e x))
  have hx : x ∈ chart.source := mem_sphere_real_chart (e x)
  obtain ⟨r, hr, hsource, hall⟩ := vertex_in_small_ball K v chart hx
  let N := (circleEdgeGraph K).neighborSet v
  let w (i : N) : EuclideanPlane := i.val.val
  have hne (i : N) : v.val ≠ w i := fun h => i.property.1 (Subtype.ext h)
  have hf (i : N) : {v.val, w i} ∈ K.faces := i.property.2
  have hseg (i : N) : segment ℝ v.val (w i) ⊆ K.space := by
    simpa only [Finset.coe_pair, convexHull_pair] using K.convexHull_subset_space (hf i)
  let S (i : N) := (segment ℝ v.val (w i) \ {v.val}) ∩ ball v.val r
  let A (i : N) : Set K.space := Subtype.val ⁻¹' S i
  have hS (i : N) : S i ⊆ K.space := fun _ h => hseg i h.1.1
  have hcardN : Nat.card N = 2 := by
    apply card_branches_of_local_real_chart chart Metric.isOpen_ball (Metric.mem_ball_self hr) hsource A
    · exact fun _ _ h => h.2
    · intro i
      have hconv : Convex ℝ (S i) := (segment_without_initial_convex (hne i)).inter (convex_ball _ _)
      have he : Subtype.val '' A i = S i := by
        rw [Set.image_preimage_eq_inter_range, Subtype.range_val, inter_eq_left.mpr (hS i)]
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      rw [he]
      exact hconv.isPreconnected
    · intro i
      refine Metric.mem_closure_iff.mpr ?_
      intro ε hε
      let path : ℝ →ᵃ[ℝ] EuclideanPlane := AffineMap.lineMap v.val (w i)
      have hcont : Continuous path := path.continuous_of_finiteDimensional
      have h₀ : path 0 = v.val := AffineMap.lineMap_apply_zero _ _
      have hnhds : path ⁻¹' ball v.val (min r ε) ∈ 𝓝 (0 : ℝ) := by
        apply hcont.continuousAt.preimage_mem_nhds
        simpa only [h₀] using Metric.ball_mem_nhds v.val (lt_min hr hε)
      obtain ⟨δ, hδ, hpath⟩ := Metric.mem_nhds_iff.mp hnhds
      let t := min δ 1 / 2
      have ht₀ : 0 < t := by dsimp [t]; positivity
      have ht₁ : t ≤ 1 := by dsimp [t]; linarith [min_le_right δ 1]
      have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ 1]
      have hnear : path t ∈ ball v.val (min r ε) := hpath (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀]
        exact htδ)
      have hpoint : path t ∈ segment ℝ v.val (w i) := by
        rw [segment_eq_image_lineMap]
        exact ⟨t, ⟨ht₀.le, ht₁⟩, rfl⟩
      have hd : dist (path t) v.val < min r ε := hnear
      have hap : path t ≠ v.val := fun h =>
        ht₀.ne ((AffineMap.lineMap_injective ℝ (hne i)) (h₀.trans h.symm))
      refine ⟨⟨path t, hseg i hpoint⟩, ⟨⟨hpoint, hap⟩, hd.trans_le (min_le_left _ _)⟩, ?_⟩
      change dist v.val (path t) < ε
      rw [dist_comm]
      exact hd.trans_le (min_le_right _ _)
    · exact fun _ h => h.1.2 rfl
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro y hy hz
      have hw : w i ≠ w j := fun h => hij (Subtype.ext (Subtype.ext h))
      have he := K.convexHull_inter_convexHull (hf i) (hf j)
      rw [Finset.coe_pair, Finset.coe_pair, convexHull_pair, convexHull_pair,
        pair_inter_eq_singleton (hne i).symm (hne j).symm hw, convexHull_singleton] at he
      exact hy.1.2 (he ▸ ⟨hy.1.1, hz.1.1⟩)
    · intro y hy hxy
      obtain ⟨s, hs, hys⟩ := K.mem_space_iff.mp y.property
      have hv' := hall hs ⟨y.val, hys, hy⟩
      have hxy' : y.val ≠ v.val := fun h => hxy (Subtype.ext h)
      obtain ⟨q, hqp, hsq⟩ := face_contains_initial_and_some_other hv' (hcard s hs) hys hxy'
      have hqs : q ∈ s := by simp [hsq]
      let u : K.vertices := ⟨q, point_face hs hqs⟩
      let i : N := ⟨u, ⟨fun h => hqp (congrArg Subtype.val h).symm, hsq ▸ hs⟩⟩
      refine ⟨i, ⟨⟨?_, hxy'⟩, hy⟩⟩
      simpa only [hsq, Finset.coe_pair, convexHull_pair] using hys
  exact hcardN

private theorem reachable_of_common_face (K : SimplicialComplex ℝ EuclideanPlane)
    {s : Finset EuclideanPlane} (hs : s ∈ K.faces) {u v : K.vertices}
    (hu : u.val ∈ s) (hv : v.val ∈ s) : (circleEdgeGraph K).Reachable u v := by
  classical
  by_cases he : u = v
  · subst v
    exact SimpleGraph.Reachable.rfl
  · have hface := K.down_closed hs
      (show ({u.val, v.val} : Finset EuclideanPlane) ⊆ s from by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hu
        · rwa [Finset.mem_singleton.mp ha])
      ⟨u.val, Finset.mem_insert_self _ _⟩
    exact (show (circleEdgeGraph K).Adj u v from ⟨he, hface⟩).reachable

private theorem circle_connected (K : SimplicialComplex ℝ EuclideanPlane)
    (e : K.space ≃ₜ sphere (0 : EuclideanPlane) 1) : IsConnected K.space := by
  let : ConnectedSpace (sphere (0 : EuclideanPlane) 1) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]
      norm_num [EuclideanPlane]) _ zero_le_one)
  exact isConnected_iff_connectedSpace.mpr
    (e.symm.surjective.connectedSpace e.symm.continuous)

theorem circleEdgeGraph_connected (K : SimplicialComplex ℝ EuclideanPlane) [Finite K.faces]
    (e : K.space ≃ₜ sphere (0 : EuclideanPlane) 1) : (circleEdgeGraph K).Connected := by
  classical
  have hK := circle_connected K e
  obtain ⟨z, hz⟩ := hK.nonempty
  obtain ⟨s, hs, -⟩ := K.mem_space_iff.mp hz
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  let : Nonempty K.vertices := ⟨⟨v, point_face hs hv⟩⟩
  refine ⟨fun u w => ?_⟩
  by_contra hn
  let marked (s : K.faces) := ∃ a : K.vertices, a.val ∈ s.val ∧ (circleEdgeGraph K).Reachable u a
  let P := ⋃ s : {s : K.faces // marked s}, convexHull ℝ (s.val.val : Set EuclideanPlane)
  let Q := ⋃ s : {s : K.faces // ¬marked s}, convexHull ℝ (s.val.val : Set EuclideanPlane)
  have hP : IsClosed P := isClosed_iUnion_of_finite fun s =>
    s.val.val.finite_toSet.isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  have hQ : IsClosed Q := isClosed_iUnion_of_finite fun s =>
    s.val.val.finite_toSet.isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  have hcover : K.space ⊆ P ∪ Q := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := K.mem_space_iff.mp hx
    by_cases hm : marked ⟨f, hf⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨⟨f, hf⟩, hm⟩, hxf⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨f, hf⟩, hm⟩, hxf⟩)
  have huP : u.val ∈ P := by
    apply Set.mem_iUnion.mpr
    refine ⟨⟨⟨{u.val}, u.property⟩, ⟨u, Finset.mem_singleton_self _, SimpleGraph.Reachable.rfl⟩⟩, ?_⟩
    simp
  have hwQ : w.val ∈ Q := by
    apply Set.mem_iUnion.mpr
    refine ⟨⟨⟨{w.val}, w.property⟩, ?_⟩, by simp⟩
    rintro ⟨a, hav, har⟩
    have he : a = w := Subtype.ext (Finset.mem_singleton.mp hav)
    exact hn (he ▸ har)
  obtain ⟨x, -, hxP, hxQ⟩ := isPreconnected_closed_iff.mp hK.isPreconnected P Q hP hQ hcover
    ⟨u.val, K.vertices_subset_space u.property, huP⟩
    ⟨w.val, K.vertices_subset_space w.property, hwQ⟩
  obtain ⟨S, hxS⟩ := Set.mem_iUnion.mp hxP
  obtain ⟨T, hxT⟩ := Set.mem_iUnion.mp hxQ
  have hxs := K.inter_subset_convexHull S.val.property T.val.property ⟨hxS, hxT⟩
  obtain ⟨x₀, hx₀⟩ := (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨x, hxs⟩
  let b : K.vertices := ⟨x₀, point_face S.val.property hx₀.1⟩
  obtain ⟨a, haS, ha⟩ := S.property
  exact T.property ⟨b, hx₀.2, ha.trans (reachable_of_common_face K S.val.property haS hx₀.1)⟩

theorem exists_spanning_circle_walk (K : SimplicialComplex ℝ EuclideanPlane) [Finite K.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ 2) (e : K.space ≃ₜ sphere (0 : EuclideanPlane) 1) :
    ∃ (a : K.vertices) (p : (circleEdgeGraph K).Walk a a),
      p.IsCycle ∧ p.toSubgraph.verts = univ ∧
      ∀ ⦃a b : K.vertices⦄, (circleEdgeGraph K).Adj a b → p.toSubgraph.Adj a b := by
  classical
  have hfin : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  let : Finite K.vertices := hfin.to_subtype
  let : (circleEdgeGraph K).LocallyFinite := fun _ => Fintype.ofFinite _
  have hconn := circleEdgeGraph_connected K e
  have hdegree := circleEdgeGraph_degree_two K hcard e
  have hcycles : (circleEdgeGraph K).IsCycles := fun v _ => hdegree v
  obtain ⟨a⟩ := hconn.nonempty
  have hneighbors : ((circleEdgeGraph K).neighborSet a).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hdegree]; decide)
  let c := (circleEdgeGraph K).connectedComponentMk a
  obtain ⟨p, hp, hc⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := c) SimpleGraph.ConnectedComponent.connectedComponentMk_mem hneighbors
  have hspan : p.toSubgraph.verts = univ := by
    rw [hc]
    apply eq_univ_iff_forall.mpr
    intro v
    exact SimpleGraph.ConnectedComponent.sound (hconn v a)
  refine ⟨a, p, hp, hspan, ?_⟩
  intro v w hvw
  exact (hp.adj_toSubgraph_iff_of_isCycles hcycles (hspan ▸ Set.mem_univ v) w).mpr hvw

end Moise
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.GeometricTriangulation -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces


def GeometricRealization (V : Type*) [Fintype V] (F : Finset (Finset V)) : Set (V → ℝ) :=
  {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}

 
def GeometricFace (V : Type*) [Fintype V] (t : Finset V) : Set (V → ℝ) :=
  {x | x ∈ stdSimplex ℝ V ∧ ∀ v ∉ t, x v = 0}

namespace GeometricFace

variable {V : Type*} [Fintype V] [DecidableEq V]

 
theorem inter (t u : Finset V) :
    GeometricFace V t ∩ GeometricFace V u = GeometricFace V (t ∩ u) := by
  ext x
  constructor
  · rintro ⟨⟨hx, ht⟩, _, hu⟩
    refine ⟨hx, ?_⟩
    intro v hv
    rw [Finset.mem_inter, not_and_or] at hv
    rcases hv with hv | hv
    · exact ht v hv
    · exact hu v hv
  · rintro ⟨hx, htu⟩
    refine ⟨⟨hx, ?_⟩, hx, ?_⟩
    · intro v hv
      exact htu v (fun hmem => hv (Finset.mem_inter.mp hmem).1)
    · intro v hv
      exact htu v (fun hmem => hv (Finset.mem_inter.mp hmem).2)


omit [DecidableEq V] in
 
theorem isClosed (t : Finset V) :
    IsClosed (GeometricFace V t) := by
  classical
  have hrepr : GeometricFace V t =
      stdSimplex ℝ V ∩ ⋂ v ∈ {v : V | v ∉ t}, {x : V → ℝ | x v = 0} := by
    ext x
    simp [GeometricFace]
  rw [hrepr]
  exact (isClosed_stdSimplex ℝ V).inter
    (isClosed_biInter fun v _ ↦ isClosed_eq (continuous_apply v) continuous_const)

end GeometricFace

namespace GeometricRealization

variable {V : Type*} [Fintype V] {F : Finset (Finset V)}


theorem subset_stdSimplex : GeometricRealization V F ⊆ stdSimplex ℝ V :=
  fun _ hx => hx.1

theorem isClosed : IsClosed (GeometricRealization V F) := by
  have hrepr : GeometricRealization V F =
      stdSimplex ℝ V ∩ ⋃ t ∈ F, {x : V → ℝ | ∀ v ∉ t, x v = 0} := by
    ext x
    simp [GeometricRealization, Set.mem_iUnion]
  rw [hrepr]
  refine (isClosed_stdSimplex ℝ V).inter ?_
  refine Set.Finite.isClosed_biUnion F.finite_toSet ?_
  intro t _
  have hInter : {x : V → ℝ | ∀ v ∉ t, x v = 0} =
      ⋂ v ∈ {v : V | v ∉ t}, {x : V → ℝ | x v = 0} := by
    ext x
    simp
  rw [hInter]
  exact isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const

theorem isCompact : IsCompact (GeometricRealization V F) :=
  (isCompact_stdSimplex ℝ V).of_isClosed_subset isClosed subset_stdSimplex

instance : CompactSpace (GeometricRealization V F) :=
  isCompact_iff_compactSpace.mp isCompact

 
theorem eq_empty_of_no_faces : GeometricRealization V (∅ : Finset (Finset V)) = ∅ := by
  ext x
  simp [GeometricRealization]

instance : IsEmpty (GeometricRealization V (∅ : Finset (Finset V))) :=
  Set.isEmpty_coe_sort.mpr eq_empty_of_no_faces

end GeometricRealization

namespace TriangleFamily

variable {Vertex : Type*} [DecidableEq Vertex]

 
abbrev Face (faces : Finset (Finset Vertex)) :=
  {t : Finset Vertex // t ∈ faces}

 
def edges (faces : Finset (Finset Vertex)) : Finset (Finset Vertex) :=
  faces.biUnion fun t => t.powersetCard 2

 
def FaceAdjacent (faces : Finset (Finset Vertex)) (f g : Face faces) : Prop :=
  ∃ e : Finset Vertex, e.card = 2 ∧ e ⊆ f.1 ∧ e ⊆ g.1


def IsDualConnected (faces : Finset (Finset Vertex)) : Prop :=
  ∀ f g : Face faces, Relation.ReflTransGen (FaceAdjacent faces) f g


section Geometric

variable [Fintype Vertex]


end Geometric


def faceOfSubset {faces faces' : Finset (Finset Vertex)} (h : faces ⊆ faces') :
    Face faces → Face faces' :=
  fun f => ⟨f.1, h f.2⟩

omit [DecidableEq Vertex] in
@[simp]
theorem faceOfSubset_val {faces faces' : Finset (Finset Vertex)} (h : faces ⊆ faces')
    (f : Face faces) : (faceOfSubset h f).1 = f.1 :=
  rfl


structure SurfaceIncidence (faces : Finset (Finset Vertex)) : Prop where
  faces_nonempty : faces.Nonempty
  edge_valence_le_two :
    ∀ e ∈ edges faces, (faces.filter fun t => e ⊆ t).card ≤ 2
  dual_connected : IsDualConnected faces

end TriangleFamily


structure GeometricTriangulation (S : Type*) [TopologicalSpace S] where
   
  Vertex : Type
   
  [vertexFintype : Fintype Vertex]
   
  [vertexDecidableEq : DecidableEq Vertex]
   
  faces : Finset (Finset Vertex)
   
  faces_card : ∀ t ∈ faces, t.card = 3
   
  homeo : GeometricRealization Vertex faces ≃ₜ S

attribute [instance] GeometricTriangulation.vertexFintype
attribute [instance] GeometricTriangulation.vertexDecidableEq


namespace GeometricTriangulation

variable {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S)

 
abbrev SurfaceIncidence : Prop :=
  TriangleFamily.SurfaceIncidence T.faces


theorem faces_nonempty [Nonempty S] : T.faces.Nonempty := by
  let s : S := Classical.choice inferInstance
  rcases (T.homeo.symm s).2.2 with ⟨t, ht, _⟩
  exact ⟨t, ht⟩


def edges : Finset (Finset T.Vertex) :=
  T.faces.biUnion fun t => t.powersetCard 2

theorem card_of_mem_edges {e : Finset T.Vertex} (he : e ∈ T.edges) : e.card = 2 := by
  rcases Finset.mem_biUnion.mp he with ⟨t, _ht, het⟩
  exact (Finset.mem_powersetCard.mp het).2


abbrev Edge : Type :=
  {e : Finset T.Vertex // e ∈ T.edges}

 
abbrev Triangle : Type :=
  {t : Finset T.Vertex // t ∈ T.faces}


def IsBoundaryEdge (e : T.Edge) : Prop :=
  (T.faces.filter fun t => e.1 ⊆ t).card = 1

end GeometricTriangulation

end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.PlaneComplex -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

 
abbrev Plane : Type :=
  EuclideanSpace ℝ (Fin 2)

 
def IsTriangle (C : Set Plane) : Prop :=
  ∃ p : Fin 3 → Plane, AffineIndependent ℝ p ∧ C = convexHull ℝ (Set.range p)

 
theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1



theorem affineIndependent_finset_coe {ι : Type*} {f : ι → Plane}
    (hf : AffineIndependent ℝ f) {S : Finset Plane} (hS : ∀ a ∈ S, a ∈ Set.range f) :
    AffineIndependent ℝ ((↑) : S → Plane) := by
  classical
  choose g hg using fun a : S => hS a.1 a.2
  have hinj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    rw [← hg a, ← hg b, hab]
  have heq : ((↑) : S → Plane) = f ∘ g := by
    funext a
    exact (hg a).symm
  rw [heq]
  exact hf.comp_embedding ⟨g, hinj⟩

 
theorem affineIndependent_finset_of_card_le_two (A : Finset Plane) (hcard : A.card ≤ 2) :
    AffineIndependent ℝ ((↑) : A → Plane) := by
  interval_cases h : A.card
  · rw [Finset.card_eq_zero.mp h]
    exact affineIndependent_of_subsingleton ℝ _
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact affineIndependent_of_subsingleton ℝ _
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    have hp : AffineIndependent ℝ ![a, b] := affineIndependent_of_ne (k := ℝ) hab
    apply affineIndependent_finset_coe hp
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

 
theorem segment_inter_segment_of_affineIndependent {x y z : Plane}
    (h : AffineIndependent ℝ ![x, y, z]) :
    segment ℝ x y ∩ segment ℝ y z = {y} := by
  classical
  have hxz : x ≠ z := h.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hS : AffineIndependent ℝ ((↑) : ({x, y, z} : Finset Plane) → Plane) := by
    refine affineIndependent_finset_coe h fun a ha => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hsub₁ : ({x, y} : Finset Plane) ⊆ {x, y, z} := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    tauto
  have hsub₂ : ({y, z} : Finset Plane) ⊆ {x, y, z} := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    tauto
  have hmain := hS.convexHull_inter hsub₁ hsub₂
  have hinter : ({x, y} ∩ {y, z} : Finset Plane) = {y} := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h₁, rfl | rfl⟩
      · rfl
      · rcases h₁ with rfl | rfl
        · exact absurd rfl hxz
        · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  rw [← Finset.coe_inter, hinter] at hmain
  simpa [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, convexHull_singleton]
    using hmain.symm



theorem exists_mem_openSegment_inter_ball {a b : Plane} (hab : a ≠ b)
    {r : ℝ} (hr : 0 < r) :
    ∃ x : Plane, x ∈ openSegment ℝ a b ∧ x ∈ Metric.ball a r := by
  let d := dist a b
  have hd : 0 < d := dist_pos.mpr hab
  let t := min ((1 : ℝ) / 2) (r / (2 * d))
  have ht : 0 < t := by
    dsimp [t]
    exact lt_min (by norm_num) (div_pos hr (by positivity))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let x := AffineMap.lineMap a b t
  refine ⟨x, ?_, ?_⟩
  · rw [openSegment_eq_image_lineMap]
    exact ⟨t, ⟨ht, ht1⟩, rfl⟩
  · rw [Metric.mem_ball, show dist x a = ‖t‖ * d by
      simp [x, d]]
    rw [Real.norm_eq_abs, abs_of_pos ht]
    have htle : t ≤ r / (2 * d) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right htle hd.le
    have hcalc : (r / (2 * d)) * d = r / 2 := by
      field_simp [hd.ne']
    rw [hcalc] at hmul
    linarith



theorem endpoint_not_mem_openSegment_of_mem_segment {a b x y : Plane}
    (hab : a ≠ b) (hxy : x ≠ y) (hx : x ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) : a ∉ openSegment ℝ x y := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  intro ha
  rw [openSegment_eq_image_lineMap] at ha
  obtain ⟨u, hu, huEq⟩ := ha
  let c := (1 - u) * s + u * t
  have hmaps : AffineMap.lineMap (k := ℝ) a b 0 = AffineMap.lineMap (k := ℝ) a b c := by
    calc
      AffineMap.lineMap (k := ℝ) a b 0 = a := by simp
      _ = AffineMap.lineMap (k := ℝ) (AffineMap.lineMap (k := ℝ) a b s)
          (AffineMap.lineMap (k := ℝ) a b t) u := huEq.symm
      _ = AffineMap.lineMap (k := ℝ) a b c := by
        ext i
        simp [c, AffineMap.lineMap_apply_module]
        ring
  have hc : c = 0 := by
    exact (AffineMap.lineMap_injective ℝ hab hmaps).symm
  have hcoeff : 0 < 1 - u := sub_pos.mpr hu.2
  have htermS : 0 ≤ (1 - u) * s := mul_nonneg hcoeff.le hs.1
  have htermT : 0 ≤ u * t := mul_nonneg hu.1.le ht.1
  have htermS0 : (1 - u) * s = 0 := by
    dsimp [c] at hc
    nlinarith
  have htermT0 : u * t = 0 := by
    dsimp [c] at hc
    nlinarith
  have hs0 : s = 0 := (mul_eq_zero.mp htermS0).resolve_left hcoeff.ne'
  have ht0 : t = 0 := (mul_eq_zero.mp htermT0).resolve_left hu.1.ne'
  apply hxy
  rw [hs0, ht0]


theorem endpoint_secondCoords_eq_zero_of_two_axis_points {a b x y : Plane}
    (_ : a ≠ b) (hxy : x ≠ y) (hx : x ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) (hx0 : x 1 = 0) (hy0 : y 1 = 0) :
    a 1 = 0 ∧ b 1 = 0 := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, hty⟩ := hy
  have hst : s ≠ t := by
    intro h
    apply hxy
    rw [← hsx, ← hty, h]
  have hsCoord := congrArg (fun p : Plane => p 1) hsx
  have htCoord := congrArg (fun p : Plane => p 1) hty
  simp only [Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, hx0] at hsCoord
  simp only [Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, hy0] at htCoord
  have hprod : (s - t) * (b 1 - a 1) = 0 := by
    nlinarith
  have hba : b 1 = a 1 := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hst))
  have ha : a 1 = 0 := by
    rw [hba] at hsCoord
    nlinarith
  exact ⟨ha, hba.trans ha⟩


structure PlaneComplex where
   
  Vertex : Type
   
  [vertexFintype : Fintype Vertex]
   
  [vertexDecidableEq : DecidableEq Vertex]
   
  position : Vertex → Plane
   
  position_injective : Function.Injective position
   
  simplexes : Finset (Finset Vertex)
   
  nonempty_of_mem : ∀ s ∈ simplexes, s.Nonempty
   
  card_le_three : ∀ s ∈ simplexes, s.card ≤ 3
   
  down_closed : ∀ s ∈ simplexes, ∀ s' ⊆ s, s'.Nonempty → s' ∈ simplexes
  

  affineIndependent : ∀ s ∈ simplexes, AffineIndependent ℝ fun v : s => position v
  

  face_inter : ∀ s ∈ simplexes, ∀ t ∈ simplexes,
    convexHull ℝ (position '' s) ∩ convexHull ℝ (position '' t) =
      convexHull ℝ (position '' ((s ∩ t : Finset Vertex) : Set Vertex))


structure TriangleMesh where
   
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  [vertexDecidableEq : DecidableEq Vertex]
   
  position : Vertex → Plane
  position_injective : Function.Injective position
   
  triangles : Finset (Finset Vertex)
  card_triangle : ∀ t ∈ triangles, t.card = 3
  affineIndependent_triangle : ∀ t ∈ triangles,
    AffineIndependent ℝ fun v : t => position v
  triangle_inter : ∀ s ∈ triangles, ∀ t ∈ triangles,
    convexHull ℝ (position '' s) ∩ convexHull ℝ (position '' t) =
      convexHull ℝ (position '' ((s ∩ t : Finset Vertex) : Set Vertex))

attribute [instance] PlaneComplex.vertexFintype
attribute [instance] PlaneComplex.vertexDecidableEq
attribute [instance] TriangleMesh.vertexFintype
attribute [instance] TriangleMesh.vertexDecidableEq

namespace TriangleMesh

variable (M : TriangleMesh)

 
noncomputable def single (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) : TriangleMesh where
  Vertex := Fin 3
  position := p
  position_injective := hp.injective
  triangles := {Finset.univ}
  card_triangle := by simp
  affineIndependent_triangle := by
    intro t ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact hp.comp_embedding (Function.Embedding.subtype _)
  triangle_inter := by
    intro s hs t ht
    simp only [Finset.mem_singleton] at hs ht
    subst s
    subst t
    simp

 
noncomputable def mapAffineEquiv (e : Plane ≃ᵃ[ℝ] Plane) : TriangleMesh where
  Vertex := M.Vertex
  position := e ∘ M.position
  position_injective := e.injective.comp M.position_injective
  triangles := M.triangles
  card_triangle := M.card_triangle
  affineIndependent_triangle := by
    intro t ht
    exact (M.affineIndependent_triangle t ht).map' e.toAffineMap e.injective
  triangle_inter := by
    intro s hs t ht
    have hinter := M.triangle_inter s hs t ht
    simp only [Function.comp_apply, ← Set.image_image]
    change convexHull ℝ (e.toAffineMap '' (M.position '' (s : Set M.Vertex))) ∩
        convexHull ℝ (e.toAffineMap '' (M.position '' (t : Set M.Vertex))) =
      convexHull ℝ (e.toAffineMap '' (M.position '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    rw [← e.toAffineMap.image_convexHull, ← e.toAffineMap.image_convexHull,
      ← e.toAffineMap.image_convexHull]
    have hinj : Function.Injective e.toAffineMap := e.injective
    rw [← Set.image_inter hinj, hinter]



noncomputable def reposition (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex))) :
    TriangleMesh where
  Vertex := M.Vertex
  position := position'
  position_injective := hposition_injective
  triangles := M.triangles
  card_triangle := M.card_triangle
  affineIndependent_triangle := haffineIndependent
  triangle_inter := htriangle_inter

@[simp] theorem reposition_triangles (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex))) :
    (M.reposition position' hposition_injective haffineIndependent htriangle_inter).triangles =
      M.triangles := rfl



noncomputable def eraseTriangle (t : Finset M.Vertex) : TriangleMesh where
  Vertex := M.Vertex
  position := M.position
  position_injective := M.position_injective
  triangles := M.triangles.erase t
  card_triangle := by
    intro s hs
    exact M.card_triangle s (Finset.mem_of_mem_erase hs)
  affineIndependent_triangle := by
    intro s hs
    exact M.affineIndependent_triangle s (Finset.mem_of_mem_erase hs)
  triangle_inter := by
    intro s hs u hu
    exact M.triangle_inter s (Finset.mem_of_mem_erase hs) u (Finset.mem_of_mem_erase hu)

@[simp] theorem eraseTriangle_triangles (t : Finset M.Vertex) :
    (M.eraseTriangle t).triangles = M.triangles.erase t := rfl

theorem card_eraseTriangle_triangles {t : Finset M.Vertex} (ht : t ∈ M.triangles) :
    (M.eraseTriangle t).triangles.card + 1 = M.triangles.card := by
  change (M.triangles.erase t).card + 1 = M.triangles.card
  rw [Finset.card_erase_of_mem ht]
  have : 0 < M.triangles.card := Finset.card_pos.mpr ⟨t, ht⟩
  omega



noncomputable def reindex {V' : Type} [Fintype V'] [DecidableEq V']
    (position' : V' → Plane) (hposition_injective : Function.Injective position')
    (e : M.Vertex ↪ V')
    (hposition : ∀ v, position' (e v) = M.position v) : TriangleMesh where
  Vertex := V'
  position := position'
  position_injective := hposition_injective
  triangles := M.triangles.image fun t => t.map e
  card_triangle := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.card_map, M.card_triangle s hs]
  affineIndependent_triangle := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    let es : s ≃ s.map e := Equiv.ofBijective
      (fun v => ⟨e v, Finset.mem_map.mpr ⟨v, v.2, rfl⟩⟩)
      ⟨fun u v huv => Subtype.ext (e.injective (congrArg Subtype.val huv)), by
        rintro ⟨v', hv'⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
        exact ⟨⟨v, hv⟩, rfl⟩⟩
    apply (affineIndependent_equiv es).mp
    have h := M.affineIndependent_triangle s hs
    convert h using 1
    funext v
    exact hposition v
  triangle_inter := by
    intro s hs t ht
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
    have hinter := M.triangle_inter S hS T hT
    have himage (A : Finset M.Vertex) :
        position' '' ((A.map e : Finset V') : Set V') = M.position '' (A : Set M.Vertex) := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map]
      constructor
      · rintro ⟨v', ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, (hposition v).symm⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨e v, ⟨v, hv, rfl⟩, hposition v⟩
    rw [himage, himage]
    rw [← Finset.map_inter, himage]
    exact hinter



noncomputable def restrictTriangles (p : Finset M.Vertex → Prop) [DecidablePred p] :
    TriangleMesh where
  Vertex := M.Vertex
  position := M.position
  position_injective := M.position_injective
  triangles := M.triangles.filter p
  card_triangle := fun t ht => M.card_triangle t (Finset.mem_filter.mp ht).1
  affineIndependent_triangle := fun t ht =>
    M.affineIndependent_triangle t (Finset.mem_filter.mp ht).1
  triangle_inter := fun s hs t ht =>
    M.triangle_inter s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1

@[simp] theorem mem_restrictTriangles_triangles (p : Finset M.Vertex → Prop)
    [DecidablePred p] {t : Finset M.Vertex} :
    t ∈ (M.restrictTriangles p).triangles ↔ t ∈ M.triangles ∧ p t := by
  change t ∈ M.triangles.filter p ↔ t ∈ M.triangles ∧ p t
  rw [Finset.mem_filter]


def faces : Finset (Finset M.Vertex) :=
  M.triangles.biUnion fun t => t.powerset.filter (·.Nonempty)

theorem mem_faces_iff {s : Finset M.Vertex} :
    s ∈ M.faces ↔ s.Nonempty ∧ ∃ t ∈ M.triangles, s ⊆ t := by
  simp only [faces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  aesop

 
noncomputable def toPlaneComplex : PlaneComplex where
  Vertex := M.Vertex
  position := M.position
  position_injective := M.position_injective
  simplexes := M.faces
  nonempty_of_mem := fun _ hs => (M.mem_faces_iff.mp hs).1
  card_le_three := by
    intro s hs
    obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
    exact (Finset.card_le_card hst).trans (M.card_triangle t ht).le
  down_closed := by
    intro s hs s' hs's hs'ne
    obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
    exact M.mem_faces_iff.mpr ⟨hs'ne, t, ht, hs's.trans hst⟩
  affineIndependent := by
    intro s hs
    obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
    exact (M.affineIndependent_triangle t ht).comp_embedding
      ⟨fun v : s => (⟨v.1, hst v.2⟩ : t), by
        intro a b h
        apply Subtype.ext
        exact congrArg (fun q : t => q.1) h⟩
  face_inter := by
    intro s hs t ht
    obtain ⟨-, S, hS, hsS⟩ := M.mem_faces_iff.mp hs
    obtain ⟨-, T, hT, htT⟩ := M.mem_faces_iff.mp ht
    have hparent := M.triangle_inter S hS T hT
    have hposS : M.position '' (s : Set M.Vertex) ⊆ M.position '' (S : Set M.Vertex) :=
      Set.image_mono hsS
    have hposT : M.position '' (t : Set M.Vertex) ⊆ M.position '' (T : Set M.Vertex) :=
      Set.image_mono htT
    apply Set.Subset.antisymm
    · intro x hx
      have hxparent : x ∈ convexHull ℝ (M.position '' (S : Set M.Vertex)) ∩
          convexHull ℝ (M.position '' (T : Set M.Vertex)) :=
        ⟨convexHull_mono hposS hx.1, convexHull_mono hposT hx.2⟩
      rw [hparent] at hxparent
      have hSI : AffineIndependent ℝ
          ((↑) : (S.image M.position) → Plane) := by
        let e : S ≃ S.image M.position := Equiv.ofBijective
          (fun v => ⟨M.position v, Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩)
          ⟨fun a b hab => Subtype.ext (M.position_injective (congrArg Subtype.val hab)), by
            rintro ⟨p, hp⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
            exact ⟨⟨v, hv⟩, rfl⟩⟩
        have heq : ((↑) : (S.image M.position) → Plane) ∘ e =
            (fun v : S => M.position v) := by rfl
        have hmono : AffineIndependent ℝ (((↑) : (S.image M.position) → Plane) ∘ e) := by
          rw [heq]
          exact M.affineIndependent_triangle S hS
        exact (affineIndependent_equiv e).mp hmono
      have hTI : AffineIndependent ℝ
          ((↑) : (T.image M.position) → Plane) := by
        let e : T ≃ T.image M.position := Equiv.ofBijective
          (fun v => ⟨M.position v, Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩)
          ⟨fun a b hab => Subtype.ext (M.position_injective (congrArg Subtype.val hab)), by
            rintro ⟨p, hp⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
            exact ⟨⟨v, hv⟩, rfl⟩⟩
        have heq : ((↑) : (T.image M.position) → Plane) ∘ e =
            (fun v : T => M.position v) := by rfl
        have hmono : AffineIndependent ℝ (((↑) : (T.image M.position) → Plane) ∘ e) := by
          rw [heq]
          exact M.affineIndependent_triangle T hT
        exact (affineIndependent_equiv e).mp hmono
      have hsImage : s.image M.position ⊆ S.image M.position :=
        Finset.image_subset_image hsS
      have hSTImage : (S ∩ T).image M.position ⊆ S.image M.position :=
        Finset.image_subset_image Finset.inter_subset_left
      have hfirst := hSI.convexHull_inter hsImage hSTImage
      rw [← Finset.coe_inter] at hfirst
      have hxfirst : x ∈ convexHull ℝ ((s ∩ (S ∩ T)).image M.position : Set Plane) := by
        rw [Finset.image_inter _ _ M.position_injective, hfirst]
        constructor
        · simpa only [Finset.coe_image] using hx.1
        · simpa only [Finset.coe_image] using hxparent
      have hsST : s ∩ (S ∩ T) = s ∩ T := by
        ext v
        simp only [Finset.mem_inter]
        aesop
      rw [hsST] at hxfirst
      have hsTImage : (s ∩ T).image M.position ⊆ T.image M.position :=
        Finset.image_subset_image Finset.inter_subset_right
      have htImage : t.image M.position ⊆ T.image M.position :=
        Finset.image_subset_image htT
      have hsecond := hTI.convexHull_inter hsTImage htImage
      rw [← Finset.coe_inter] at hsecond
      have hxsecond : x ∈ convexHull ℝ (((s ∩ T) ∩ t).image M.position : Set Plane) := by
        rw [Finset.image_inter _ _ M.position_injective, hsecond]
        exact ⟨hxfirst, by simpa only [Finset.coe_image] using hx.2⟩
      have hinter : (s ∩ T) ∩ t = s ∩ t := by
        ext v
        simp only [Finset.mem_inter]
        aesop
      rw [hinter] at hxsecond
      simpa only [Finset.coe_image] using hxsecond
    · intro x hx
      exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hx,
        convexHull_mono (Set.image_mono Finset.inter_subset_right) hx⟩

end TriangleMesh

namespace PlaneComplex

variable (K : PlaneComplex)

 
def cellCarrier (s : Finset K.Vertex) : Set Plane :=
  convexHull ℝ (K.position '' s)

 
def support : Set Plane :=
  ⋃ s ∈ K.simplexes, K.cellCarrier s

theorem cellCarrier_subset_support {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    K.cellCarrier s ⊆ K.support :=
  Set.subset_biUnion_of_mem hs

theorem isCompact_cellCarrier (s : Finset K.Vertex) : IsCompact (K.cellCarrier s) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (s.finite_toSet.image K.position)

 
theorem isCompact_support : IsCompact K.support :=
  K.simplexes.finite_toSet.isCompact_biUnion fun s _ => K.isCompact_cellCarrier s

 
noncomputable def mapAffineEquiv (e : Plane ≃ᵃ[ℝ] Plane) : PlaneComplex where
  Vertex := K.Vertex
  position := e ∘ K.position
  position_injective := e.injective.comp K.position_injective
  simplexes := K.simplexes
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := K.card_le_three
  down_closed := K.down_closed
  affineIndependent := by
    intro s hs
    exact (K.affineIndependent s hs).map' e.toAffineMap e.injective
  face_inter := by
    intro s hs t ht
    have hinter := K.face_inter s hs t ht
    simp only [Function.comp_apply, ← Set.image_image]
    change convexHull ℝ (e.toAffineMap '' (K.position '' (s : Set K.Vertex))) ∩
        convexHull ℝ (e.toAffineMap '' (K.position '' (t : Set K.Vertex))) =
      convexHull ℝ
        (e.toAffineMap '' (K.position '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex)))
    rw [← e.toAffineMap.image_convexHull, ← e.toAffineMap.image_convexHull,
      ← e.toAffineMap.image_convexHull]
    rw [← Set.image_inter (f := e.toAffineMap) e.injective, hinter]

@[simp] theorem mapAffineEquiv_simplexes (e : Plane ≃ᵃ[ℝ] Plane) :
    (K.mapAffineEquiv e).simplexes = K.simplexes := rfl

theorem mapAffineEquiv_cellCarrier (e : Plane ≃ᵃ[ℝ] Plane)
    (s : Finset K.Vertex) :
    (K.mapAffineEquiv e).cellCarrier s = e '' K.cellCarrier s := by
  change convexHull ℝ ((e ∘ K.position) '' (s : Set K.Vertex)) =
    e '' convexHull ℝ (K.position '' (s : Set K.Vertex))
  rw [Set.image_comp]
  exact (e.toAffineMap.image_convexHull _).symm

theorem mapAffineEquiv_support (e : Plane ≃ᵃ[ℝ] Plane) :
    (K.mapAffineEquiv e).support = e '' K.support := by
  change (⋃ s ∈ K.simplexes, (K.mapAffineEquiv e).cellCarrier s) =
    e '' ⋃ s ∈ K.simplexes, K.cellCarrier s
  simp only [K.mapAffineEquiv_cellCarrier e, Set.image_iUnion]

 
def cells : Finset (Finset K.Vertex) :=
  K.simplexes.filter fun s => s.card = 3

 
def edges : Finset (Finset K.Vertex) :=
  K.simplexes.filter fun s => s.card = 2

 
noncomputable def oneSkeleton : PlaneComplex where
  Vertex := K.Vertex
  position := K.position
  position_injective := K.position_injective
  simplexes := K.simplexes.filter fun s => s.card ≤ 2
  nonempty_of_mem := by
    intro s hs
    exact K.nonempty_of_mem s (Finset.mem_filter.mp hs).1
  card_le_three := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2.trans (by omega)
  down_closed := by
    intro s hs t hts ht
    apply Finset.mem_filter.mpr
    exact ⟨K.down_closed s (Finset.mem_filter.mp hs).1 t hts ht,
      (Finset.card_le_card hts).trans (Finset.mem_filter.mp hs).2⟩
  affineIndependent := by
    intro s hs
    exact K.affineIndependent s (Finset.mem_filter.mp hs).1
  face_inter := by
    intro s hs t ht
    exact K.face_inter s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1

@[simp] theorem mem_oneSkeleton_simplexes {s : Finset K.Vertex} :
    s ∈ K.oneSkeleton.simplexes ↔ s ∈ K.simplexes ∧ s.card ≤ 2 := by
  classical
  exact Finset.mem_filter

@[simp] theorem oneSkeleton_position : K.oneSkeleton.position = K.position := rfl

@[simp] theorem oneSkeleton_cellCarrier (s : Finset K.Vertex) :
    K.oneSkeleton.cellCarrier s = K.cellCarrier s := rfl


noncomputable def subordinateTo (L K : PlaneComplex) : PlaneComplex := by
  classical
  exact {
    Vertex := L.Vertex
    position := L.position
    position_injective := L.position_injective
    simplexes := L.simplexes.filter fun s =>
      ∃ t ∈ K.simplexes, L.cellCarrier s ⊆ K.cellCarrier t
    nonempty_of_mem := by
      intro s hs
      exact L.nonempty_of_mem s (Finset.mem_filter.mp hs).1
    card_le_three := by
      intro s hs
      exact L.card_le_three s (Finset.mem_filter.mp hs).1
    down_closed := by
      intro s hs u hus hu
      obtain ⟨hsL, t, htK, hst⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_filter.mpr
      refine ⟨L.down_closed s hsL u hus hu, t, htK, ?_⟩
      exact (convexHull_mono (Set.image_mono hus)).trans hst
    affineIndependent := by
      intro s hs
      exact L.affineIndependent s (Finset.mem_filter.mp hs).1
    face_inter := by
      intro s hs t ht
      exact L.face_inter s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 }


@[simp] theorem subordinateTo_position (L K : PlaneComplex) :
    (L.subordinateTo K).position = L.position := rfl

@[simp] theorem subordinateTo_cellCarrier (L K : PlaneComplex) (s : Finset L.Vertex) :
    (L.subordinateTo K).cellCarrier s = L.cellCarrier s := rfl


noncomputable def restrictToSet (K : PlaneComplex) (A : Set Plane) : PlaneComplex := by
  classical
  exact {
    Vertex := K.Vertex
    position := K.position
    position_injective := K.position_injective
    simplexes := K.simplexes.filter fun s => K.cellCarrier s ⊆ A
    nonempty_of_mem := fun s hs => K.nonempty_of_mem s (Finset.mem_filter.mp hs).1
    card_le_three := fun s hs => K.card_le_three s (Finset.mem_filter.mp hs).1
    down_closed := by
      intro s hs t hts ht
      obtain ⟨hsK, hsA⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_filter.mpr
      exact ⟨K.down_closed s hsK t hts ht,
        (convexHull_mono (Set.image_mono hts)).trans hsA⟩
    affineIndependent := fun s hs => K.affineIndependent s (Finset.mem_filter.mp hs).1
    face_inter := fun s hs t ht =>
      K.face_inter s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 }

@[simp] theorem mem_restrictToSet_simplexes_iff (K : PlaneComplex) (A : Set Plane)
    {s : Finset K.Vertex} :
    s ∈ (K.restrictToSet A).simplexes ↔ s ∈ K.simplexes ∧ K.cellCarrier s ⊆ A := by
  classical
  exact Finset.mem_filter

@[simp] theorem restrictToSet_cellCarrier (K : PlaneComplex) (A : Set Plane)
    (s : Finset K.Vertex) :
    (K.restrictToSet A).cellCarrier s = K.cellCarrier s := rfl


def IsPure2 : Prop :=
  ∀ s ∈ K.simplexes, ∃ t ∈ K.simplexes, s ⊆ t ∧ t.card = 3

end PlaneComplex

namespace TriangleMesh

variable (M : TriangleMesh)

theorem toPlaneComplex_support :
    M.toPlaneComplex.support = ⋃ t ∈ M.triangles,
      convexHull ℝ (M.position '' (t : Set M.Vertex)) := by
  ext x
  rw [PlaneComplex.support]
  simp only [toPlaneComplex, PlaneComplex.cellCarrier, Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
    exact ⟨t, ht, convexHull_mono (Set.image_mono hst) hxs⟩
  · rintro ⟨t, ht, hxt⟩
    refine ⟨t, ?_, hxt⟩
    exact M.mem_faces_iff.mpr ⟨Finset.card_pos.mp (by rw [M.card_triangle t ht]; omega),
      t, ht, subset_rfl⟩

theorem eraseTriangle_support_subset (t : Finset M.Vertex) :
    (M.eraseTriangle t).toPlaneComplex.support ⊆ M.toPlaneComplex.support := by
  rw [TriangleMesh.toPlaneComplex_support, TriangleMesh.toPlaneComplex_support]
  intro p hp
  simp only [eraseTriangle_triangles, Set.mem_iUnion] at hp ⊢
  obtain ⟨s, hs, hps⟩ := hp
  obtain ⟨_, hsM⟩ := Finset.mem_erase.mp hs
  exact ⟨s, hsM, hps⟩



theorem support_eq_eraseTriangle_union_triangleCarrier {t : Finset M.Vertex}
    (ht : t ∈ M.triangles) :
    M.toPlaneComplex.support =
      (M.eraseTriangle t).toPlaneComplex.support ∪
        convexHull ℝ (M.position '' (t : Set M.Vertex)) := by
  rw [TriangleMesh.toPlaneComplex_support, TriangleMesh.toPlaneComplex_support]
  ext p
  simp only [eraseTriangle_triangles, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨s, hs, hps⟩
    by_cases hst : s = t
    · exact Or.inr (hst ▸ hps)
    · exact Or.inl ⟨s, Finset.mem_erase.mpr ⟨hst, hs⟩, hps⟩
  · rintro (⟨s, hs, hps⟩ | hpt)
    · exact ⟨s, (Finset.mem_erase.mp hs).2, hps⟩
    · exact ⟨t, ht, hpt⟩

theorem single_support (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) :
    (single p hp).toPlaneComplex.support = convexHull ℝ (Set.range p) := by
  rw [toPlaneComplex_support]
  ext x
  simp only [Set.mem_iUnion]
  unfold single
  constructor
  · rintro ⟨t, ht, hxt⟩
    change t ∈ ({Finset.univ} : Finset (Finset (Fin 3))) at ht
    have ht' : t = Finset.univ := Finset.mem_singleton.mp ht
    subst t
    change x ∈ convexHull ℝ
      (p '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))) at hxt
    simpa using hxt
  · intro hx
    refine ⟨Finset.univ, ?_, ?_⟩
    · change (Finset.univ : Finset (Fin 3)) ∈
        ({Finset.univ} : Finset (Finset (Fin 3)))
      exact Finset.mem_singleton_self _
    · change x ∈ convexHull ℝ
        (p '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)))
      simpa using hx

theorem toPlaneComplex_isPure2 : M.toPlaneComplex.IsPure2 := by
  intro s hs
  obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
  exact ⟨t, M.mem_faces_iff.mpr ⟨Finset.card_pos.mp (by rw [M.card_triangle t ht]; omega),
      t, ht, subset_rfl⟩, hst, M.card_triangle t ht⟩


theorem mapAffineEquiv_support (e : Plane ≃ᵃ[ℝ] Plane) :
    (M.mapAffineEquiv e).toPlaneComplex.support = e '' M.toPlaneComplex.support := by
  rw [toPlaneComplex_support, toPlaneComplex_support]
  change (⋃ t ∈ M.triangles,
      convexHull ℝ ((fun a : M.Vertex => e (M.position a)) '' (t : Set M.Vertex))) =
    e '' (⋃ t ∈ M.triangles, convexHull ℝ (M.position '' (t : Set M.Vertex)))
  have hcarrier (t : Finset M.Vertex) :
      convexHull ℝ ((fun a : M.Vertex => e (M.position a)) '' (t : Set M.Vertex)) =
        e '' convexHull ℝ (M.position '' (t : Set M.Vertex)) := by
    have himage : (fun a : M.Vertex => e (M.position a)) '' (t : Set M.Vertex) =
        e '' (M.position '' (t : Set M.Vertex)) := by
      exact (Set.image_image e M.position (t : Set M.Vertex)).symm
    rw [himage]
    change convexHull ℝ (e.toAffineMap '' (M.position '' (t : Set M.Vertex))) =
      e.toAffineMap '' convexHull ℝ (M.position '' (t : Set M.Vertex))
    exact (e.toAffineMap.image_convexHull _).symm
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨t, ht, hxt⟩
    rw [hcarrier] at hxt
    obtain ⟨y, hyt, rfl⟩ := hxt
    exact ⟨y, ⟨t, ht, hyt⟩, rfl⟩
  · rintro ⟨y, ⟨t, ht, hyt⟩, rfl⟩
    exact ⟨t, ht, by rw [hcarrier]; exact ⟨y, hyt, rfl⟩⟩

 
theorem reindex_support {V' : Type} [Fintype V'] [DecidableEq V']
    (position' : V' → Plane) (hposition_injective : Function.Injective position')
    (e : M.Vertex ↪ V') (hposition : ∀ v, position' (e v) = M.position v) :
    (M.reindex position' hposition_injective e hposition).toPlaneComplex.support =
      M.toPlaneComplex.support := by
  rw [toPlaneComplex_support, toPlaneComplex_support]
  change (⋃ t ∈ M.triangles.image fun s => s.map e,
      convexHull ℝ (position' '' (t : Set V'))) =
    ⋃ s ∈ M.triangles, convexHull ℝ (M.position '' (s : Set M.Vertex))
  have himage (s : Finset M.Vertex) :
      position' '' ((s.map e : Finset V') : Set V') = M.position '' (s : Set M.Vertex) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro ⟨v', ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, (hposition v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e v, ⟨v, hv, rfl⟩, hposition v⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨s, hs, by rw [← himage]; exact hxt⟩
  · rintro ⟨s, hs, hxs⟩
    exact ⟨s.map e, Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      by rw [himage]; exact hxs⟩

end TriangleMesh

namespace PlaneComplex

variable (K : PlaneComplex)



def Subdivides (K' K : PlaneComplex) : Prop :=
  K'.support = K.support ∧
    ∀ s' ∈ K'.simplexes, ∃ s ∈ K.simplexes, K'.cellCarrier s' ⊆ K.cellCarrier s

theorem Subdivides.refl (K : PlaneComplex) : K.Subdivides K :=
  ⟨rfl, fun s hs => ⟨s, hs, subset_rfl⟩⟩

theorem Subdivides.trans {K₂ K₁ K₀ : PlaneComplex}
    (h₂₁ : K₂.Subdivides K₁) (h₁₀ : K₁.Subdivides K₀) :
    K₂.Subdivides K₀ := by
  constructor
  · exact h₂₁.1.trans h₁₀.1
  · intro s hs
    obtain ⟨t, ht, hst⟩ := h₂₁.2 s hs
    obtain ⟨u, hu, htu⟩ := h₁₀.2 t ht
    exact ⟨u, hu, hst.trans htu⟩

theorem Subdivides.mapAffineEquiv {K' K : PlaneComplex} (h : K'.Subdivides K)
    (e : Plane ≃ᵃ[ℝ] Plane) :
    (K'.mapAffineEquiv e).Subdivides (K.mapAffineEquiv e) := by
  constructor
  · rw [K'.mapAffineEquiv_support, K.mapAffineEquiv_support, h.1]
  · intro s hs
    change s ∈ K'.simplexes at hs
    obtain ⟨t, ht, hst⟩ := h.2 s hs
    refine ⟨t, ht, ?_⟩
    exact (K'.mapAffineEquiv_cellCarrier e s).trans_le
      ((Set.image_mono hst).trans_eq (K.mapAffineEquiv_cellCarrier e t).symm)


end PlaneComplex

 
def IsAffineOn (f : Plane → Plane) (A : Set Plane) : Prop :=
  ∃ g : Plane →ᵃ[ℝ] Plane, Set.EqOn f g A


def IsPLOn (K : PlaneComplex) (f : Plane → Plane) : Prop :=
  ∃ K' : PlaneComplex, K'.Subdivides K ∧
    ∀ s' ∈ K'.simplexes, IsAffineOn f (K'.cellCarrier s')


namespace IsAffineOn

 
theorem mono {f : Plane → Plane} {A B : Set Plane} (hf : IsAffineOn f A) (hBA : B ⊆ A) :
    IsAffineOn f B := by
  obtain ⟨g, hfg⟩ := hf
  exact ⟨g, hfg.mono hBA⟩



theorem comp {f g : Plane → Plane} {A B : Set Plane}
    (hg : IsAffineOn g B) (hf : IsAffineOn f A) (hmap : Set.MapsTo f A B) :
    IsAffineOn (g ∘ f) A := by
  obtain ⟨F, hfF⟩ := hf
  obtain ⟨G, hgG⟩ := hg
  refine ⟨G.comp F, fun x hx => ?_⟩
  change g (f x) = G (F x)
  rw [hfF hx, hgG (by rw [← hfF hx]; exact hmap hx)]

 
theorem continuousOn {f : Plane → Plane} {A : Set Plane} (hf : IsAffineOn f A) :
    ContinuousOn f A := by
  obtain ⟨g, hfg⟩ := hf
  exact g.continuous_of_finiteDimensional.continuousOn.congr fun x hx => hfg hx



theorem image_segment {f : Plane → Plane} {A : Set Plane} (hf : IsAffineOn f A)
    {x y : Plane} (hsegment : segment ℝ x y ⊆ A) :
    f '' segment ℝ x y = segment ℝ (f x) (f y) := by
  obtain ⟨g, hfg⟩ := hf
  calc
    f '' segment ℝ x y = g '' segment ℝ x y :=
      Set.image_congr fun z hz => hfg (hsegment hz)
    _ = segment ℝ (g x) (g y) := _root_.image_segment ℝ g x y
    _ = segment ℝ (f x) (f y) := by
      rw [hfg (hsegment (left_mem_segment ℝ x y)),
        hfg (hsegment (right_mem_segment ℝ x y))]

 
theorem image_convexHull {f : Plane → Plane} {A : Set Plane}
    (hf : IsAffineOn f (convexHull ℝ A)) :
    convexHull ℝ (f '' A) = f '' convexHull ℝ A := by
  obtain ⟨g, hfg⟩ := hf
  have himageA : f '' A = g '' A := Set.image_congr fun x hx =>
    hfg (subset_convexHull ℝ A hx)
  rw [himageA, ← g.image_convexHull]
  exact Set.image_congr fun x hx => (hfg hx).symm

end IsAffineOn

namespace IsPLOn


theorem continuousOn {K : PlaneComplex} {f : Plane → Plane} (hf : IsPLOn K f) :
    ContinuousOn f K.support := by
  obtain ⟨K', hsubdivision, haffine⟩ := hf
  rw [← hsubdivision.1]
  let carriers : K'.simplexes → Set Plane := fun s => K'.cellCarrier s.1
  have hlocal : LocallyFinite carriers := locallyFinite_of_finite carriers
  have hclosed : ∀ s, IsClosed (carriers s) := fun s =>
    (K'.isCompact_cellCarrier s.1).isClosed
  have hcontinuous : ∀ s, ContinuousOn f (carriers s) := fun s =>
    (haffine s.1 s.2).continuousOn
  have hglued := hlocal.continuousOn_iUnion hclosed hcontinuous
  simpa only [PlaneComplex.support, carriers, Set.iUnion_subtype] using hglued


end IsPLOn

namespace PlaneComplex

variable (K : PlaneComplex)

theorem mem_simplexes_of_mem_cells {t : Finset K.Vertex} (ht : t ∈ K.cells) :
    t ∈ K.simplexes :=
  (Finset.mem_filter.mp ht).1

theorem card_of_mem_cells {t : Finset K.Vertex} (ht : t ∈ K.cells) : t.card = 3 :=
  (Finset.mem_filter.mp ht).2

 
noncomputable def baryEval (x : K.Vertex → ℝ) : Plane :=
  ∑ v, x v • K.position v

theorem continuous_baryEval :
    Continuous fun x : K.Vertex → ℝ => K.baryEval x := by
  unfold baryEval
  exact continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

theorem baryEval_eq_sum_of_support {x : K.Vertex → ℝ} {t : Finset K.Vertex}
    (hsupp : ∀ v ∉ t, x v = 0) :
    K.baryEval x = ∑ v ∈ t, x v • K.position v :=
  (Finset.sum_subset (Finset.subset_univ t)
    (fun v _ hv => by rw [hsupp v hv, zero_smul])).symm

theorem sum_eq_sum_of_support {x : K.Vertex → ℝ} {t : Finset K.Vertex}
    (hsupp : ∀ v ∉ t, x v = 0) :
    ∑ v, x v = ∑ v ∈ t, x v :=
  (Finset.sum_subset (Finset.subset_univ t) (fun v _ hv => hsupp v hv)).symm

 
theorem baryEval_mem_cellCarrier {x : K.Vertex → ℝ} {t : Finset K.Vertex}
    (hsupp : ∀ v ∉ t, x v = 0) (h0 : ∀ v, 0 ≤ x v) (h1 : ∑ v, x v = 1) :
    K.baryEval x ∈ K.cellCarrier t := by
  have hsum_t : ∑ v ∈ t, x v = 1 := by
    rw [← K.sum_eq_sum_of_support hsupp]
    exact h1
  rw [K.baryEval_eq_sum_of_support hsupp, cellCarrier,
    ← Finset.centerMass_eq_of_sum_1 _ _ hsum_t]
  exact Finset.centerMass_mem_convexHull t (fun v _ => h0 v) (by rw [hsum_t]; norm_num)
    (fun v hv => Set.mem_image_of_mem _ hv)

 
theorem exists_weights_of_mem_cellCarrier {p : Plane} {t : Finset K.Vertex}
    (hp : p ∈ K.cellCarrier t) :
    ∃ x : K.Vertex → ℝ, (∀ v ∉ t, x v = 0) ∧ (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
      K.baryEval x = p := by
  classical
  rw [cellCarrier, ← Finset.coe_image, Finset.convexHull_eq] at hp
  obtain ⟨w, hw0, hw1, hwp⟩ := hp
  have himg : ∀ g : Plane → ℝ, ∑ q ∈ t.image K.position, g q = ∑ v ∈ t, g (K.position v) :=
    fun g => Finset.sum_image fun v _ v' _ h => K.position_injective h
  refine ⟨fun v => if v ∈ t then w (K.position v) else 0, fun v hv => by simp [hv], ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ t
    · simpa [hv] using hw0 _ (Finset.mem_image_of_mem _ hv)
    · simp [hv]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, ← himg]
    exact hw1
  · have hsupp : ∀ v ∉ t, (fun v => if v ∈ t then w (K.position v) else 0) v = 0 :=
      fun v hv => by simp [hv]
    rw [K.baryEval_eq_sum_of_support hsupp]
    have hite : ∑ v ∈ t, (if v ∈ t then w (K.position v) else 0) • K.position v =
        ∑ v ∈ t, w (K.position v) • K.position v :=
      Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
    have himg2 : ∑ q ∈ t.image K.position, w q • q =
        ∑ v ∈ t, w (K.position v) • K.position v :=
      Finset.sum_image fun v _ v' _ h => K.position_injective h
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hwp
    simp only [id_eq] at hwp
    rw [hite, ← himg2]
    exact hwp

 
theorem baryEval_injOn_face {t : Finset K.Vertex} (ht : t ∈ K.simplexes)
    {x y : K.Vertex → ℝ}
    (hx : ∀ v ∉ t, x v = 0) (hy : ∀ v ∉ t, y v = 0)
    (hx1 : ∑ v, x v = 1) (hy1 : ∑ v, y v = 1)
    (heq : K.baryEval x = K.baryEval y) : x = y := by
  classical
  have hAI := K.affineIndependent t ht
  have hx1' : ∑ v : ↥t, x v.1 = 1 := by
    rw [Finset.sum_coe_sort t (fun v => x v), ← K.sum_eq_sum_of_support hx]
    exact hx1
  have hy1' : ∑ v : ↥t, y v.1 = 1 := by
    rw [Finset.sum_coe_sort t (fun v => y v), ← K.sum_eq_sum_of_support hy]
    exact hy1
  have hxcomb : Finset.univ.affineCombination ℝ (fun v : ↥t => K.position v)
      (fun v : ↥t => x v.1) = K.baryEval x := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hx1',
      K.baryEval_eq_sum_of_support hx, ← Finset.sum_coe_sort t (fun v => x v • K.position v)]
  have hycomb : Finset.univ.affineCombination ℝ (fun v : ↥t => K.position v)
      (fun v : ↥t => y v.1) = K.baryEval y := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hy1',
      K.baryEval_eq_sum_of_support hy, ← Finset.sum_coe_sort t (fun v => y v • K.position v)]
  have hind := hAI.indicator_eq_of_affineCombination_eq Finset.univ Finset.univ _ _ hx1' hy1'
    (by rw [hxcomb, hycomb, heq])
  funext v
  by_cases hv : v ∈ t
  · have := congrFun hind ⟨v, hv⟩
    simpa using this
  · rw [hx v hv, hy v hv]

end PlaneComplex



noncomputable def PlaneComplex.realizationHomeomorph (K : PlaneComplex) (hpure : K.IsPure2) :
    GeometricRealization K.Vertex K.cells ≃ₜ K.support := by
  classical
  have hmem : ∀ x : GeometricRealization K.Vertex K.cells, K.baryEval x.1 ∈ K.support := by
    rintro ⟨x, ⟨h0, h1⟩, t, ht, hsupp⟩
    exact Set.mem_biUnion (K.mem_simplexes_of_mem_cells ht)
      (K.baryEval_mem_cellCarrier hsupp h0 h1)
  let φ : GeometricRealization K.Vertex K.cells → K.support :=
    fun x => ⟨K.baryEval x.1, hmem x⟩
  have hcont : Continuous φ :=
    Continuous.subtype_mk (K.continuous_baryEval.comp continuous_subtype_val) _
  have hinj : Function.Injective φ := by
    rintro ⟨x, ⟨hx0, hx1⟩, t, ht, hxsupp⟩ ⟨y, ⟨hy0, hy1⟩, u, hu, hysupp⟩ heqφ
    have heval : K.baryEval x = K.baryEval y := congrArg Subtype.val heqφ
    have hpx := K.baryEval_mem_cellCarrier hxsupp hx0 hx1
    have hpy := K.baryEval_mem_cellCarrier hysupp hy0 hy1
    have hpint : K.baryEval x ∈ K.cellCarrier (t ∩ u) := by
      have hfi := K.face_inter t (K.mem_simplexes_of_mem_cells ht) u
        (K.mem_simplexes_of_mem_cells hu)
      have : K.baryEval x ∈
          convexHull ℝ (K.position '' t) ∩ convexHull ℝ (K.position '' u) :=
        ⟨hpx, by rw [heval]; exact hpy⟩
      rw [hfi] at this
      exact this
    obtain ⟨z, hzsupp, hz0, hz1, hzeval⟩ := K.exists_weights_of_mem_cellCarrier hpint
    have hzt : ∀ v ∉ t, z v = 0 := fun v hv =>
      hzsupp v fun hmem => hv (Finset.mem_of_mem_inter_left hmem)
    have hzu : ∀ v ∉ u, z v = 0 := fun v hv =>
      hzsupp v fun hmem => hv (Finset.mem_of_mem_inter_right hmem)
    have hxz : x = z := K.baryEval_injOn_face (K.mem_simplexes_of_mem_cells ht)
      hxsupp hzt hx1 hz1 (by rw [hzeval])
    have hyz : y = z := K.baryEval_injOn_face (K.mem_simplexes_of_mem_cells hu)
      hysupp hzu hy1 hz1 (by rw [hzeval, ← heval])
    exact Subtype.ext (hxz.trans hyz.symm)
  have hsurj : Function.Surjective φ := by
    rintro ⟨p, hp⟩
    rw [PlaneComplex.support, Set.mem_iUnion₂] at hp
    obtain ⟨σ, hσ, hpσ⟩ := hp
    obtain ⟨t, ht, hσt, htcard⟩ := hpure σ hσ
    have hpt : p ∈ K.cellCarrier t := by
      rw [PlaneComplex.cellCarrier] at hpσ ⊢
      exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hσt)) hpσ
    have htcells : t ∈ K.cells := Finset.mem_filter.mpr ⟨ht, htcard⟩
    obtain ⟨x, hxsupp, hx0, hx1, hxeval⟩ := K.exists_weights_of_mem_cellCarrier hpt
    exact ⟨⟨x, ⟨hx0, hx1⟩, t, htcells, hxsupp⟩, Subtype.ext hxeval⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩) hcont

@[simp] theorem PlaneComplex.realizationHomeomorph_apply (K : PlaneComplex)
    (hpure : K.IsPure2) (x : GeometricRealization K.Vertex K.cells) :
    ((K.realizationHomeomorph hpure) x).1 = K.baryEval x.1 := rfl


end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.AmbientHomeomorph -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

 
theorem coe_setCongr_apply {X : Type*} [TopologicalSpace X] {s t : Set X}
    (h : s = t) (z : s) : ((Homeomorph.setCongr h z : t) : X) = z := by
  subst t
  rfl

namespace TriangleMesh

variable (M : TriangleMesh)



noncomputable def repositionHomeomorph (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex))) :
    M.toPlaneComplex.support ≃ₜ
      (M.reposition position' hposition_injective haffineIndependent
        htriangle_inter).toPlaneComplex.support :=
  (M.toPlaneComplex.realizationHomeomorph M.toPlaneComplex_isPure2).symm.trans
    ((M.reposition position' hposition_injective haffineIndependent
      htriangle_inter).toPlaneComplex.realizationHomeomorph
        (M.reposition position' hposition_injective haffineIndependent
          htriangle_inter).toPlaneComplex_isPure2)

@[simp] theorem repositionHomeomorph_apply_realization (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (x : GeometricRealization M.toPlaneComplex.Vertex M.toPlaneComplex.cells) :
    M.repositionHomeomorph position' hposition_injective haffineIndependent htriangle_inter
        (M.toPlaneComplex.realizationHomeomorph M.toPlaneComplex_isPure2 x) =
      (M.reposition position' hposition_injective haffineIndependent
        htriangle_inter).toPlaneComplex.realizationHomeomorph
          (M.reposition position' hposition_injective haffineIndependent
            htriangle_inter).toPlaneComplex_isPure2 x := by
  exact congrArg
    ((M.reposition position' hposition_injective haffineIndependent
      htriangle_inter).toPlaneComplex.realizationHomeomorph
        (M.reposition position' hposition_injective haffineIndependent
          htriangle_inter).toPlaneComplex_isPure2)
    ((M.toPlaneComplex.realizationHomeomorph M.toPlaneComplex_isPure2).symm_apply_apply x)

theorem coe_repositionHomeomorph_apply_realization (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (x : GeometricRealization M.toPlaneComplex.Vertex M.toPlaneComplex.cells) :
    (M.repositionHomeomorph position' hposition_injective haffineIndependent htriangle_inter
        (M.toPlaneComplex.realizationHomeomorph M.toPlaneComplex_isPure2 x) : Plane) =
      (M.reposition position' hposition_injective haffineIndependent
        htriangle_inter).toPlaneComplex.baryEval x.1 := by
  exact congrArg Subtype.val (M.repositionHomeomorph_apply_realization position'
    hposition_injective haffineIndependent htriangle_inter x)

theorem coe_repositionHomeomorph_apply (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (z : M.toPlaneComplex.support) :
    (M.repositionHomeomorph position' hposition_injective haffineIndependent
        htriangle_inter z : Plane) =
      (M.reposition position' hposition_injective haffineIndependent
        htriangle_inter).toPlaneComplex.baryEval
          ((M.toPlaneComplex.realizationHomeomorph M.toPlaneComplex_isPure2).symm z).1 := by
  let x := (M.toPlaneComplex.realizationHomeomorph M.toPlaneComplex_isPure2).symm z
  have hz : z = M.toPlaneComplex.realizationHomeomorph M.toPlaneComplex_isPure2 x := by
    exact
      (M.toPlaneComplex.realizationHomeomorph M.toPlaneComplex_isPure2).apply_symm_apply z |>.symm
  change (M.repositionHomeomorph position' hposition_injective haffineIndependent
      htriangle_inter z : Plane) =
    (M.reposition position' hposition_injective haffineIndependent
      htriangle_inter).toPlaneComplex.baryEval x.1
  rw [hz, repositionHomeomorph_apply_realization]
  rfl

theorem coe_repositionHomeomorph_trans_setCongr_apply
    (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (hsupport :
      (M.reposition position' hposition_injective haffineIndependent
        htriangle_inter).toPlaneComplex.support = M.toPlaneComplex.support)
    (z : M.toPlaneComplex.support) :
    (((M.repositionHomeomorph position' hposition_injective haffineIndependent
        htriangle_inter).trans (Homeomorph.setCongr hsupport)) z : Plane) =
      (M.reposition position' hposition_injective haffineIndependent
        htriangle_inter).toPlaneComplex.baryEval
          ((M.toPlaneComplex.realizationHomeomorph M.toPlaneComplex_isPure2).symm z).1 := by
  exact M.coe_repositionHomeomorph_apply position' hposition_injective haffineIndependent
    htriangle_inter z

end TriangleMesh

 
noncomputable def extendHomeomorphByIdentity {P : Set Plane} (hP : IsClosed P)
    (e : P ≃ₜ P)
    (hfrontier : ∀ x (hx : x ∈ frontier P), (e ⟨x, hP.frontier_subset hx⟩).1 = x) :
    Plane ≃ₜ Plane := by
  classical
  let f : Plane → Plane := fun x => if hx : x ∈ P then (e ⟨x, hx⟩).1 else x
  let g : Plane → Plane := fun x => if hx : x ∈ P then (e.symm ⟨x, hx⟩).1 else x
  have hgf : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ P
    · simp [f, g, hx]
    · simp [f, g, hx]
  have hfg : Function.RightInverse g f := by
    intro x
    by_cases hx : x ∈ P
    · simp [f, g, hx]
    · simp [f, g, hx]
  have hfrontierSymm :
      ∀ x (hx : x ∈ frontier P), (e.symm ⟨x, hP.frontier_subset hx⟩).1 = x := by
    intro x hx
    have he : e ⟨x, hP.frontier_subset hx⟩ = ⟨x, hP.frontier_subset hx⟩ := by
      apply Subtype.ext
      exact hfrontier x hx
    have := congrArg Subtype.val (e.symm_apply_eq.mpr he.symm)
    exact this
  have hfContinuousOn : ContinuousOn f P := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun x : P => (e x).1 :=
      continuous_subtype_val.comp e.continuous
    convert hcont using 1
    funext x
    simp [f, x.property]
  have hgContinuousOn : ContinuousOn g P := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun x : P => (e.symm x).1 :=
      continuous_subtype_val.comp e.symm.continuous
    convert hcont using 1
    funext x
    simp [g, x.property]
  have hfContinuous : Continuous f := by
    have hpaste : Set.piecewise P f id = f := by
      funext x
      by_cases hx : x ∈ P <;> simp [Set.piecewise, f, hx]
    rw [← hpaste]
    apply continuous_piecewise
    · intro x hx
      have hxP := hP.frontier_subset hx
      simp [f, hxP, hfrontier x hx]
    · simpa [hP.closure_eq] using hfContinuousOn
    · exact continuous_id.continuousOn
  have hgContinuous : Continuous g := by
    have hpaste : Set.piecewise P g id = g := by
      funext x
      by_cases hx : x ∈ P <;> simp [Set.piecewise, g, hx]
    rw [← hpaste]
    apply continuous_piecewise
    · intro x hx
      have hxP := hP.frontier_subset hx
      simp [g, hxP, hfrontierSymm x hx]
    · simpa [hP.closure_eq] using hgContinuousOn
    · exact continuous_id.continuousOn
  exact
    { toEquiv := Equiv.mk f g hgf hfg
      continuous_toFun := hfContinuous
      continuous_invFun := hgContinuous }

theorem extendHomeomorphByIdentity_apply_mem {P : Set Plane} (hP : IsClosed P)
    (e : P ≃ₜ P)
    (hfrontier : ∀ x (hx : x ∈ frontier P), (e ⟨x, hP.frontier_subset hx⟩).1 = x)
    {x : Plane} (hx : x ∈ P) :
    extendHomeomorphByIdentity hP e hfrontier x = (e ⟨x, hx⟩).1 := by
  classical
  simp [extendHomeomorphByIdentity, hx]

theorem extendHomeomorphByIdentity_apply_not_mem {P : Set Plane} (hP : IsClosed P)
    (e : P ≃ₜ P)
    (hfrontier : ∀ x (hx : x ∈ frontier P), (e ⟨x, hP.frontier_subset hx⟩).1 = x)
    {x : Plane} (hx : x ∉ P) :
    extendHomeomorphByIdentity hP e hfrontier x = x := by
  classical
  simp [extendHomeomorphByIdentity, hx]

namespace TriangleMesh

variable (M : TriangleMesh)



noncomputable def ambientRepositionHomeomorph (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (hsupport :
      (M.reposition position' hposition_injective haffineIndependent
        htriangle_inter).toPlaneComplex.support = M.toPlaneComplex.support)
    (hfrontier : ∀ x (hx : x ∈ frontier M.toPlaneComplex.support),
      (((M.repositionHomeomorph position' hposition_injective haffineIndependent
        htriangle_inter).trans (Homeomorph.setCongr hsupport))
          ⟨x, M.toPlaneComplex.isCompact_support.isClosed.frontier_subset hx⟩).1 = x) :
    Plane ≃ₜ Plane :=
  extendHomeomorphByIdentity M.toPlaneComplex.isCompact_support.isClosed
    ((M.repositionHomeomorph position' hposition_injective haffineIndependent
      htriangle_inter).trans (Homeomorph.setCongr hsupport)) hfrontier

theorem ambientRepositionHomeomorph_eqOn_compl (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (hsupport :
      (M.reposition position' hposition_injective haffineIndependent
        htriangle_inter).toPlaneComplex.support = M.toPlaneComplex.support)
    (hfrontier : ∀ x (hx : x ∈ frontier M.toPlaneComplex.support),
      (((M.repositionHomeomorph position' hposition_injective haffineIndependent
        htriangle_inter).trans (Homeomorph.setCongr hsupport))
          ⟨x, M.toPlaneComplex.isCompact_support.isClosed.frontier_subset hx⟩).1 = x) :
    Set.EqOn
      (M.ambientRepositionHomeomorph position' hposition_injective haffineIndependent
        htriangle_inter hsupport hfrontier)
      id M.toPlaneComplex.supportᶜ := by
  intro x hx
  exact extendHomeomorphByIdentity_apply_not_mem _ _ _ hx

end TriangleMesh

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.LineSubdivision -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

 
noncomputable def affineBasisOfTriangle (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) :
    AffineBasis (Fin 3) ℝ Plane where
  toFun := p
  ind' := hp
  tot' := (hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by
    simp [Plane])

 
noncomputable def triangleAffineEquiv (p q : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) : Plane ≃ᵃ[ℝ] Plane :=
  let bp := affineBasisOfTriangle p hp
  let bq := affineBasisOfTriangle q hq
  AffineEquiv.ofLinearEquiv
    ((bp.basisOf 0).equiv (bq.basisOf 0) (Equiv.refl _)) (p 0) (q 0)

@[simp] theorem triangleAffineEquiv_apply (p q : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) (i : Fin 3) :
    triangleAffineEquiv p q hp hq (p i) = q i := by
  fin_cases i
  · simp [triangleAffineEquiv]
  · change ((affineBasisOfTriangle p hp).basisOf 0).equiv
        ((affineBasisOfTriangle q hq).basisOf 0) (Equiv.refl _)
          (p 1 - p 0) + q 0 = q 1
    let j : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
    have hpvec : p 1 - p 0 =
        (affineBasisOfTriangle p hp).basisOf 0 j := by
      have h := (affineBasisOfTriangle p hp).basisOf_apply 0 j
      change (affineBasisOfTriangle p hp).basisOf 0 j = p 1 - p 0 at h
      exact h.symm
    have hqvec : (affineBasisOfTriangle q hq).basisOf 0 j =
        q 1 - q 0 := by
      have h := (affineBasisOfTriangle q hq).basisOf_apply 0 j
      change (affineBasisOfTriangle q hq).basisOf 0 j = q 1 - q 0 at h
      exact h
    have hequiv := ((affineBasisOfTriangle p hp).basisOf 0).equiv_apply
      j ((affineBasisOfTriangle q hq).basisOf 0) (Equiv.refl _)
    rw [hpvec]
    rw [hequiv]
    simp only [Equiv.refl_apply]
    rw [hqvec]
    abel
  · change ((affineBasisOfTriangle p hp).basisOf 0).equiv
        ((affineBasisOfTriangle q hq).basisOf 0) (Equiv.refl _)
          (p 2 - p 0) + q 0 = q 2
    let j : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
    have hpvec : p 2 - p 0 =
        (affineBasisOfTriangle p hp).basisOf 0 j := by
      have h := (affineBasisOfTriangle p hp).basisOf_apply 0 j
      change (affineBasisOfTriangle p hp).basisOf 0 j = p 2 - p 0 at h
      exact h.symm
    have hqvec : (affineBasisOfTriangle q hq).basisOf 0 j =
        q 2 - q 0 := by
      have h := (affineBasisOfTriangle q hq).basisOf_apply 0 j
      change (affineBasisOfTriangle q hq).basisOf 0 j = q 2 - q 0 at h
      exact h
    have hequiv := ((affineBasisOfTriangle p hp).basisOf 0).equiv_apply
      j ((affineBasisOfTriangle q hq).basisOf 0) (Equiv.refl _)
    rw [hpvec]
    rw [hequiv]
    simp only [Equiv.refl_apply]
    rw [hqvec]
    abel

theorem triangleAffineEquiv_image_convexHull (p q : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) :
    triangleAffineEquiv p q hp hq '' convexHull ℝ (Set.range p) =
      convexHull ℝ (Set.range q) := by
  change (triangleAffineEquiv p q hp hq).toAffineMap '' convexHull ℝ (Set.range p) = _
  rw [(triangleAffineEquiv p q hp hq).toAffineMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (triangleAffineEquiv_apply p q hp hq i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p i, ⟨i, rfl⟩, triangleAffineEquiv_apply p q hp hq i⟩



theorem triangleAffineEquiv_apply_lineMap (p q : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q)
    (i j : Fin 3) (c : ℝ) :
    triangleAffineEquiv p q hp hq (AffineMap.lineMap (p i) (p j) c) =
      AffineMap.lineMap (q i) (q j) c := by
  let e := triangleAffineEquiv p q hp hq
  have h := AffineMap.apply_lineMap e.toAffineMap (p i) (p j) c
  change e (AffineMap.lineMap (p i) (p j) c) =
    AffineMap.lineMap (e (p i)) (e (p j)) c at h
  rw [h, triangleAffineEquiv_apply, triangleAffineEquiv_apply]

 
theorem affineIndependent_plane_triple_of_det_ne_zero {p₀ p₁ p₂ : Plane}
    (hdet : (p₁ - p₀) 0 * (p₂ - p₀) 1 - (p₁ - p₀) 1 * (p₂ - p₀) 0 ≠ 0) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert p₀ {p₁, p₂})).mp hcol
  obtain ⟨a, ha⟩ := hv p₁ (by simp)
  obtain ⟨b, hb⟩ := hv p₂ (by simp)
  have ha0 := congrArg (fun x : Plane => x 0) ha
  have ha1 := congrArg (fun x : Plane => x 1) ha
  have hb0 := congrArg (fun x : Plane => x 0) hb
  have hb1 := congrArg (fun x : Plane => x 1) hb
  apply hdet
  simp only [PiLp.sub_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at ha0 ha1 hb0 hb1 ⊢
  rw [ha0, ha1, hb0, hb1]
  ring



theorem convexHull_inter_affine_zero_of_nonneg (s : Finset Plane) (f : Plane →ᵃ[ℝ] ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    convexHull ℝ (s : Set Plane) ∩ {x | f x = 0} =
      convexHull ℝ ((s.filter fun x => f x = 0 : Finset Plane) : Set Plane) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hxconv, hxzero⟩
    obtain ⟨w, hw0, hw1, hwcenter⟩ := Finset.mem_convexHull.mp hxconv
    have hsumf : ∑ y ∈ s, w y * f y = 0 := by
      calc
        ∑ y ∈ s, w y * f y = s.affineCombination ℝ f w := by
          simpa only [smul_eq_mul] using
            (Finset.affineCombination_eq_linear_combination s f w hw1).symm
        _ = f (s.affineCombination ℝ id w) :=
          (s.map_affineCombination id w hw1 f).symm
        _ = f (s.centerMass w id) := by
          congr 1
          rw [Finset.affineCombination_eq_linear_combination s id w hw1,
            Finset.centerMass_eq_of_sum_1 s id hw1]
        _ = f x := by rw [hwcenter]
        _ = 0 := hxzero
    have hterm0 : ∀ y ∈ s, w y * f y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (hw0 y hy) (hf y hy)).mp hsumf
    have hwzero : ∀ y ∈ s, f y ≠ 0 → w y = 0 := by
      intro y hy hfy
      exact (mul_eq_zero.mp (hterm0 y hy)).resolve_right hfy
    let z := s.filter fun y => f y = 0
    have hzsub : z ⊆ s := Finset.filter_subset _ _
    have hsumz : ∑ y ∈ z, w y = 1 := by
      calc
        ∑ y ∈ z, w y = ∑ y ∈ s, w y := Finset.sum_subset hzsub fun y hy hynot =>
          hwzero y hy (by
            intro hfy
            apply hynot
            simp only [z, Finset.mem_filter, hy, hfy, and_self])
        _ = 1 := hw1
    apply Finset.mem_convexHull.mpr
    refine ⟨w, fun y hy => hw0 y (hzsub hy), hsumz, ?_⟩
    have hcenter : z.centerMass w id = s.centerMass w id := by
      rw [Finset.centerMass_eq_of_sum_1 z id hsumz,
        Finset.centerMass_eq_of_sum_1 s id hw1]
      exact Finset.sum_subset hzsub fun y hy hynot => by
        rw [hwzero y hy (by
          intro hfy
          apply hynot
          simp only [z, Finset.mem_filter, hy, hfy, and_self]), zero_smul]
    exact hcenter.trans hwcenter
  · apply convexHull_min
    · intro x hx
      have hx' := subset_convexHull ℝ (s : Set Plane)
        (show x ∈ s from (Finset.mem_filter.mp hx).1)
      exact ⟨hx', (Finset.mem_filter.mp hx).2⟩
    · exact (convex_convexHull ℝ (s : Set Plane)).inter
        ((convex_singleton (0 : ℝ)).affine_preimage f)


theorem convexHull_inter_of_affine_separation (s t u : Finset Plane)
    (f : Plane →ᵃ[ℝ] ℝ) (hs : ∀ x ∈ s, 0 ≤ f x) (ht : ∀ x ∈ t, f x ≤ 0)
    (hszero : s.filter (fun x => f x = 0) = u)
    (htzero : t.filter (fun x => f x = 0) = u) :
    convexHull ℝ (s : Set Plane) ∩ convexHull ℝ (t : Set Plane) =
      convexHull ℝ (u : Set Plane) := by
  let g : Plane →ᵃ[ℝ] ℝ := -f
  have hg : ∀ x ∈ t, 0 ≤ g x := by
    intro x hx
    change 0 ≤ -f x
    linarith [ht x hx]
  have hgzero : t.filter (fun x => g x = 0) = u := by
    rw [← htzero]
    apply Finset.filter_congr
    intro x hx
    simp [g]
  have hsface := convexHull_inter_affine_zero_of_nonneg s f hs
  rw [hszero] at hsface
  have htface := convexHull_inter_affine_zero_of_nonneg t g hg
  rw [hgzero] at htface
  apply Set.Subset.antisymm
  · intro x hx
    have hsnonneg : 0 ≤ f x := by
      apply convexHull_min (fun y hy => hs y hy)
        ((convex_Ici (0 : ℝ)).affine_preimage f) hx.1
    have htnonpos : f x ≤ 0 := by
      apply convexHull_min (fun y hy => ht y hy)
        ((convex_Iic (0 : ℝ)).affine_preimage f) hx.2
    have hxzero : f x = 0 := le_antisymm htnonpos hsnonneg
    rw [← hsface]
    exact ⟨hx.1, hxzero⟩
  · intro x hx
    have hxs : x ∈ convexHull ℝ (s : Set Plane) := by
      rw [← hsface] at hx
      exact hx.1
    have hxt : x ∈ convexHull ℝ (t : Set Plane) := by
      rw [← htface] at hx
      exact hx.1
    exact ⟨hxs, hxt⟩



theorem convexHull_image_inter_of_affine_separation {V : Type*} [DecidableEq V]
    (position : V → Plane) (_ : Function.Injective position) (s t : Finset V)
    (f : Plane →ᵃ[ℝ] ℝ) (hs : ∀ v ∈ s, 0 ≤ f (position v))
    (ht : ∀ v ∈ t, f (position v) ≤ 0)
    (hszero : ∀ v ∈ s, f (position v) = 0 ↔ v ∈ (s ∩ t))
    (htzero : ∀ v ∈ t, f (position v) = 0 ↔ v ∈ (s ∩ t)) :
    convexHull ℝ (position '' (s : Set V)) ∩ convexHull ℝ (position '' (t : Set V)) =
      convexHull ℝ (position '' ((s ∩ t : Finset V) : Set V)) := by
  classical
  have hsfilter : (s.image position).filter (fun x => f x = 0) =
      (s ∩ t).image position := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hvzero⟩
      exact ⟨v, (hszero v hv).mp hvzero, rfl⟩
    · rintro ⟨v, hvst, rfl⟩
      exact ⟨⟨v, (Finset.mem_inter.mp hvst).1, rfl⟩,
        (hszero v (Finset.mem_inter.mp hvst).1).mpr hvst⟩
  have htfilter : (t.image position).filter (fun x => f x = 0) =
      (s ∩ t).image position := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hvzero⟩
      exact ⟨v, (htzero v hv).mp hvzero, rfl⟩
    · rintro ⟨v, hvst, rfl⟩
      exact ⟨⟨v, (Finset.mem_inter.mp hvst).2, rfl⟩,
        (htzero v (Finset.mem_inter.mp hvst).2).mpr hvst⟩
  simpa only [Finset.coe_image] using
    convexHull_inter_of_affine_separation (s.image position) (t.image position)
      ((s ∩ t).image position) f
      (by rintro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx; exact hs v hv)
      (by rintro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx; exact ht v hv)
      hsfilter htfilter


def planePoint (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem planePoint_apply_zero (x y : ℝ) : planePoint x y 0 = x := rfl
@[simp] theorem planePoint_apply_one (x y : ℝ) : planePoint x y 1 = y := rfl



def referenceSplitPosition (a b : ℝ) : Fin 5 → Plane :=
  ![planePoint 0 0, planePoint 1 0, planePoint 0 1, planePoint a 0, planePoint 0 b]

 
def referenceSplitTriangles : Finset (Finset (Fin 5)) :=
  {{0, 3, 4}, {1, 2, 3}, {2, 3, 4}}

theorem referenceSplitPosition_injective {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : Function.Injective (referenceSplitPosition a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    exfalso
    dsimp [referenceSplitPosition] at hij
    have h0 := congrArg (fun x : Plane => x 0) hij
    have h1 := congrArg (fun x : Plane => x 1) hij
    simp only [planePoint_apply_zero] at h0
    simp only [planePoint_apply_one] at h1
    linarith

theorem referenceSplit_triangle0_affineIndependent {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 < b) :
    AffineIndependent ℝ ![planePoint 0 0, planePoint a 0, planePoint 0 b] := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
  nlinarith


noncomputable def cartesianX : Plane →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toAffineMap

 
noncomputable def cartesianY : Plane →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toAffineMap

@[simp] theorem cartesianX_apply (p : Plane) : cartesianX p = p 0 := rfl
@[simp] theorem cartesianY_apply (p : Plane) : cartesianY p = p 1 := rfl

 
noncomputable def referenceOuterAffine (a b : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  a⁻¹ • cartesianX + b⁻¹ • cartesianY - AffineMap.const ℝ Plane 1

 
noncomputable def referenceDiagonalAffine (a : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  cartesianX + a • cartesianY - AffineMap.const ℝ Plane a



noncomputable def referenceVertexAffine (a b : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  cartesianX + (a * (1 + b) / (2 * b)) • cartesianY - AffineMap.const ℝ Plane a

@[simp] theorem referenceOuterAffine_planePoint (a b x y : ℝ) :
    referenceOuterAffine a b (planePoint x y) = a⁻¹ * x + b⁻¹ * y - 1 := rfl

@[simp] theorem referenceDiagonalAffine_planePoint (a x y : ℝ) :
    referenceDiagonalAffine a (planePoint x y) = x + a * y - a := rfl

@[simp] theorem referenceVertexAffine_planePoint (a b x y : ℝ) :
    referenceVertexAffine a b (planePoint x y) =
      x + (a * (1 + b) / (2 * b)) * y - a := rfl

private theorem affineIndependent_referenceTriangle0 {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 < b) :
    AffineIndependent ℝ fun v : ({0, 3, 4} : Finset (Fin 5)) =>
      referenceSplitPosition a b v := by
  let e := (Fin.orderIsoTriple (0 : Fin 5) 3 4 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have heq : ((fun v : ({0, 3, 4} : Finset (Fin 5)) =>
      referenceSplitPosition a b v) ∘ e) =
      ![planePoint 0 0, planePoint a 0, planePoint 0 b] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact referenceSplit_triangle0_affineIndependent ha0 hb0

private theorem affineIndependent_referenceTriangle1 {a b : ℝ} (ha1 : a < 1) :
    AffineIndependent ℝ fun v : ({1, 2, 3} : Finset (Fin 5)) =>
      referenceSplitPosition a b v := by
  let e := (Fin.orderIsoTriple (1 : Fin 5) 2 3 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : AffineIndependent ℝ ![planePoint 1 0, planePoint 0 1, planePoint a 0] := by
    apply affineIndependent_plane_triple_of_det_ne_zero
    simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({1, 2, 3} : Finset (Fin 5)) =>
      referenceSplitPosition a b v) ∘ e) =
      ![planePoint 1 0, planePoint 0 1, planePoint a 0] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h

private theorem affineIndependent_referenceTriangle2 {a b : ℝ} (ha0 : 0 < a)
    (hb1 : b < 1) :
    AffineIndependent ℝ fun v : ({2, 3, 4} : Finset (Fin 5)) =>
      referenceSplitPosition a b v := by
  let e := (Fin.orderIsoTriple (2 : Fin 5) 3 4 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : AffineIndependent ℝ ![planePoint 0 1, planePoint a 0, planePoint 0 b] := by
    apply affineIndependent_plane_triple_of_det_ne_zero
    simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({2, 3, 4} : Finset (Fin 5)) =>
      referenceSplitPosition a b v) ∘ e) =
      ![planePoint 0 1, planePoint a 0, planePoint 0 b] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h



noncomputable def referenceSplitMesh (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : TriangleMesh where
  Vertex := Fin 5
  position := referenceSplitPosition a b
  position_injective := referenceSplitPosition_injective ha0 ha1 hb0 hb1
  triangles := referenceSplitTriangles
  card_triangle := by
    intro t ht
    simp only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  affineIndependent_triangle := by
    intro t ht
    simp only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact affineIndependent_referenceTriangle0 ha0 hb0
    · exact affineIndependent_referenceTriangle1 ha1
    · exact affineIndependent_referenceTriangle2 ha0 hb1
  triangle_inter := by
    intro s hs t ht
    simp only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · simp
    · apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (-referenceVertexAffine a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val_zero, AffineMap.coe_neg,
            Pi.neg_apply, referenceVertexAffine_planePoint, mul_zero, add_zero, zero_sub, neg_neg,
            Matrix.cons_val, sub_self, neg_zero, Std.le_refl, zero_add, neg_sub, sub_nonneg] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            referenceVertexAffine_planePoint, mul_zero, add_zero, neg_sub, tsub_le_iff_right,
            zero_add, Matrix.cons_val, mul_one, sub_self, neg_zero, Std.le_refl] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, Fin.reduceEq,
            Finset.mem_singleton, or_self, or_false, referenceSplitPosition, Matrix.cons_val_zero,
            AffineMap.coe_neg, Pi.neg_apply, referenceVertexAffine_planePoint, mul_zero, add_zero,
            zero_sub, neg_neg, one_ne_zero, not_false_eq_true, Finset.inter_insert_of_notMem,
            or_true, Finset.inter_singleton_of_mem, iff_false, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val, sub_self, neg_zero, zero_add, neg_sub] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, zero_ne_one, Fin.reduceEq,
            Finset.mem_singleton, or_self, Fin.mk_one, or_false, referenceSplitPosition,
            Matrix.cons_val_one, Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            referenceVertexAffine_planePoint, mul_zero, add_zero, neg_sub, one_ne_zero,
            not_false_eq_true, Finset.inter_insert_of_notMem, or_true,
            Finset.inter_singleton_of_mem, iff_false, Fin.reduceFinMk, Matrix.cons_val, mul_one,
            zero_add, sub_self, neg_zero] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
    · apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (-referenceOuterAffine a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceOuterAffine_planePoint, ha0.ne', hb0.ne']
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val, AffineMap.coe_neg,
            Pi.neg_apply, referenceOuterAffine_planePoint, mul_zero, mul_one, zero_add, neg_sub,
            tsub_le_iff_right, ne_eq, ha0.ne', not_false_eq_true, inv_mul_cancel₀, add_zero,
            sub_self, neg_zero, Std.le_refl, hb0.ne'];
          (try field_simp); nlinarith
      · intro x hx
        fin_cases x <;> simp [referenceSplitPosition, referenceOuterAffine_planePoint,
          ha0.ne', hb0.ne'] at hx ⊢
      · intro x hx
        fin_cases x <;> simp [referenceSplitPosition, referenceOuterAffine_planePoint,
          ha0.ne', hb0.ne'] at hx ⊢; field_simp; nlinarith
    · rw [Set.inter_comm]
      apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (-referenceVertexAffine a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val_zero, AffineMap.coe_neg,
            Pi.neg_apply, referenceVertexAffine_planePoint, mul_zero, add_zero, zero_sub, neg_neg,
            Matrix.cons_val, sub_self, neg_zero, Std.le_refl, zero_add, neg_sub, sub_nonneg] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            referenceVertexAffine_planePoint, mul_zero, add_zero, neg_sub, tsub_le_iff_right,
            zero_add, Matrix.cons_val, mul_one, sub_self, neg_zero, Std.le_refl] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, Fin.reduceEq,
            Finset.mem_singleton, or_self, or_false, referenceSplitPosition, Matrix.cons_val_zero,
            AffineMap.coe_neg, Pi.neg_apply, referenceVertexAffine_planePoint, mul_zero, add_zero,
            zero_sub, neg_neg, one_ne_zero, not_false_eq_true, Finset.inter_insert_of_notMem,
            or_true, Finset.inter_singleton_of_mem, iff_false, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val, sub_self, neg_zero, zero_add, neg_sub] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, zero_ne_one, Fin.reduceEq,
            Finset.mem_singleton, or_self, Fin.mk_one, or_false, referenceSplitPosition,
            Matrix.cons_val_one, Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            referenceVertexAffine_planePoint, mul_zero, add_zero, neg_sub, one_ne_zero,
            not_false_eq_true, Finset.inter_insert_of_notMem, or_true,
            Finset.inter_singleton_of_mem, iff_false, Fin.reduceFinMk, Matrix.cons_val, mul_one,
            zero_add, sub_self, neg_zero] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
    · simp
    · apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (referenceDiagonalAffine a)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
    · rw [Set.inter_comm]
      apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (-referenceOuterAffine a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceOuterAffine_planePoint, ha0.ne', hb0.ne']
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceOuterAffine_planePoint, ha0.ne', hb0.ne'];
          field_simp; nlinarith
      · intro x hx
        fin_cases x <;> simp [referenceSplitPosition, referenceOuterAffine_planePoint,
          ha0.ne', hb0.ne'] at hx ⊢
      · intro x hx
        fin_cases x <;> simp [referenceSplitPosition, referenceOuterAffine_planePoint,
          ha0.ne', hb0.ne'] at hx ⊢; field_simp; nlinarith
    · rw [Set.inter_comm]
      apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (referenceDiagonalAffine a)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
    · simp

 
theorem mem_convexHull_range_fin3_of_weights (p : Fin 3 → Plane) (x : Plane)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : w 0 + w 1 + w 2 = 1)
    (hx : w 0 • p 0 + w 1 • p 1 + w 2 • p 2 = x) :
    x ∈ convexHull ℝ (Set.range p) := by
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun i _ => hw i, ?_, ?_⟩
  · simpa [Fin.sum_univ_succ, add_assoc] using hsum
  · rw [Finset.affineCombination_eq_linear_combination]
    · simpa [Fin.sum_univ_succ, add_assoc] using hx
    · simpa [Fin.sum_univ_succ, add_assoc] using hsum

 
theorem mem_standardTriangle_iff (x : Plane) :
    x ∈ convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage cartesianX) hx
      rintro p ⟨i, rfl⟩
      fin_cases i <;> simp
    · apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage cartesianY) hx
      rintro p ⟨i, rfl⟩
      fin_cases i <;> simp
    · let f : Plane →ᵃ[ℝ] ℝ := cartesianX + cartesianY
      apply convexHull_min _ ((convex_Iic (1 : ℝ)).affine_preimage f) hx
      rintro p ⟨i, rfl⟩
      fin_cases i <;> simp [f]
  · rintro ⟨hx0, hx1, hxsum⟩
    apply mem_convexHull_range_fin3_of_weights _ x
      ![1 - x 0 - x 1, x 0, x 1]
    · intro i
      fin_cases i <;> simp <;> linarith
    · simp
      ring
    · ext i
      fin_cases i <;> simp [planePoint]

private theorem referenceTriangle0_carrier (a b : ℝ) :
    referenceSplitPosition a b '' (({0, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) =
      Set.range ![planePoint 0 0, planePoint a 0, planePoint 0 b] := by
  ext x
  simp [referenceSplitPosition]
  tauto

private theorem referenceTriangle1_carrier (a b : ℝ) :
    referenceSplitPosition a b '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) =
      Set.range ![planePoint 1 0, planePoint 0 1, planePoint a 0] := by
  ext x
  simp [referenceSplitPosition]
  tauto

private theorem referenceTriangle2_carrier (a b : ℝ) :
    referenceSplitPosition a b '' (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) =
      Set.range ![planePoint 0 1, planePoint a 0, planePoint 0 b] := by
  ext x
  simp [referenceSplitPosition]
  tauto

 
theorem referenceSplit_union (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (⋃ t ∈ referenceSplitTriangles,
      convexHull ℝ (referenceSplitPosition a b '' (t : Set (Fin 5)))) =
      convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    have ht' : t = {0, 3, 4} ∨ t = {1, 2, 3} ∨ t = {2, 3, 4} := by
      simpa only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] using ht
    rcases ht' with rfl | rfl | rfl
    · rw [referenceTriangle0_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;>
        simp [ha0.le, ha1.le, hb0.le, hb1.le]
    · rw [referenceTriangle1_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;>
        simp [ha0.le, ha1.le]
    · rw [referenceTriangle2_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;>
        simp [ha0.le, ha1.le, hb0.le, hb1.le]
  · intro hx
    obtain ⟨hx0, hx1, hxsum⟩ := (mem_standardTriangle_iff x).mp hx
    by_cases houter : x 0 / a + x 1 / b ≤ 1
    · refine ⟨{0, 3, 4}, Finset.mem_insert_self _ _, ?_⟩
      rw [referenceTriangle0_carrier]
      apply mem_convexHull_range_fin3_of_weights _ x
        ![1 - x 0 / a - x 1 / b, x 0 / a, x 1 / b]
      · intro i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, sub_nonneg]
          linarith
        · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact div_nonneg hx0 ha0.le
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
          exact div_nonneg hx1 hb0.le
      · simp
        ring
      · ext i
        fin_cases i <;> simp [planePoint] <;> field_simp
    · have houter' : 1 ≤ x 0 / a + x 1 / b := le_of_not_ge houter
      by_cases hdiag : 0 ≤ x 0 + a * x 1 - a
      · have h1a : 1 - a ≠ 0 := by linarith
        refine ⟨{1, 2, 3}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
        rw [referenceTriangle1_carrier]
        apply mem_convexHull_range_fin3_of_weights _ x
          ![(x 0 + a * x 1 - a) / (1 - a), x 1,
            (1 - x 0 - x 1) / (1 - a)]
        · intro i
          fin_cases i
          · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
            exact div_nonneg hdiag (by linarith)
          · simpa using hx1
          · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
            exact div_nonneg (by linarith) (by linarith)
        · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          field_simp [h1a]
          ring
        · ext i
          fin_cases i <;> simp [planePoint] ; field_simp [h1a] ; ring
      · have hdiag' : x 0 + a * x 1 - a ≤ 0 := le_of_not_ge hdiag
        have h1b : 1 - b ≠ 0 := by linarith
        have hnum0 : 0 ≤ x 1 - b + b * (x 0 / a) := by
          have hy : 1 - x 0 / a ≤ x 1 / b := by linarith
          have hy' : (1 - x 0 / a) * b ≤ x 1 := (le_div_iff₀ hb0).mp hy
          linarith
        have hnum2 : 0 ≤ 1 - x 1 - x 0 / a := by
          have hxdiv : x 0 / a ≤ 1 - x 1 :=
            (div_le_iff₀ ha0).mpr (by nlinarith [hdiag'])
          linarith
        refine ⟨{2, 3, 4}, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
        rw [referenceTriangle2_carrier]
        apply mem_convexHull_range_fin3_of_weights _ x
          ![(x 1 - b + b * (x 0 / a)) / (1 - b), x 0 / a,
            (1 - x 1 - x 0 / a) / (1 - b)]
        · intro i
          fin_cases i
          · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
            exact div_nonneg hnum0 (by linarith)
          · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact div_nonneg hx0 ha0.le
          · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
            exact div_nonneg hnum2 (by linarith)
        · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [h1b, ha0.ne']
          ring
        · ext i
          fin_cases i <;> simp [planePoint] <;>
            field_simp [h1b, ha0.ne']; ring

 
theorem referenceSplitMesh_support (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (referenceSplitMesh a b ha0 ha1 hb0 hb1).toPlaneComplex.support =
      convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) := by
  rw [TriangleMesh.toPlaneComplex_support]
  change (⋃ t ∈ referenceSplitTriangles,
    convexHull ℝ (referenceSplitPosition a b '' (t : Set (Fin 5)))) = _
  exact referenceSplit_union a b ha0 ha1 hb0 hb1


def referenceEdgeSplitPosition (c : ℝ) : Fin 4 → Plane :=
  ![planePoint 0 0, planePoint 1 0, planePoint 0 1, planePoint c 0]

 
def referenceEdgeSplitTriangles : Finset (Finset (Fin 4)) :=
  {{0, 2, 3}, {1, 2, 3}}

theorem referenceEdgeSplitPosition_injective {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Function.Injective (referenceEdgeSplitPosition c) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    exfalso
    dsimp [referenceEdgeSplitPosition] at hij
    have h0 := congrArg (fun x : Plane => x 0) hij
    have h1 := congrArg (fun x : Plane => x 1) hij
    simp only [planePoint_apply_zero] at h0
    simp only [planePoint_apply_one] at h1
    linarith

private theorem affineIndependent_referenceEdgeTriangle0 {c : ℝ} (hc0 : 0 < c) :
    AffineIndependent ℝ fun v : ({0, 2, 3} : Finset (Fin 4)) =>
      referenceEdgeSplitPosition c v := by
  let e := (Fin.orderIsoTriple (0 : Fin 4) 2 3 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : AffineIndependent ℝ ![planePoint 0 0, planePoint 0 1, planePoint c 0] := by
    apply affineIndependent_plane_triple_of_det_ne_zero
    simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({0, 2, 3} : Finset (Fin 4)) =>
      referenceEdgeSplitPosition c v) ∘ e) =
      ![planePoint 0 0, planePoint 0 1, planePoint c 0] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h

private theorem affineIndependent_referenceEdgeTriangle1 {c : ℝ} (hc1 : c < 1) :
    AffineIndependent ℝ fun v : ({1, 2, 3} : Finset (Fin 4)) =>
      referenceEdgeSplitPosition c v := by
  let e := (Fin.orderIsoTriple (1 : Fin 4) 2 3 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : AffineIndependent ℝ ![planePoint 1 0, planePoint 0 1, planePoint c 0] := by
    apply affineIndependent_plane_triple_of_det_ne_zero
    simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({1, 2, 3} : Finset (Fin 4)) =>
      referenceEdgeSplitPosition c v) ∘ e) =
      ![planePoint 1 0, planePoint 0 1, planePoint c 0] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h

 
noncomputable def referenceEdgeSplitMesh (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    TriangleMesh where
  Vertex := Fin 4
  position := referenceEdgeSplitPosition c
  position_injective := referenceEdgeSplitPosition_injective hc0 hc1
  triangles := referenceEdgeSplitTriangles
  card_triangle := by
    intro t ht
    simp only [referenceEdgeSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  affineIndependent_triangle := by
    intro t ht
    simp only [referenceEdgeSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact affineIndependent_referenceEdgeTriangle0 hc0
    · exact affineIndependent_referenceEdgeTriangle1 hc1
  triangle_inter := by
    intro s hs t ht
    simp only [referenceEdgeSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · simp
    · apply convexHull_image_inter_of_affine_separation _
        (referenceEdgeSplitPosition_injective hc0 hc1) _ _ (-referenceDiagonalAffine c)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
    · rw [Set.inter_comm]
      apply convexHull_image_inter_of_affine_separation _
        (referenceEdgeSplitPosition_injective hc0 hc1) _ _ (-referenceDiagonalAffine c)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
    · simp

private theorem referenceEdgeTriangle0_carrier (c : ℝ) :
    referenceEdgeSplitPosition c '' (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) =
      Set.range ![planePoint 0 0, planePoint 0 1, planePoint c 0] := by
  ext x
  simp [referenceEdgeSplitPosition]
  tauto

private theorem referenceEdgeTriangle1_carrier (c : ℝ) :
    referenceEdgeSplitPosition c '' (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) =
      Set.range ![planePoint 1 0, planePoint 0 1, planePoint c 0] := by
  ext x
  simp [referenceEdgeSplitPosition]
  tauto

theorem referenceEdgeSplit_union (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (⋃ t ∈ referenceEdgeSplitTriangles,
      convexHull ℝ (referenceEdgeSplitPosition c '' (t : Set (Fin 4)))) =
      convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    have ht' : t = {0, 2, 3} ∨ t = {1, 2, 3} := by
      simpa only [referenceEdgeSplitTriangles, Finset.mem_insert,
        Finset.mem_singleton, or_false] using ht
    rcases ht' with rfl | rfl
    · rw [referenceEdgeTriangle0_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;> simp [hc0.le, hc1.le]
    · rw [referenceEdgeTriangle1_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;> simp [hc0.le, hc1.le]
  · intro hx
    obtain ⟨hx0, hx1, hxsum⟩ := (mem_standardTriangle_iff x).mp hx
    by_cases hd : x 0 + c * x 1 - c ≤ 0
    · refine ⟨{0, 2, 3}, Finset.mem_insert_self _ _, ?_⟩
      rw [referenceEdgeTriangle0_carrier]
      apply mem_convexHull_range_fin3_of_weights _ x
        ![1 - x 1 - x 0 / c, x 1, x 0 / c]
      · intro i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, sub_nonneg]
          have hxdiv : x 0 / c ≤ 1 - x 1 :=
            (div_le_iff₀ hc0).mpr (by nlinarith [hd])
          have : x 0 / c + x 1 ≤ 1 := by linarith
          linarith
        · simpa using hx1
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
          exact div_nonneg hx0 hc0.le
      · simp
        ring
      · ext i
        fin_cases i <;> simp [planePoint] ; field_simp [hc0.ne']
    · have hd' : 0 ≤ x 0 + c * x 1 - c := le_of_not_ge hd
      have h1c : 1 - c ≠ 0 := by linarith
      refine ⟨{1, 2, 3}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      rw [referenceEdgeTriangle1_carrier]
      apply mem_convexHull_range_fin3_of_weights _ x
        ![(x 0 + c * x 1 - c) / (1 - c), x 1,
          (1 - x 0 - x 1) / (1 - c)]
      · intro i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
          exact div_nonneg hd' (by linarith)
        · simpa using hx1
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
          exact div_nonneg (by linarith) (by linarith)
      · simp
        field_simp [h1c]
        ring
      · ext i
        fin_cases i <;> simp [planePoint] ; field_simp [h1c] ; ring

theorem referenceEdgeSplitMesh_support (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (referenceEdgeSplitMesh c hc0 hc1).toPlaneComplex.support =
      convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) := by
  rw [TriangleMesh.toPlaneComplex_support]
  change (⋃ t ∈ referenceEdgeSplitTriangles,
    convexHull ℝ (referenceEdgeSplitPosition c '' (t : Set (Fin 4)))) = _
  exact referenceEdgeSplit_union c hc0 hc1



noncomputable def affineCutPoint (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane) : Plane :=
  AffineMap.lineMap p q (f p / (f p - f q))

namespace affineCutPoint

variable (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane)

theorem parameter_pos (hp : 0 < f p) (hq : f q < 0) :
    0 < f p / (f p - f q) := by
  exact div_pos hp (by linarith)

theorem parameter_lt_one (hp : 0 < f p) (hq : f q < 0) :
    f p / (f p - f q) < 1 := by
  apply (div_lt_one (by linarith : 0 < f p - f q)).mpr
  linarith


@[simp] theorem apply_eq_zero (hp : 0 < f p) (hq : f q < 0) :
    f (affineCutPoint f p q) = 0 := by
  rw [affineCutPoint, f.apply_lineMap, AffineMap.lineMap_apply_module]
  have hden : f p - f q ≠ 0 := by linarith
  field_simp [hden]
  ring


theorem eq_reverse (hp : 0 < f p) (hq : f q < 0) :
    affineCutPoint f p q = affineCutPoint f q p := by
  unfold affineCutPoint
  rw [← AffineMap.lineMap_apply_one_sub p q]
  congr 1
  have hden : f p - f q ≠ 0 := by linarith
  have hden' : f q - f p ≠ 0 := by linarith
  field_simp [hden, hden']
  ring

 
theorem eq_of_mem_segment_of_apply_eq_zero (hp : 0 < f p) (hq : f q < 0)
    {x : Plane} (hx : x ∈ segment ℝ p q) (hfx : f x = 0) :
    x = affineCutPoint f p q := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [f.apply_lineMap, AffineMap.lineMap_apply_module] at hfx
  have hden : f p - f q ≠ 0 := by linarith
  unfold affineCutPoint
  congr 1
  apply (eq_div_iff hden).mpr
  simp only [smul_eq_mul] at hfx
  linarith

 
theorem neg (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane) :
    affineCutPoint (-f) p q = affineCutPoint f p q := by
  unfold affineCutPoint
  congr 1
  simp only [AffineMap.coe_neg, Pi.neg_apply]
  by_cases h : f p - f q = 0
  · have hpq : f p = f q := sub_eq_zero.mp h
    rw [hpq]
    simp
  · have hneg : -f p + f q ≠ 0 := by
      intro hneg
      apply h
      linarith
    field_simp [h, hneg]
    ring

end affineCutPoint


def standardTrianglePosition : Fin 3 → Plane :=
  ![planePoint 0 0, planePoint 1 0, planePoint 0 1]

theorem standardTrianglePosition_affineIndependent :
    AffineIndependent ℝ standardTrianglePosition := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  norm_num [standardTrianglePosition, planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]

 
noncomputable def triangleCutParameter (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane) : ℝ :=
  f p / (f p - f q)


namespace TriangleMesh

variable (M : TriangleMesh) (f : Plane →ᵃ[ℝ] ℝ)

 
abbrev Triangle := {t : Finset M.Vertex // t ∈ M.triangles}

 
noncomputable def triangleEquiv (t : M.Triangle) : t.1 ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, M.card_triangle t.1 t.2])

 
noncomputable def orderedVertex (t : M.Triangle) : Fin 3 → M.Vertex :=
  fun i => ((M.triangleEquiv t).symm i).1

theorem orderedVertex_injective (t : M.Triangle) :
    Function.Injective (M.orderedVertex t) := by
  intro i j hij
  exact (M.triangleEquiv t).symm.injective (Subtype.ext hij)

theorem range_orderedVertex (t : M.Triangle) :
    Set.range (M.orderedVertex t) = (t.1 : Set M.Vertex) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ((M.triangleEquiv t).symm i).2
  · intro hv
    let vt : t.1 := ⟨v, hv⟩
    exact ⟨M.triangleEquiv t vt, by
      simp only [orderedVertex, Equiv.symm_apply_apply, vt]⟩

theorem orderedVertex_mem (t : M.Triangle) (i : Fin 3) : M.orderedVertex t i ∈ t.1 := by
  have h : M.orderedVertex t i ∈ Set.range (M.orderedVertex t) := Set.mem_range_self i
  rwa [M.range_orderedVertex t] at h

theorem orderedVertex_affineIndependent (t : M.Triangle) :
    AffineIndependent ℝ (M.position ∘ M.orderedVertex t) := by
  let e : Fin 3 ≃ t.1 := (M.triangleEquiv t).symm
  have h := (affineIndependent_equiv e).mpr (M.affineIndependent_triangle t.1 t.2)
  have heq : ((fun v : t.1 => M.position v) ∘ e) =
      M.position ∘ M.orderedVertex t := by
    rfl
  rw [← heq]
  exact h


noncomputable def crossingPairs : Finset (M.Vertex × M.Vertex) :=
  (Finset.univ ×ˢ Finset.univ).filter fun uv =>
    f (M.position uv.1) * f (M.position uv.2) < 0

 
noncomputable def pairCutPosition (u v : M.Vertex) : Plane :=
  affineCutPoint f (M.position u) (M.position v)


noncomputable def refinementPoints : Finset Plane :=
  Finset.univ.image M.position ∪
    (M.crossingPairs f).image fun uv => M.pairCutPosition f uv.1 uv.2

 
abbrev RefinedVertex := {p : Plane // p ∈ M.refinementPoints f}

 
noncomputable def oldRefinedVertex (v : M.Vertex) : M.RefinedVertex f :=
  ⟨M.position v, by
    unfold refinementPoints
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩

 
noncomputable def cutRefinedVertex (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) : M.RefinedVertex f :=
  ⟨M.pairCutPosition f u v, by
    unfold refinementPoints
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨(u, v), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv⟩, rfl⟩⟩

@[simp] theorem oldRefinedVertex_val (v : M.Vertex) :
    (M.oldRefinedVertex f v : Plane) = M.position v := rfl

@[simp] theorem cutRefinedVertex_val (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) :
    (M.cutRefinedVertex f u v huv : Plane) = M.pairCutPosition f u v := rfl

theorem pairCutPosition_eq_reverse (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) :
    M.pairCutPosition f u v = M.pairCutPosition f v u := by
  rcases mul_neg_iff.mp huv with huv | huv
  · exact affineCutPoint.eq_reverse f (M.position u) (M.position v) huv.1 huv.2
  · exact (affineCutPoint.eq_reverse f (M.position v) (M.position u) huv.2 huv.1).symm

theorem pairCutPosition_apply_eq_zero (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) :
    f (M.pairCutPosition f u v) = 0 := by
  rcases mul_neg_iff.mp huv with huv | huv
  · exact affineCutPoint.apply_eq_zero f (M.position u) (M.position v) huv.1 huv.2
  · rw [M.pairCutPosition_eq_reverse f u v (mul_neg_iff.mpr (Or.inr huv))]
    exact affineCutPoint.apply_eq_zero f (M.position v) (M.position u) huv.2 huv.1

theorem crossingPairs_neg : M.crossingPairs (-f) = M.crossingPairs f := by
  classical
  unfold crossingPairs
  apply Finset.filter_congr
  intro uv huv
  simp only [AffineMap.coe_neg, Pi.neg_apply]
  ring_nf

theorem refinementPoints_neg : M.refinementPoints (-f) = M.refinementPoints f := by
  classical
  unfold refinementPoints pairCutPosition
  rw [M.crossingPairs_neg f]
  congr 1
  apply Finset.image_congr
  intro uv huv
  exact affineCutPoint.neg f (M.position uv.1) (M.position uv.2)

 
noncomputable def refinedVertexNegEquiv : M.RefinedVertex (-f) ≃ M.RefinedVertex f where
  toFun v := ⟨v.1, by rw [← M.refinementPoints_neg f]; exact v.2⟩
  invFun v := ⟨v.1, by rw [M.refinementPoints_neg f]; exact v.2⟩
  left_inv v := Subtype.ext rfl
  right_inv v := Subtype.ext rfl

@[simp] theorem refinedVertexNegEquiv_val (v : M.RefinedVertex (-f)) :
    (M.refinedVertexNegEquiv f v : Plane) = v := rfl

 
noncomputable def strictModelVertex (t : M.Triangle)
    (h0 : 0 < f (M.position (M.orderedVertex t 0)))
    (h1 : f (M.position (M.orderedVertex t 1)) < 0)
    (h2 : f (M.position (M.orderedVertex t 2)) < 0) : Fin 5 → M.RefinedVertex f :=
  ![M.oldRefinedVertex f (M.orderedVertex t 0),
    M.oldRefinedVertex f (M.orderedVertex t 1),
    M.oldRefinedVertex f (M.orderedVertex t 2),
    M.cutRefinedVertex f (M.orderedVertex t 0) (M.orderedVertex t 1)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩)),
    M.cutRefinedVertex f (M.orderedVertex t 0) (M.orderedVertex t 2)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h2⟩))]

 
noncomputable def strictModelPosition (p : Fin 3 → Plane) (f : Plane →ᵃ[ℝ] ℝ) : Fin 5 → Plane :=
  ![p 0, p 1, p 2, affineCutPoint f (p 0) (p 1), affineCutPoint f (p 0) (p 2)]

theorem strictModelVertex_val (t : M.Triangle)
    (h0 : 0 < f (M.position (M.orderedVertex t 0)))
    (h1 : f (M.position (M.orderedVertex t 1)) < 0)
    (h2 : f (M.position (M.orderedVertex t 2)) < 0) (i : Fin 5) :
    (M.strictModelVertex f t h0 h1 h2 i : Plane) =
      strictModelPosition (M.position ∘ M.orderedVertex t) f i := by
  fin_cases i <;> rfl



theorem strictModelPosition_eq_affineReference (p : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (_ : 0 < f (p 0)) (_ : f (p 1) < 0)
    (_ : f (p 2) < 0) (i : Fin 5) :
    strictModelPosition p f i =
      triangleAffineEquiv standardTrianglePosition p standardTrianglePosition_affineIndependent hp
        (referenceSplitPosition (triangleCutParameter f (p 0) (p 1))
          (triangleCutParameter f (p 0) (p 2)) i) := by
  let e := triangleAffineEquiv standardTrianglePosition p
    standardTrianglePosition_affineIndependent hp
  fin_cases i
  · simp only [strictModelPosition, referenceSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0).symm
  · simp only [strictModelPosition, referenceSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 1).symm
  · simp only [strictModelPosition, referenceSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 2).symm
  · simp only [strictModelPosition, referenceSplitPosition]
    change affineCutPoint f (p 0) (p 1) =
      e (planePoint (triangleCutParameter f (p 0) (p 1)) 0)
    rw [show planePoint (triangleCutParameter f (p 0) (p 1)) 0 =
        AffineMap.lineMap (standardTrianglePosition 0) (standardTrianglePosition 1)
          (triangleCutParameter f (p 0) (p 1)) by
      ext j; fin_cases j <;> simp [standardTrianglePosition, planePoint,
        AffineMap.lineMap_apply_module]]
    exact (triangleAffineEquiv_apply_lineMap standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0 1
        (triangleCutParameter f (p 0) (p 1))).symm
  · simp only [strictModelPosition, referenceSplitPosition]
    change affineCutPoint f (p 0) (p 2) =
      e (planePoint 0 (triangleCutParameter f (p 0) (p 2)))
    rw [show planePoint 0 (triangleCutParameter f (p 0) (p 2)) =
        AffineMap.lineMap (standardTrianglePosition 0) (standardTrianglePosition 2)
          (triangleCutParameter f (p 0) (p 2)) by
      ext j; fin_cases j <;> simp [standardTrianglePosition, planePoint,
        AffineMap.lineMap_apply_module]]
    exact (triangleAffineEquiv_apply_lineMap standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0 2
        (triangleCutParameter f (p 0) (p 2))).symm

 
noncomputable def strictLocalEmbedding (t : M.Triangle)
    (h0 : 0 < f (M.position (M.orderedVertex t 0)))
    (h1 : f (M.position (M.orderedVertex t 1)) < 0)
    (h2 : f (M.position (M.orderedVertex t 2)) < 0) : Fin 5 ↪ M.RefinedVertex f where
  toFun := M.strictModelVertex f t h0 h1 h2
  inj' := by
    intro i j hij
    have hpos := congrArg Subtype.val hij
    rw [M.strictModelVertex_val f t h0 h1 h2,
      M.strictModelVertex_val f t h0 h1 h2,
      strictModelPosition_eq_affineReference f _ (M.orderedVertex_affineIndependent t) h0 h1 h2,
      strictModelPosition_eq_affineReference f _ (M.orderedVertex_affineIndependent t) h0 h1 h2]
      at hpos
    apply (referenceSplitPosition_injective
      (affineCutPoint.parameter_pos f _ _ h0 h1)
      (affineCutPoint.parameter_lt_one f _ _ h0 h1)
      (affineCutPoint.parameter_pos f _ _ h0 h2)
      (affineCutPoint.parameter_lt_one f _ _ h0 h2))
    exact (triangleAffineEquiv standardTrianglePosition (M.position ∘ M.orderedVertex t)
      standardTrianglePosition_affineIndependent
        (M.orderedVertex_affineIndependent t)).injective hpos

 
noncomputable def strictLocalMesh (t : M.Triangle)
    (h0 : 0 < f (M.position (M.orderedVertex t 0)))
    (h1 : f (M.position (M.orderedVertex t 1)) < 0)
    (h2 : f (M.position (M.orderedVertex t 2)) < 0) : TriangleMesh :=
  let a := triangleCutParameter f (M.position (M.orderedVertex t 0))
    (M.position (M.orderedVertex t 1))
  let b := triangleCutParameter f (M.position (M.orderedVertex t 0))
    (M.position (M.orderedVertex t 2))
  let R := referenceSplitMesh a b
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
    (affineCutPoint.parameter_pos f _ _ h0 h2)
    (affineCutPoint.parameter_lt_one f _ _ h0 h2)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ M.orderedVertex t)
    standardTrianglePosition_affineIndependent (M.orderedVertex_affineIndependent t)
  (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.strictLocalEmbedding f t h0 h1 h2) (by
      intro i
      calc
        ((M.strictLocalEmbedding f t h0 h1 h2 i : M.RefinedVertex f) : Plane) =
            strictModelPosition (M.position ∘ M.orderedVertex t) f i :=
          M.strictModelVertex_val f t h0 h1 h2 i
        _ = e (referenceSplitPosition a b i) :=
          strictModelPosition_eq_affineReference f _ (M.orderedVertex_affineIndependent t)
            h0 h1 h2 i
        _ = (R.mapAffineEquiv e).position i := rfl)


noncomputable def strictVertices (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) : Fin 5 → M.RefinedVertex f :=
  ![M.oldRefinedVertex f (v 0), M.oldRefinedVertex f (v 1), M.oldRefinedVertex f (v 2),
    M.cutRefinedVertex f (v 0) (v 1) (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩)),
    M.cutRefinedVertex f (v 0) (v 2) (mul_neg_iff.mpr (Or.inl ⟨h0, h2⟩))]

theorem strictVertices_val (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i : Fin 5) :
    (M.strictVertices f v h0 h1 h2 i : Plane) = strictModelPosition (M.position ∘ v) f i := by
  fin_cases i <;> rfl

 
noncomputable def strictVerticesEmbedding (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) : Fin 5 ↪ M.RefinedVertex f where
  toFun := M.strictVertices f v h0 h1 h2
  inj' := by
    intro i j hij
    have hpos := congrArg Subtype.val hij
    rw [M.strictVertices_val f v h0 h1 h2, M.strictVertices_val f v h0 h1 h2,
      strictModelPosition_eq_affineReference f _ hv h0 h1 h2,
      strictModelPosition_eq_affineReference f _ hv h0 h1 h2] at hpos
    apply referenceSplitPosition_injective
      (affineCutPoint.parameter_pos f _ _ h0 h1)
      (affineCutPoint.parameter_lt_one f _ _ h0 h1)
      (affineCutPoint.parameter_pos f _ _ h0 h2)
      (affineCutPoint.parameter_lt_one f _ _ h0 h2)
    exact (triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
      standardTrianglePosition_affineIndependent hv).injective hpos

 
noncomputable def strictMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) : TriangleMesh :=
  let a := triangleCutParameter f (M.position (v 0)) (M.position (v 1))
  let b := triangleCutParameter f (M.position (v 0)) (M.position (v 2))
  let R := referenceSplitMesh a b
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
    (affineCutPoint.parameter_pos f _ _ h0 h2)
    (affineCutPoint.parameter_lt_one f _ _ h0 h2)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
  (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.strictVerticesEmbedding f v hv h0 h1 h2) (by
      intro i
      calc
        ((M.strictVerticesEmbedding f v hv h0 h1 h2 i : M.RefinedVertex f) : Plane) =
            strictModelPosition (M.position ∘ v) f i := M.strictVertices_val f v h0 h1 h2 i
        _ = e (referenceSplitPosition a b i) :=
          strictModelPosition_eq_affineReference f _ hv h0 h1 h2 i
        _ = (R.mapAffineEquiv e).position i := rfl)

theorem strictMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    (M.strictMeshFor f v hv h0 h1 h2).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  let a := triangleCutParameter f (M.position (v 0)) (M.position (v 1))
  let b := triangleCutParameter f (M.position (v 0)) (M.position (v 2))
  let R := referenceSplitMesh a b
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
    (affineCutPoint.parameter_pos f _ _ h0 h2)
    (affineCutPoint.parameter_lt_one f _ _ h0 h2)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
  rw [show M.strictMeshFor f v hv h0 h1 h2 =
      (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane)
        Subtype.val_injective (M.strictVerticesEmbedding f v hv h0 h1 h2) (by
          intro i
          calc
            ((M.strictVerticesEmbedding f v hv h0 h1 h2 i : M.RefinedVertex f) : Plane) =
                strictModelPosition (M.position ∘ v) f i :=
              M.strictVertices_val f v h0 h1 h2 i
            _ = e (referenceSplitPosition a b i) :=
              strictModelPosition_eq_affineReference f _ hv h0 h1 h2 i
            _ = (R.mapAffineEquiv e).position i := rfl) by rfl]
  erw [TriangleMesh.reindex_support, TriangleMesh.mapAffineEquiv_support,
    referenceSplitMesh_support]
  change e '' convexHull ℝ (Set.range standardTrianglePosition) =
    convexHull ℝ (Set.range (M.position ∘ v))
  exact triangleAffineEquiv_image_convexHull standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv

 
noncomputable def strictNegativeMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) : TriangleMesh :=
  let N := M.strictMeshFor (-f) v hv (by simpa) (by simpa) (by simpa)
  N.reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl)

theorem strictNegativeMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) :
    (M.strictNegativeMeshFor f v hv h0 h1 h2).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  rw [show M.strictNegativeMeshFor f v hv h0 h1 h2 =
      (M.strictMeshFor (-f) v hv (by simpa) (by simpa) (by simpa)).reindex
        ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
        (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl) by rfl]
  erw [TriangleMesh.reindex_support]
  exact M.strictMeshFor_support (-f) v hv (by simpa) (by simpa) (by simpa)


noncomputable def edgeModelPosition (p : Fin 3 → Plane) (f : Plane →ᵃ[ℝ] ℝ) : Fin 4 → Plane :=
  ![p 0, p 1, p 2, affineCutPoint f (p 0) (p 1)]

theorem edgeModelPosition_eq_affineReference (p : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (_ : 0 < f (p 0)) (_ : f (p 1) < 0)
    (i : Fin 4) :
    edgeModelPosition p f i =
      triangleAffineEquiv standardTrianglePosition p standardTrianglePosition_affineIndependent hp
        (referenceEdgeSplitPosition (triangleCutParameter f (p 0) (p 1)) i) := by
  let e := triangleAffineEquiv standardTrianglePosition p
    standardTrianglePosition_affineIndependent hp
  fin_cases i
  · simp only [edgeModelPosition, referenceEdgeSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0).symm
  · simp only [edgeModelPosition, referenceEdgeSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 1).symm
  · simp only [edgeModelPosition, referenceEdgeSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 2).symm
  · simp only [edgeModelPosition, referenceEdgeSplitPosition]
    change affineCutPoint f (p 0) (p 1) =
      e (planePoint (triangleCutParameter f (p 0) (p 1)) 0)
    rw [show planePoint (triangleCutParameter f (p 0) (p 1)) 0 =
        AffineMap.lineMap (standardTrianglePosition 0) (standardTrianglePosition 1)
          (triangleCutParameter f (p 0) (p 1)) by
      ext j; fin_cases j <;> simp [standardTrianglePosition, planePoint,
        AffineMap.lineMap_apply_module]]
    exact (triangleAffineEquiv_apply_lineMap standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0 1
        (triangleCutParameter f (p 0) (p 1))).symm

 
noncomputable def edgeVertices (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    Fin 4 → M.RefinedVertex f :=
  ![M.oldRefinedVertex f (v 0), M.oldRefinedVertex f (v 1), M.oldRefinedVertex f (v 2),
    M.cutRefinedVertex f (v 0) (v 1) (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩))]

theorem edgeVertices_val (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) (i : Fin 4) :
    (M.edgeVertices f v h0 h1 i : Plane) = edgeModelPosition (M.position ∘ v) f i := by
  fin_cases i <;> rfl

 
noncomputable def edgeVerticesEmbedding (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    Fin 4 ↪ M.RefinedVertex f where
  toFun := M.edgeVertices f v h0 h1
  inj' := by
    intro i j hij
    have hpos := congrArg Subtype.val hij
    rw [M.edgeVertices_val f v h0 h1, M.edgeVertices_val f v h0 h1,
      edgeModelPosition_eq_affineReference f _ hv h0 h1,
      edgeModelPosition_eq_affineReference f _ hv h0 h1] at hpos
    apply referenceEdgeSplitPosition_injective
      (affineCutPoint.parameter_pos f _ _ h0 h1)
      (affineCutPoint.parameter_lt_one f _ _ h0 h1)
    exact (triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
      standardTrianglePosition_affineIndependent hv).injective hpos

 
noncomputable def edgeMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) : TriangleMesh :=
  let c := triangleCutParameter f (M.position (v 0)) (M.position (v 1))
  let R := referenceEdgeSplitMesh c
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
  (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.edgeVerticesEmbedding f v hv h0 h1) (by
      intro i
      calc
        ((M.edgeVerticesEmbedding f v hv h0 h1 i : M.RefinedVertex f) : Plane) =
            edgeModelPosition (M.position ∘ v) f i := M.edgeVertices_val f v h0 h1 i
        _ = e (referenceEdgeSplitPosition c i) :=
          edgeModelPosition_eq_affineReference f _ hv h0 h1 i
        _ = (R.mapAffineEquiv e).position i := rfl)

theorem edgeMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    (M.edgeMeshFor f v hv h0 h1).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  let c := triangleCutParameter f (M.position (v 0)) (M.position (v 1))
  let R := referenceEdgeSplitMesh c
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
  rw [show M.edgeMeshFor f v hv h0 h1 =
      (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane)
        Subtype.val_injective (M.edgeVerticesEmbedding f v hv h0 h1) (by
          intro i
          calc
            ((M.edgeVerticesEmbedding f v hv h0 h1 i : M.RefinedVertex f) : Plane) =
                edgeModelPosition (M.position ∘ v) f i := M.edgeVertices_val f v h0 h1 i
            _ = e (referenceEdgeSplitPosition c i) :=
              edgeModelPosition_eq_affineReference f _ hv h0 h1 i
            _ = (R.mapAffineEquiv e).position i := rfl) by rfl]
  erw [TriangleMesh.reindex_support, TriangleMesh.mapAffineEquiv_support,
    referenceEdgeSplitMesh_support]
  change e '' convexHull ℝ (Set.range standardTrianglePosition) =
    convexHull ℝ (Set.range (M.position ∘ v))
  exact triangleAffineEquiv_image_convexHull standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv

 
noncomputable def edgeNegativeMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1))) : TriangleMesh :=
  let N := M.edgeMeshFor (-f) v hv (by simpa) (by simpa)
  N.reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl)

theorem edgeNegativeMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1))) :
    (M.edgeNegativeMeshFor f v hv h0 h1).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  rw [show M.edgeNegativeMeshFor f v hv h0 h1 =
      (M.edgeMeshFor (-f) v hv (by simpa) (by simpa)).reindex
        ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
        (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl) by rfl]
  erw [TriangleMesh.reindex_support]
  exact M.edgeMeshFor_support (-f) v hv (by simpa) (by simpa)

 

theorem orderedVertex_perm_affineIndependent (t : M.Triangle) (σ : Equiv.Perm (Fin 3)) :
    AffineIndependent ℝ (M.position ∘ M.orderedVertex t ∘ σ) := by
  exact (M.orderedVertex_affineIndependent t).comp_embedding σ.toEmbedding

theorem range_orderedVertex_perm (t : M.Triangle) (σ : Equiv.Perm (Fin 3)) :
    Set.range (M.position ∘ M.orderedVertex t ∘ σ) =
      M.position '' (t.1 : Set M.Vertex) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨M.orderedVertex t (σ i), ?_, rfl⟩
    have hmem : M.orderedVertex t (σ i) ∈ Set.range (M.orderedVertex t) :=
      Set.mem_range_self (σ i)
    rw [M.range_orderedVertex t] at hmem
    exact hmem
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ Set.range (M.orderedVertex t) := by
      rw [M.range_orderedVertex t]
      exact hv
    obtain ⟨j, rfl⟩ := hv'
    exact ⟨σ.symm j, by simp⟩

 
structure PositiveStrictOrdering (t : M.Triangle) where
   
  perm : Equiv.Perm (Fin 3)
  positive : 0 < f (M.position (M.orderedVertex t (perm 0)))
  negative_one : f (M.position (M.orderedVertex t (perm 1))) < 0
  negative_two : f (M.position (M.orderedVertex t (perm 2))) < 0

 
structure NegativeStrictOrdering (t : M.Triangle) where
   
  perm : Equiv.Perm (Fin 3)
  negative : f (M.position (M.orderedVertex t (perm 0))) < 0
  positive_one : 0 < f (M.position (M.orderedVertex t (perm 1)))
  positive_two : 0 < f (M.position (M.orderedVertex t (perm 2)))

 
structure PositiveEdgeOrdering (t : M.Triangle) where
   
  perm : Equiv.Perm (Fin 3)
  positive : 0 < f (M.position (M.orderedVertex t (perm 0)))
  negative : f (M.position (M.orderedVertex t (perm 1))) < 0
  zero : f (M.position (M.orderedVertex t (perm 2))) = 0

 
structure NegativeEdgeOrdering (t : M.Triangle) where
   
  perm : Equiv.Perm (Fin 3)
  negative : f (M.position (M.orderedVertex t (perm 0))) < 0
  positive : 0 < f (M.position (M.orderedVertex t (perm 1)))
  zero : f (M.position (M.orderedVertex t (perm 2))) = 0

 
noncomputable def oldVerticesEmbedding (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v)) : Fin 3 ↪ M.RefinedVertex f where
  toFun i := M.oldRefinedVertex f (v i)
  inj' := by
    intro i j hij
    apply hv.injective
    exact congrArg Subtype.val hij

 
noncomputable def unchangedMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v)) : TriangleMesh :=
  (TriangleMesh.single (M.position ∘ v) hv).reindex
    ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
      (M.oldVerticesEmbedding f v hv) (fun _ => rfl)

theorem unchangedMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v)) :
    (M.unchangedMeshFor f v hv).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  rw [show M.unchangedMeshFor f v hv =
      (TriangleMesh.single (M.position ∘ v) hv).reindex
        ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
          (M.oldVerticesEmbedding f v hv) (fun _ => rfl) by rfl]
  erw [TriangleMesh.reindex_support, TriangleMesh.single_support]

 
noncomputable def localRefinementMesh (t : M.Triangle) : TriangleMesh := by
  classical
  exact if hp : Nonempty (M.PositiveStrictOrdering f t) then
    let o := Classical.choice hp
    M.strictMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.positive o.negative_one o.negative_two
  else if hn : Nonempty (M.NegativeStrictOrdering f t) then
    let o := Classical.choice hn
    M.strictNegativeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.negative o.positive_one o.positive_two
  else if hep : Nonempty (M.PositiveEdgeOrdering f t) then
    let o := Classical.choice hep
    M.edgeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.positive o.negative
  else if hen : Nonempty (M.NegativeEdgeOrdering f t) then
    let o := Classical.choice hen
    M.edgeNegativeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.negative o.positive
  else
    M.unchangedMeshFor f (M.orderedVertex t) (M.orderedVertex_affineIndependent t)


def IsMonochromatic (N : TriangleMesh) (f : Plane →ᵃ[ℝ] ℝ) : Prop :=
  ∀ s ∈ N.triangles,
    (∀ v ∈ s, 0 ≤ f (N.position v)) ∨ (∀ v ∈ s, f (N.position v) ≤ 0)


theorem IsMonochromatic.reindex {N : TriangleMesh} {V' : Type} [Fintype V']
    [DecidableEq V'] (position' : V' → Plane) (hposition_injective : Function.Injective position')
    (e : N.Vertex ↪ V') (hposition : ∀ v, position' (e v) = N.position v)
    (g : Plane →ᵃ[ℝ] ℝ) (hN : N.IsMonochromatic g) :
    (N.reindex position' hposition_injective e hposition).IsMonochromatic g := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  rcases hN t ht with h | h
  · left
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change 0 ≤ g (position' (e w))
    rw [hposition]
    exact h w hw
  · right
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change g (position' (e w)) ≤ 0
    rw [hposition]
    exact h w hw

theorem strictVertices_f (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i : Fin 5) :
    f (M.strictVertices f v h0 h1 h2 i : Plane) =
      ![f (M.position (v 0)), f (M.position (v 1)), f (M.position (v 2)), 0, 0] i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact M.pairCutPosition_apply_eq_zero f (v 0) (v 1)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩))
  · exact M.pairCutPosition_apply_eq_zero f (v 0) (v 2)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h2⟩))

theorem edgeVertices_f (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (hzero : f (M.position (v 2)) = 0) (i : Fin 4) :
    f (M.edgeVertices f v h0 h1 i : Plane) =
      ![f (M.position (v 0)), f (M.position (v 1)), 0, 0] i := by
  fin_cases i
  · rfl
  · rfl
  · exact hzero
  · exact M.pairCutPosition_apply_eq_zero f (v 0) (v 1)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩))

 
def RefinedTrianglesMonochromatic (T : Finset (Finset (M.RefinedVertex f))) : Prop :=
  ∀ s ∈ T,
    (∀ x ∈ s, 0 ≤ f (x : Plane)) ∨ (∀ x ∈ s, f (x : Plane) ≤ 0)

theorem strictTriangles_monochromatic (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    M.RefinedTrianglesMonochromatic f
      (referenceSplitTriangles.image fun t =>
        t.map (M.strictVerticesEmbedding f v hv h0 h1 h2)) := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr' : r = {0, 3, 4} ∨ r = {1, 2, 3} ∨ r = {2, 3, 4} := by
    simpa only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] using hr
  rcases hr' with rfl | rfl | rfl
  · left
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h0.le
    · change 0 ≤ f (M.strictVertices f v h0 h1 h2 3 : Plane)
      rw [M.strictVertices_f f v h0 h1 h2]
      change 0 ≤ (0 : ℝ)
      norm_num
    · change 0 ≤ f (M.strictVertices f v h0 h1 h2 4 : Plane)
      rw [M.strictVertices_f f v h0 h1 h2]
      change 0 ≤ (0 : ℝ)
      norm_num
  · right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h1.le
    · exact h2.le
    · change f (M.strictVertices f v h0 h1 h2 3 : Plane) ≤ 0
      rw [M.strictVertices_f f v h0 h1 h2]
      change (0 : ℝ) ≤ 0
      norm_num
  · right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h2.le
    · change f (M.strictVertices f v h0 h1 h2 3 : Plane) ≤ 0
      rw [M.strictVertices_f f v h0 h1 h2]
      change (0 : ℝ) ≤ 0
      norm_num
    · change f (M.strictVertices f v h0 h1 h2 4 : Plane) ≤ 0
      rw [M.strictVertices_f f v h0 h1 h2]
      change (0 : ℝ) ≤ 0
      norm_num

theorem edgeTriangles_monochromatic (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (hzero : f (M.position (v 2)) = 0) :
    M.RefinedTrianglesMonochromatic f
      (referenceEdgeSplitTriangles.image fun t =>
        t.map (M.edgeVerticesEmbedding f v hv h0 h1)) := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr' : r = {0, 2, 3} ∨ r = {1, 2, 3} := by
    simpa only [referenceEdgeSplitTriangles, Finset.mem_insert,
      Finset.mem_singleton, or_false] using hr
  rcases hr' with rfl | rfl
  · left
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h0.le
    · change 0 ≤ f (M.edgeVertices f v h0 h1 2 : Plane)
      rw [M.edgeVertices_f f v h0 h1 hzero]
      change 0 ≤ (0 : ℝ)
      norm_num
    · change 0 ≤ f (M.edgeVertices f v h0 h1 3 : Plane)
      rw [M.edgeVertices_f f v h0 h1 hzero]
      change 0 ≤ (0 : ℝ)
      norm_num
  · right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h1.le
    · change f (M.edgeVertices f v h0 h1 2 : Plane) ≤ 0
      rw [M.edgeVertices_f f v h0 h1 hzero]
      change (0 : ℝ) ≤ 0
      norm_num
    · change f (M.edgeVertices f v h0 h1 3 : Plane) ≤ 0
      rw [M.edgeVertices_f f v h0 h1 hzero]
      change (0 : ℝ) ≤ 0
      norm_num

 
def strictPatternTriangles {V : Type*} [DecidableEq V] (z : Fin 5 → V) :
    Finset (Finset V) :=
  {{z 0, z 3, z 4}, {z 1, z 2, z 3}, {z 2, z 3, z 4}}

 
def edgePatternTriangles {V : Type*} [DecidableEq V] (z : Fin 4 → V) :
    Finset (Finset V) :=
  {{z 0, z 2, z 3}, {z 1, z 2, z 3}}

theorem exists_index_of_mem_strictPattern {V : Type*} [DecidableEq V]
    (z : Fin 5 → V) {s : Finset V} (hs : s ∈ strictPatternTriangles z)
    {x : V} (hx : x ∈ s) : ∃ i, x = z i := by
  simp only [strictPatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

theorem exists_index_of_mem_edgePattern {V : Type*} [DecidableEq V]
    (z : Fin 4 → V) {s : Finset V} (hs : s ∈ edgePatternTriangles z)
    {x : V} (hx : x ∈ s) : ∃ i, x = z i := by
  simp only [edgePatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

theorem strictMeshFor_triangles (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    (M.strictMeshFor f v hv h0 h1 h2).triangles =
      strictPatternTriangles (M.strictVertices f v h0 h1 h2) := by
  ext s
  simp [strictMeshFor, strictPatternTriangles, referenceSplitMesh,
    referenceSplitTriangles, TriangleMesh.reindex, TriangleMesh.mapAffineEquiv,
    strictVerticesEmbedding]
  rfl

theorem edgeMeshFor_triangles (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    (M.edgeMeshFor f v hv h0 h1).triangles =
      edgePatternTriangles (M.edgeVertices f v h0 h1) := by
  simp [edgeMeshFor, edgePatternTriangles, referenceEdgeSplitMesh,
    referenceEdgeSplitTriangles, TriangleMesh.reindex, TriangleMesh.mapAffineEquiv,
    edgeVerticesEmbedding]
  rfl

theorem strictNegativeMeshFor_monochromatic (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) :
    M.RefinedTrianglesMonochromatic f
      (M.strictNegativeMeshFor f v hv h0 h1 h2).triangles := by
  intro s hs
  unfold strictNegativeMeshFor at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hm := M.strictTriangles_monochromatic (-f) v hv (by simpa) (by simpa) (by simpa) r
  have hr' : r ∈ referenceSplitTriangles.image (fun t ↦
      t.map (M.strictVerticesEmbedding (-f) v hv (by simpa) (by simpa) (by simpa))) := hr
  rcases hm hr' with hm | hm
  · right
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change f ((M.strictMeshFor (-f) v hv (by simpa) (by simpa) (by simpa)).position y) ≤ 0
    simpa only [strictMeshFor, TriangleMesh.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonneg] using hm y hy
  · left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change 0 ≤ f ((M.strictMeshFor (-f) v hv (by simpa) (by simpa) (by simpa)).position y)
    simpa only [strictMeshFor, TriangleMesh.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonpos] using hm y hy

theorem edgeNegativeMeshFor_monochromatic (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : f (M.position (v 2)) = 0) :
    M.RefinedTrianglesMonochromatic f
      (M.edgeNegativeMeshFor f v hv h0 h1).triangles := by
  intro s hs
  unfold edgeNegativeMeshFor at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hm := M.edgeTriangles_monochromatic (-f) v hv (by simpa) (by simpa) (by simpa) r
  have hr' : r ∈ referenceEdgeSplitTriangles.image (fun t ↦
      t.map (M.edgeVerticesEmbedding (-f) v hv (by simpa) (by simpa))) := hr
  rcases hm hr' with hm | hm
  · right
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change f ((M.edgeMeshFor (-f) v hv (by simpa) (by simpa)).position y) ≤ 0
    simpa only [edgeMeshFor, TriangleMesh.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonneg] using hm y hy
  · left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change 0 ≤ f ((M.edgeMeshFor (-f) v hv (by simpa) (by simpa)).position y)
    simpa only [edgeMeshFor, TriangleMesh.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonpos] using hm y hy

theorem strictPattern_monochromatic_positive (z : Fin 5 → M.RefinedVertex f)
    (h0 : 0 ≤ f (z 0 : Plane)) (h1 : f (z 1 : Plane) ≤ 0)
    (h2 : f (z 2 : Plane) ≤ 0) (h3 : f (z 3 : Plane) = 0)
    (h4 : f (z 4 : Plane) = 0) :
    M.RefinedTrianglesMonochromatic f (strictPatternTriangles z) := by
  intro s hs
  simp only [strictPatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · left
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith


theorem edgePattern_monochromatic_positive (z : Fin 4 → M.RefinedVertex f)
    (h0 : 0 ≤ f (z 0 : Plane)) (h1 : f (z 1 : Plane) ≤ 0)
    (h2 : f (z 2 : Plane) = 0) (h3 : f (z 3 : Plane) = 0) :
    M.RefinedTrianglesMonochromatic f (edgePatternTriangles z) := by
  intro s hs
  simp only [edgePatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · left
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith


private theorem same_closed_side_of_pairwise_products {a b c : ℝ}
    (hab : 0 ≤ a * b) (hac : 0 ≤ a * c) (hbc : 0 ≤ b * c) :
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0) := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · by_cases hc : 0 ≤ c
      · exact Or.inl ⟨ha, hb, hc⟩
      · have hc' : c < 0 := lt_of_not_ge hc
        have ha0 : a = 0 := by nlinarith [hac]
        have hb0 : b = 0 := by nlinarith [hbc]
        exact Or.inr ⟨ha0.le, hb0.le, hc'.le⟩
    · have hb' : b < 0 := lt_of_not_ge hb
      have ha0 : a = 0 := by nlinarith [hab]
      have hc : c ≤ 0 := by
        by_contra hc
        have hc' : 0 < c := lt_of_not_ge hc
        nlinarith [hbc]
      exact Or.inr ⟨ha0.le, hb'.le, hc⟩
  · have ha' : a < 0 := lt_of_not_ge ha
    have hb : b ≤ 0 := by
      by_contra hb
      have hb' : 0 < b := lt_of_not_ge hb
      nlinarith [hab]
    have hc : c ≤ 0 := by
      by_contra hc
      have hc' : 0 < c := lt_of_not_ge hc
      nlinarith [hac]
    exact Or.inr ⟨ha'.le, hb, hc⟩


noncomputable def localOldVertex (t : M.Triangle) (i : Fin 3) : M.RefinedVertex f :=
  M.oldRefinedVertex f (M.orderedVertex t i)


@[simp] theorem localOldVertex_val (t : M.Triangle) (i : Fin 3) :
    (M.localOldVertex f t i : Plane) = M.position (M.orderedVertex t i) := rfl


private theorem pairwise_nonnegative_of_no_orderings (t : M.Triangle)
    (hp : ¬ Nonempty (M.PositiveStrictOrdering f t))
    (hn : ¬ Nonempty (M.NegativeStrictOrdering f t))
    (hep : ¬ Nonempty (M.PositiveEdgeOrdering f t))
    (hen : ¬ Nonempty (M.NegativeEdgeOrdering f t)) :
    0 ≤ f (M.position (M.orderedVertex t 0)) * f (M.position (M.orderedVertex t 1)) ∧
    0 ≤ f (M.position (M.orderedVertex t 0)) * f (M.position (M.orderedVertex t 2)) ∧
    0 ≤ f (M.position (M.orderedVertex t 1)) * f (M.position (M.orderedVertex t 2)) := by
  let a := f (M.position (M.orderedVertex t 0))
  let b := f (M.position (M.orderedVertex t 1))
  let c := f (M.position (M.orderedVertex t 2))
  have h01 : ¬ a * b < 0 := by
    intro hab
    rcases mul_neg_iff.mp hab with hab | hab
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · apply hp
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
      · apply hep
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
      · apply hn
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hab.2
        · simpa [a, Equiv.swap_apply_def] using hab.1
        · simpa [c, Equiv.swap_apply_def] using hc
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · apply hp
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hab.2
        · simpa [a, Equiv.swap_apply_def] using hab.1
        · simpa [c, Equiv.swap_apply_def] using hc
      · apply hen
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
      · apply hn
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
  have h02 : ¬ a * c < 0 := by
    intro hac
    rcases mul_neg_iff.mp hac with hac | hac
    · rcases lt_trichotomy b 0 with hb | hb | hb
      · apply hp
        exact ⟨⟨Equiv.refl _, hac.1, hb, hac.2⟩⟩
      · apply hep
        refine ⟨⟨Equiv.swap 1 2, ?_, ?_, ?_⟩⟩
        · simpa [a, Equiv.swap_apply_def] using hac.1
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
      · apply hn
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
        · simpa [a, Equiv.swap_apply_def] using hac.1
    · rcases lt_trichotomy b 0 with hb | hb | hb
      · apply hp
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
        · simpa [a, Equiv.swap_apply_def] using hac.1
      · apply hen
        refine ⟨⟨Equiv.swap 1 2, ?_, ?_, ?_⟩⟩
        · simpa [a, Equiv.swap_apply_def] using hac.1
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
      · apply hn
        exact ⟨⟨Equiv.refl _, hac.1, hb, hac.2⟩⟩
  have h12 : ¬ b * c < 0 := by
    intro hbc
    rcases mul_neg_iff.mp hbc with hbc | hbc
    · rcases lt_trichotomy a 0 with ha | ha | ha
      · apply hp
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
        · simpa [c, Equiv.swap_apply_def] using hbc.2
      · apply hen
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
      · apply hn
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
    · rcases lt_trichotomy a 0 with ha | ha | ha
      · apply hp
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
      · apply hep
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
      · apply hn
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
        · simpa [c, Equiv.swap_apply_def] using hbc.2
  exact ⟨not_lt.mp h01, not_lt.mp h02, not_lt.mp h12⟩


noncomputable def localMeshTriangles (t : M.Triangle) :
    Finset (Finset (M.RefinedVertex f)) := by
  classical
  exact if hp : Nonempty (M.PositiveStrictOrdering f t) then
    let o := Classical.choice hp
    (M.strictMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.positive o.negative_one o.negative_two).triangles
  else if hn : Nonempty (M.NegativeStrictOrdering f t) then
    let o := Classical.choice hn
    (M.strictNegativeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.negative o.positive_one o.positive_two).triangles
  else if hep : Nonempty (M.PositiveEdgeOrdering f t) then
    let o := Classical.choice hep
    (M.edgeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.positive o.negative).triangles
  else if hen : Nonempty (M.NegativeEdgeOrdering f t) then
    let o := Classical.choice hen
    (M.edgeNegativeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.negative o.positive).triangles
  else
    (M.unchangedMeshFor f (M.orderedVertex t)
      (M.orderedVertex_affineIndependent t)).triangles

theorem card_of_mem_localMeshTriangles (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) : s.card = 3 := by
  classical
  unfold localMeshTriangles at hs
  by_cases hp : Nonempty (M.PositiveStrictOrdering f t)
  · erw [dif_pos hp] at hs
    exact (M.strictMeshFor f _ _ _ _ _).card_triangle s hs
  erw [dif_neg hp] at hs
  by_cases hn : Nonempty (M.NegativeStrictOrdering f t)
  · erw [dif_pos hn] at hs
    exact (M.strictNegativeMeshFor f _ _ _ _ _).card_triangle s hs
  erw [dif_neg hn] at hs
  by_cases hep : Nonempty (M.PositiveEdgeOrdering f t)
  · erw [dif_pos hep] at hs
    exact (M.edgeMeshFor f _ _ _ _).card_triangle s hs
  erw [dif_neg hep] at hs
  by_cases hen : Nonempty (M.NegativeEdgeOrdering f t)
  · erw [dif_pos hen] at hs
    exact (M.edgeNegativeMeshFor f _ _ _ _).card_triangle s hs
  erw [dif_neg hen] at hs
  exact (M.unchangedMeshFor f _ _).card_triangle s hs

theorem affineIndependent_of_mem_localMeshTriangles (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) :
    AffineIndependent ℝ fun v : s => (v.1 : Plane) := by
  classical
  unfold localMeshTriangles at hs
  by_cases hp : Nonempty (M.PositiveStrictOrdering f t)
  · erw [dif_pos hp] at hs
    exact (M.strictMeshFor f _ _ _ _ _).affineIndependent_triangle s hs
  erw [dif_neg hp] at hs
  by_cases hn : Nonempty (M.NegativeStrictOrdering f t)
  · erw [dif_pos hn] at hs
    exact (M.strictNegativeMeshFor f _ _ _ _ _).affineIndependent_triangle s hs
  erw [dif_neg hn] at hs
  by_cases hep : Nonempty (M.PositiveEdgeOrdering f t)
  · erw [dif_pos hep] at hs
    exact (M.edgeMeshFor f _ _ _ _).affineIndependent_triangle s hs
  erw [dif_neg hep] at hs
  by_cases hen : Nonempty (M.NegativeEdgeOrdering f t)
  · erw [dif_pos hen] at hs
    exact (M.edgeNegativeMeshFor f _ _ _ _).affineIndependent_triangle s hs
  erw [dif_neg hen] at hs
  exact (M.unchangedMeshFor f _ _).affineIndependent_triangle s hs

theorem localMeshTriangles_monochromatic (t : M.Triangle) :
    M.RefinedTrianglesMonochromatic f (M.localMeshTriangles f t) := by
  classical
  unfold localMeshTriangles
  by_cases hp : Nonempty (M.PositiveStrictOrdering f t)
  · erw [dif_pos hp]
    let o := Classical.choice hp
    rw [M.strictMeshFor_triangles]
    apply M.strictPattern_monochromatic_positive
    · simpa [o, strictVertices, Function.comp_apply] using o.positive.le
    · simpa [o, strictVertices, Function.comp_apply] using o.negative_one.le
    · simpa [o, strictVertices, Function.comp_apply] using o.negative_two.le
    · rw [M.strictVertices_f]
      simp
    · rw [M.strictVertices_f]
      simp
  erw [dif_neg hp]
  by_cases hn : Nonempty (M.NegativeStrictOrdering f t)
  · erw [dif_pos hn]
    let o := Classical.choice hn
    exact M.strictNegativeMeshFor_monochromatic f _ _
      o.negative o.positive_one o.positive_two
  erw [dif_neg hn]
  by_cases hep : Nonempty (M.PositiveEdgeOrdering f t)
  · erw [dif_pos hep]
    let o := Classical.choice hep
    rw [M.edgeMeshFor_triangles]
    apply M.edgePattern_monochromatic_positive
    · simpa [o, edgeVertices, Function.comp_apply] using o.positive.le
    · simpa [o, edgeVertices, Function.comp_apply] using o.negative.le
    · rw [M.edgeVertices_f f _ o.positive o.negative o.zero]
      rfl
    · rw [M.edgeVertices_f f _ o.positive o.negative o.zero]
      rfl
  erw [dif_neg hep]
  by_cases hen : Nonempty (M.NegativeEdgeOrdering f t)
  · erw [dif_pos hen]
    let o := Classical.choice hen
    exact M.edgeNegativeMeshFor_monochromatic f _ _ o.negative o.positive o.zero
  erw [dif_neg hen]
  have hpair := pairwise_nonnegative_of_no_orderings M f t hp hn hep hen
  have hsign := same_closed_side_of_pairwise_products hpair.1 hpair.2.1 hpair.2.2
  intro s hs
  unfold unchangedMeshFor at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr : r = Finset.univ := Finset.mem_singleton.mp hr
  subst r
  rcases hsign with h | h
  · left
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    fin_cases i
    · change 0 ≤ f (M.position (M.orderedVertex t 0)); exact h.1
    · change 0 ≤ f (M.position (M.orderedVertex t 1)); exact h.2.1
    · change 0 ≤ f (M.position (M.orderedVertex t 2)); exact h.2.2
  · right
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    fin_cases i
    · change f (M.position (M.orderedVertex t 0)) ≤ 0; exact h.1
    · change f (M.position (M.orderedVertex t 1)) ≤ 0; exact h.2.1
    · change f (M.position (M.orderedVertex t 2)) ≤ 0; exact h.2.2



theorem local_child_vertex_old_or_zero (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    {x : M.RefinedVertex f} (hx : x ∈ s) :
    (∃ v ∈ t.1, (x : Plane) = M.position v) ∨ f (x : Plane) = 0 := by
  classical
  unfold localMeshTriangles at hs
  by_cases hp : Nonempty (M.PositiveStrictOrdering f t)
  · erw [dif_pos hp] at hs
    let o := Classical.choice hp
    rw [M.strictMeshFor_triangles] at hs
    obtain ⟨i, rfl⟩ := exists_index_of_mem_strictPattern _ hs hx
    fin_cases i
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · right
      rw [M.strictVertices_f]
      rfl
    · right
      rw [M.strictVertices_f]
      rfl
  erw [dif_neg hp] at hs
  by_cases hn : Nonempty (M.NegativeStrictOrdering f t)
  · erw [dif_pos hn] at hs
    let o := Classical.choice hn
    unfold strictNegativeMeshFor at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [M.strictMeshFor_triangles] at hr
    obtain ⟨i, rfl⟩ := exists_index_of_mem_strictPattern _ hr hy
    fin_cases i
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · right
      change f (M.strictVertices (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive_one)
        (by simpa using o.positive_two) 3 : Plane) = 0
      have h := M.strictVertices_f (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive_one)
        (by simpa using o.positive_two) 3
      simpa using h
    · right
      change f (M.strictVertices (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive_one)
        (by simpa using o.positive_two) 4 : Plane) = 0
      have h := M.strictVertices_f (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive_one)
        (by simpa using o.positive_two) 4
      simpa using h
  erw [dif_neg hn] at hs
  by_cases hep : Nonempty (M.PositiveEdgeOrdering f t)
  · erw [dif_pos hep] at hs
    let o := Classical.choice hep
    rw [M.edgeMeshFor_triangles] at hs
    obtain ⟨i, rfl⟩ := exists_index_of_mem_edgePattern _ hs hx
    fin_cases i
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · right
      rw [M.edgeVertices_f f _ o.positive o.negative o.zero]
      rfl
  erw [dif_neg hep] at hs
  by_cases hen : Nonempty (M.NegativeEdgeOrdering f t)
  · erw [dif_pos hen] at hs
    let o := Classical.choice hen
    unfold edgeNegativeMeshFor at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [M.edgeMeshFor_triangles] at hr
    obtain ⟨i, rfl⟩ := exists_index_of_mem_edgePattern _ hr hy
    fin_cases i
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · right
      change f (M.edgeVertices (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive) 3 : Plane) = 0
      have h := M.edgeVertices_f (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive) (by simpa using o.zero) 3
      simpa using h
  erw [dif_neg hen] at hs
  unfold unchangedMeshFor at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr : r = Finset.univ := Finset.mem_singleton.mp hr
  subst r
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
  left
  exact ⟨_, M.orderedVertex_mem t i, rfl⟩

theorem localMeshTriangles_support (t : M.Triangle) :
    (⋃ s ∈ M.localMeshTriangles f t,
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f)))) =
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  classical
  unfold localMeshTriangles
  by_cases hp : Nonempty (M.PositiveStrictOrdering f t)
  · erw [dif_pos hp]
    let o := Classical.choice hp
    dsimp only [Function.comp_apply]
    have h := M.strictMeshFor_support f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.positive o.negative_one o.negative_two
    rw [(M.strictMeshFor f (M.orderedVertex t ∘ o.perm) _
      o.positive o.negative_one o.negative_two).toPlaneComplex_support] at h
    rw [M.range_orderedVertex_perm t o.perm] at h
    exact h
  erw [dif_neg hp]
  by_cases hn : Nonempty (M.NegativeStrictOrdering f t)
  · erw [dif_pos hn]
    let o := Classical.choice hn
    dsimp only [Function.comp_apply]
    have h := M.strictNegativeMeshFor_support f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.negative o.positive_one o.positive_two
    rw [(M.strictNegativeMeshFor f (M.orderedVertex t ∘ o.perm) _
      o.negative o.positive_one o.positive_two).toPlaneComplex_support] at h
    rw [M.range_orderedVertex_perm t o.perm] at h
    exact h
  erw [dif_neg hn]
  by_cases hep : Nonempty (M.PositiveEdgeOrdering f t)
  · erw [dif_pos hep]
    let o := Classical.choice hep
    dsimp only [Function.comp_apply]
    have h := M.edgeMeshFor_support f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.positive o.negative
    rw [(M.edgeMeshFor f (M.orderedVertex t ∘ o.perm) _
      o.positive o.negative).toPlaneComplex_support] at h
    rw [M.range_orderedVertex_perm t o.perm] at h
    exact h
  erw [dif_neg hep]
  by_cases hen : Nonempty (M.NegativeEdgeOrdering f t)
  · erw [dif_pos hen]
    let o := Classical.choice hen
    dsimp only [Function.comp_apply]
    have h := M.edgeNegativeMeshFor_support f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.negative o.positive
    rw [(M.edgeNegativeMeshFor f (M.orderedVertex t ∘ o.perm) _
      o.negative o.positive).toPlaneComplex_support] at h
    rw [M.range_orderedVertex_perm t o.perm] at h
    exact h
  erw [dif_neg hen]
  simp only [unchangedMeshFor, TriangleMesh.reindex, TriangleMesh.single,
    oldVerticesEmbedding]
  have h := M.unchangedMeshFor_support f (M.orderedVertex t)
    (M.orderedVertex_affineIndependent t)
  rw [(M.unchangedMeshFor f (M.orderedVertex t) _).toPlaneComplex_support] at h
  rw [Set.range_comp, M.range_orderedVertex t] at h
  exact h

theorem localMeshTriangles_inter (t : M.Triangle)
    {s u : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (hu : u ∈ M.localMeshTriangles f t) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (u : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ u : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  unfold localMeshTriangles at hs hu
  by_cases hp : Nonempty (M.PositiveStrictOrdering f t)
  · erw [dif_pos hp] at hs hu
    exact (M.strictMeshFor f _ _ _ _ _).triangle_inter s hs u hu
  erw [dif_neg hp] at hs hu
  by_cases hn : Nonempty (M.NegativeStrictOrdering f t)
  · erw [dif_pos hn] at hs hu
    exact (M.strictNegativeMeshFor f _ _ _ _ _).triangle_inter s hs u hu
  erw [dif_neg hn] at hs hu
  by_cases hep : Nonempty (M.PositiveEdgeOrdering f t)
  · erw [dif_pos hep] at hs hu
    exact (M.edgeMeshFor f _ _ _ _).triangle_inter s hs u hu
  erw [dif_neg hep] at hs hu
  by_cases hen : Nonempty (M.NegativeEdgeOrdering f t)
  · erw [dif_pos hen] at hs hu
    exact (M.edgeNegativeMeshFor f _ _ _ _).triangle_inter s hs u hu
  erw [dif_neg hen] at hs hu
  exact (M.unchangedMeshFor f _ _).triangle_inter s hs u hu

theorem convexHull_child_subset_parent (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ⊆
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  rw [← M.localMeshTriangles_support f t]
  exact Set.subset_iUnion_of_subset s
    (Set.subset_iUnion_of_subset hs subset_rfl)

theorem child_vertex_mem_parent (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    {v : M.RefinedVertex f} (hv : v ∈ s) :
    (v : Plane) ∈ convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  apply M.convexHull_child_subset_parent f t hs
  exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩


noncomputable def oppositeCoord (t : M.Triangle) (k : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  (affineBasisOfTriangle (M.position ∘ M.orderedVertex t)
    (M.orderedVertex_affineIndependent t)).coord k

@[simp] theorem oppositeCoord_vertex (t : M.Triangle) (k i : Fin 3) :
    M.oppositeCoord t k (M.position (M.orderedVertex t i)) = if k = i then 1 else 0 := by
  exact AffineBasis.coord_apply _ _ _

 
noncomputable def oppositeEdgePoints (t : M.Triangle) (k : Fin 3) : Finset Plane :=
  (Finset.univ.erase k).image (M.position ∘ M.orderedVertex t)


theorem oppositeCoord_nonneg_of_mem_parent (t : M.Triangle) (k : Fin 3)
    {x : Plane} (hx : x ∈ convexHull ℝ (M.position '' (t.1 : Set M.Vertex))) :
    0 ≤ M.oppositeCoord t k x := by
  have hrange : Set.range (M.position ∘ M.orderedVertex t) =
      M.position '' (t.1 : Set M.Vertex) := by
    rw [Set.range_comp, M.range_orderedVertex t]
  rw [← hrange] at hx
  apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage (M.oppositeCoord t k)) hx
  rintro x ⟨i, rfl⟩
  change 0 ≤ M.oppositeCoord t k (M.position (M.orderedVertex t i))
  rw [M.oppositeCoord_vertex]
  split_ifs <;> norm_num

theorem parent_inter_oppositeCoord_zero (t : M.Triangle) (k : Fin 3) :
    convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) ∩
        {x | M.oppositeCoord t k x = 0} =
      convexHull ℝ ((M.oppositeEdgePoints t k : Finset Plane) : Set Plane) := by
  let p : Fin 3 → Plane := M.position ∘ M.orderedVertex t
  have hp : Function.Injective p :=
    M.position_injective.comp (M.orderedVertex_injective t)
  have hrange : M.position '' (t.1 : Set M.Vertex) =
      ((Finset.univ.image p : Finset Plane) : Set Plane) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
      M.range_orderedVertex t]
  rw [hrange]
  rw [convexHull_inter_affine_zero_of_nonneg]
  · apply congrArg (convexHull ℝ)
    ext x
    change x ∈ (Finset.univ.image p).filter (fun x ↦ M.oppositeCoord t k x = 0) ↔
      x ∈ M.oppositeEdgePoints t k
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      oppositeEdgePoints, Finset.mem_erase]
    constructor
    · rintro ⟨⟨i, hix⟩, hi⟩
      refine ⟨i, ⟨?_, trivial⟩, hix⟩
      intro hki
      subst i
      have hzero : M.oppositeCoord t k (M.position (M.orderedVertex t k)) = 0 := by
        change M.oppositeCoord t k (p k) = 0
        rw [hix]
        exact hi
      rw [M.oppositeCoord_vertex] at hzero
      norm_num at hzero
    · rintro ⟨i, ⟨hik, -⟩, hix⟩
      refine ⟨⟨i, hix⟩, ?_⟩
      rw [← hix]
      change M.oppositeCoord t k (M.position (M.orderedVertex t i)) = 0
      rw [M.oppositeCoord_vertex]
      simp [Ne.symm hik]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    change 0 ≤ M.oppositeCoord t k (M.position (M.orderedVertex t i))
    rw [M.oppositeCoord_vertex]
    split_ifs <;> norm_num

 
noncomputable def childEdgeTrace (t : M.Triangle) (k : Fin 3)
    (s : Finset (M.RefinedVertex f)) : Finset (M.RefinedVertex f) :=
  s.filter fun v => M.oppositeCoord t k (v : Plane) = 0

theorem child_inter_oppositeEdge (t : M.Triangle) (k : Fin 3)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ ((M.oppositeEdgePoints t k : Finset Plane) : Set Plane) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        (M.childEdgeTrace f t k s : Set (M.RefinedVertex f))) := by
  classical
  let A := convexHull ℝ
    (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f)))
  let P := convexHull ℝ (M.position '' (t.1 : Set M.Vertex))
  let Z : Set Plane := {x | M.oppositeCoord t k x = 0}
  have hAP : A ⊆ P := M.convexHull_child_subset_parent f t hs
  have hedge : P ∩ Z =
      convexHull ℝ ((M.oppositeEdgePoints t k : Finset Plane) : Set Plane) :=
    M.parent_inter_oppositeCoord_zero t k
  rw [← hedge]
  have hinter : A ∩ (P ∩ Z) = A ∩ Z := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, hx.2.2⟩
    · exact fun hx => ⟨hx.1, hAP hx.1, hx.2⟩
  rw [hinter]
  dsimp only [A]
  simp only [← Finset.coe_image]
  rw [convexHull_inter_affine_zero_of_nonneg]
  · apply congrArg (convexHull ℝ)
    ext x
    change x ∈ (s.image ((↑) : M.RefinedVertex f → Plane)).filter
        (fun x ↦ M.oppositeCoord t k x = 0) ↔
      x ∈ (M.childEdgeTrace f t k s).image ((↑) : M.RefinedVertex f → Plane)
    simp only [Finset.mem_filter, Finset.mem_image, childEdgeTrace]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨v, ⟨hv, hz⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv.1, rfl⟩, hv.2⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact M.oppositeCoord_nonneg_of_mem_parent t k
      (M.child_vertex_mem_parent f t hs hv)

theorem exists_oppositeEdgePoints_eq (t : M.Triangle) {e : Finset M.Vertex}
    (het : e ⊆ t.1) (hecard : e.card = 2) :
    ∃ k : Fin 3, M.oppositeEdgePoints t k = e.image M.position := by
  have hne : e ≠ t.1 := by
    intro h
    have hc := hecard
    rw [h, M.card_triangle t.1 t.2] at hc
    omega
  have hss : e ⊂ t.1 := Finset.ssubset_iff_subset_ne.mpr ⟨het, hne⟩
  obtain ⟨w, hwt, hwe⟩ := Finset.exists_of_ssubset hss
  have hwrange : w ∈ Set.range (M.orderedVertex t) := by
    rw [M.range_orderedVertex t]
    exact hwt
  obtain ⟨k, hwk⟩ := hwrange
  have herase : t.1.erase w = e := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      exact Finset.mem_erase.mpr ⟨fun hvw => hwe (hvw ▸ hv), het hv⟩
    · rw [Finset.card_erase_of_mem hwt, M.card_triangle t.1 t.2, hecard]
  refine ⟨k, ?_⟩
  apply Finset.ext
  intro x
  simp only [oppositeEdgePoints, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
    and_true]
  constructor
  · rintro ⟨i, hik, rfl⟩
    refine ⟨M.orderedVertex t i, ?_, rfl⟩
    rw [← herase]
    exact Finset.mem_erase.mpr ⟨fun hiw => hik (M.orderedVertex_injective t
      (hiw.trans hwk.symm)), M.orderedVertex_mem t i⟩
  · rintro ⟨v, hve, rfl⟩
    have hvt : v ∈ t.1 := het hve
    have hvrange : v ∈ Set.range (M.orderedVertex t) := by
      rw [M.range_orderedVertex t]
      exact hvt
    obtain ⟨i, rfl⟩ := hvrange
    refine ⟨i, ?_, rfl⟩
    intro hik
    subst i
    apply hwe
    simpa [hwk] using hve


theorem eq_endpoint_of_mem_segment_apply_zero_of_mul_nonneg
    {g : Plane →ᵃ[ℝ] ℝ} {p q x : Plane}
    (hprod : 0 ≤ g p * g q) (hnotboth : ¬ (g p = 0 ∧ g q = 0))
    (hx : x ∈ segment ℝ p q) (hzero : g x = 0) : x = p ∨ x = q := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [g.apply_lineMap, AffineMap.lineMap_apply_module] at hzero
  simp only [smul_eq_mul] at hzero
  by_cases hp : g p = 0
  · have hq : g q ≠ 0 := fun hq => hnotboth ⟨hp, hq⟩
    have ht0 : t = 0 := by
      rw [hp] at hzero
      apply (mul_eq_zero.mp (by linarith : t * g q = 0)).resolve_right hq
    left
    simp [ht0, AffineMap.lineMap_apply_module]
  · by_cases hq : g q = 0
    · have ht1 : t = 1 := by
        rw [hq] at hzero
        have : (1 - t) * g p = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hp
        linarith
      right
      simp [ht1, AffineMap.lineMap_apply_module]
    · have hpos : 0 < g p * g q := lt_of_le_of_ne hprod (mul_ne_zero hp hq).symm
      rcases mul_pos_iff.mp hpos with hsign | hsign
      · have ht0 := ht.1
        have ht1 := ht.2
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hsign.1.le,
          mul_nonneg ht0 hsign.2.le]
      · have ht0 := ht.1
        have ht1 := ht.2
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (neg_nonneg.mpr hsign.1.le),
          mul_nonneg ht0 (neg_nonneg.mpr hsign.2.le)]

theorem affineIndependent_subset_pair {p q : Plane} (hpq : p ≠ q)
    {s : Set Plane} (hs : s ⊆ {p, q}) :
    AffineIndependent ℝ ((↑) : s → Plane) := by
  have h := (affineIndependent_of_ne (k := ℝ) hpq).range
  apply h.mono
  simpa [Set.pair_comm] using hs

theorem old_vertex_mem_of_oppositeCoord_zero (t : M.Triangle) (k : Fin 3)
    {e : Finset M.Vertex} (hedge : M.oppositeEdgePoints t k = e.image M.position)
    {v : M.Vertex} (hvt : v ∈ t.1)
    (hzero : M.oppositeCoord t k (M.position v) = 0) : v ∈ e := by
  have hvrange : v ∈ Set.range (M.orderedVertex t) := by
    rw [M.range_orderedVertex t]
    exact hvt
  obtain ⟨i, rfl⟩ := hvrange
  have hik : k ≠ i := by
    intro hki
    subst i
    rw [M.oppositeCoord_vertex] at hzero
    norm_num at hzero
  have hp : M.position (M.orderedVertex t i) ∈ M.oppositeEdgePoints t k := by
    unfold oppositeEdgePoints
    exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩, rfl⟩
  rw [hedge] at hp
  obtain ⟨w, hwe, hw⟩ := Finset.mem_image.mp hp
  exact M.position_injective hw |>.symm ▸ hwe

theorem trace_vertex_old_edge_or_zero (t : M.Triangle) (k : Fin 3)
    {e : Finset M.Vertex} (hedge : M.oppositeEdgePoints t k = e.image M.position)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    (∃ v ∈ e, (x : Plane) = M.position v) ∨ f (x : Plane) = 0 := by
  have hxs : x ∈ s := (Finset.mem_filter.mp hx).1
  have hxcoord : M.oppositeCoord t k (x : Plane) = 0 := (Finset.mem_filter.mp hx).2
  rcases M.local_child_vertex_old_or_zero f t hs hxs with hold | hzero
  · obtain ⟨v, hvt, hxv⟩ := hold
    left
    refine ⟨v, M.old_vertex_mem_of_oppositeCoord_zero t k hedge hvt ?_, hxv⟩
    rw [← hxv]
    exact hxcoord
  · exact Or.inr hzero

theorem trace_vertex_mem_oppositeEdgeHull (t : M.Triangle) (k : Fin 3)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    (x : Plane) ∈ convexHull ℝ ((M.oppositeEdgePoints t k : Finset Plane) : Set Plane) := by
  rw [← M.parent_inter_oppositeCoord_zero t k]
  exact ⟨M.child_vertex_mem_parent f t hs (Finset.mem_filter.mp hx).1,
    (Finset.mem_filter.mp hx).2⟩

theorem trace_vertex_eq_endpoint_or_cut (t : M.Triangle) (k : Fin 3)
    {a b : M.Vertex} (hab : a ≠ b)
    (hedge : M.oppositeEdgePoints t k = ({a, b} : Finset M.Vertex).image M.position)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (ha : 0 < f (M.position a)) (hb : f (M.position b) < 0)
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    x = M.oldRefinedVertex f a ∨ x = M.oldRefinedVertex f b ∨
      x = M.cutRefinedVertex f a b (mul_neg_of_pos_of_neg ha hb) := by
  rcases M.trace_vertex_old_edge_or_zero f t k hedge hs hx with hold | hzero
  · obtain ⟨v, hv, hxv⟩ := hold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl (Subtype.ext hxv)
    · exact Or.inr (Or.inl (Subtype.ext hxv))
  · right; right
    apply Subtype.ext
    apply affineCutPoint.eq_of_mem_segment_of_apply_eq_zero f (M.position a) (M.position b)
      ha hb
    · have hxedge := M.trace_vertex_mem_oppositeEdgeHull f t k hs hx
      rw [hedge] at hxedge
      simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_singleton] at hxedge
      rwa [convexHull_pair] at hxedge
    · exact hzero

theorem trace_vertex_eq_endpoint_of_mul_nonneg (t : M.Triangle) (k : Fin 3)
    {a b : M.Vertex} (hab : a ≠ b)
    (hedge : M.oppositeEdgePoints t k = ({a, b} : Finset M.Vertex).image M.position)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (hprod : 0 ≤ f (M.position a) * f (M.position b))
    (hnotboth : ¬ (f (M.position a) = 0 ∧ f (M.position b) = 0))
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    x = M.oldRefinedVertex f a ∨ x = M.oldRefinedVertex f b := by
  rcases M.trace_vertex_old_edge_or_zero f t k hedge hs hx with hold | hzero
  · obtain ⟨v, hv, hxv⟩ := hold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl (Subtype.ext hxv)
    · exact Or.inr (Subtype.ext hxv)
  · have hxedge := M.trace_vertex_mem_oppositeEdgeHull f t k hs hx
    rw [hedge] at hxedge
    simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton] at hxedge
    rw [convexHull_pair] at hxedge
    rcases eq_endpoint_of_mem_segment_apply_zero_of_mul_nonneg hprod hnotboth hxedge hzero
      with hxa | hxb
    · exact Or.inl (Subtype.ext hxa)
    · exact Or.inr (Subtype.ext hxb)

theorem orderedVertex_eq_endpoint_of_ne_opposite (t : M.Triangle) (k j : Fin 3)
    {a b : M.Vertex}
    (hedge : M.oppositeEdgePoints t k = ({a, b} : Finset M.Vertex).image M.position)
    (hjk : j ≠ k) : M.orderedVertex t j = a ∨ M.orderedVertex t j = b := by
  have hp : M.position (M.orderedVertex t j) ∈ M.oppositeEdgePoints t k := by
    unfold oppositeEdgePoints
    exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩, rfl⟩
  rw [hedge] at hp
  obtain ⟨v, hv, hpos⟩ := Finset.mem_image.mp hp
  have hvj : v = M.orderedVertex t j := M.position_injective hpos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact Or.inl hvj.symm
  · exact Or.inr hvj.symm

theorem trace_vertex_eq_endpoint_of_edge_in_line (t : M.Triangle) (k : Fin 3)
    {a b : M.Vertex} (_ : a ≠ b)
    (hedge : M.oppositeEdgePoints t k = ({a, b} : Finset M.Vertex).image M.position)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (ha : f (M.position a) = 0) (hb : f (M.position b) = 0)
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    x = M.oldRefinedVertex f a ∨ x = M.oldRefinedVertex f b := by
  classical
  have hzero (j : Fin 3) (hjk : j ≠ k) :
      f (M.position (M.orderedVertex t j)) = 0 := by
    rcases M.orderedVertex_eq_endpoint_of_ne_opposite t k j hedge hjk with hj | hj
    · simpa [hj] using ha
    · simpa [hj] using hb
  have hp : ¬ Nonempty (M.PositiveStrictOrdering f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.negative_one]
    · linarith [hzero (o.perm 0) h0k, o.positive]
  have hn : ¬ Nonempty (M.NegativeStrictOrdering f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.positive_one]
    · linarith [hzero (o.perm 0) h0k, o.negative]
  have hep : ¬ Nonempty (M.PositiveEdgeOrdering f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.negative]
    · linarith [hzero (o.perm 0) h0k, o.positive]
  have hen : ¬ Nonempty (M.NegativeEdgeOrdering f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.positive]
    · linarith [hzero (o.perm 0) h0k, o.negative]
  unfold localMeshTriangles at hs
  simp only [hp, hn, hep, hen, ↓reduceDIte] at hs
  unfold unchangedMeshFor at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr : r = Finset.univ := Finset.mem_singleton.mp hr
  subst r
  have hxs := (Finset.mem_filter.mp hx).1
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hxs
  have hjk : j ≠ k := by
    intro hjk
    subst j
    have hz := (Finset.mem_filter.mp hx).2
    change M.oppositeCoord t k
        (M.oldRefinedVertex f (M.orderedVertex t k) : Plane) = 0 at hz
    change M.oppositeCoord t k (M.position (M.orderedVertex t k)) = 0 at hz
    rw [M.oppositeCoord_vertex] at hz
    norm_num at hz
  rcases M.orderedVertex_eq_endpoint_of_ne_opposite t k j hedge hjk with hj | hj
  · left
    change M.oldRefinedVertex f (M.orderedVertex t j) = M.oldRefinedVertex f a
    rw [hj]
  · right
    change M.oldRefinedVertex f (M.orderedVertex t j) = M.oldRefinedVertex f b
    rw [hj]

theorem childEdgeTrace_monochromatic (t : M.Triangle) (k : Fin 3)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) :
    (∀ x ∈ M.childEdgeTrace f t k s, 0 ≤ f (x : Plane)) ∨
      (∀ x ∈ M.childEdgeTrace f t k s, f (x : Plane) ≤ 0) := by
  rcases M.localMeshTriangles_monochromatic f t s hs with h | h
  · exact Or.inl fun x hx => h x (Finset.mem_filter.mp hx).1
  · exact Or.inr fun x hx => h x (Finset.mem_filter.mp hx).1

private theorem convexHull_inter_of_opposite_three_point_subsets
    {a b z : M.RefinedVertex f}
    (ha : 0 < f (a : Plane)) (hb : f (b : Plane) < 0) (hz : f (z : Plane) = 0)
    {C D : Finset (M.RefinedVertex f)}
    (hCclass : ∀ x ∈ C, x = a ∨ x = b ∨ x = z)
    (hDclass : ∀ x ∈ D, x = a ∨ x = b ∨ x = z)
    (hC : ∀ x ∈ C, 0 ≤ f (x : Plane)) (hD : ∀ x ∈ D, f (x : Plane) ≤ 0) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (C : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (D : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((C ∩ D : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  let val : M.RefinedVertex f → Plane := (↑)
  simp only [← Finset.coe_image]
  have hCsub : C ⊆ {a, z} := by
    intro x hx
    rcases hCclass x hx with rfl | rfl | rfl
    · simp
    · exfalso; linarith [hC _ hx]
    · simp
  have hDsub : D ⊆ {b, z} := by
    intro x hx
    rcases hDclass x hx with rfl | rfl | rfl
    · exfalso; linarith [hD _ hx]
    · simp
    · simp
  by_cases hzC : z ∈ C
  · by_cases hzD : z ∈ D
    · have hCzero : (C.image val).filter (fun p ↦ f p = 0) = {(z : Plane)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hxzero⟩
          rcases hCclass x hx with rfl | rfl | rfl
          · exfalso; linarith
          · exfalso; linarith
          · rfl
        · rintro rfl
          exact ⟨⟨z, hzC, rfl⟩, hz⟩
      have hDzero : (D.image val).filter (fun p ↦ f p = 0) = {(z : Plane)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hxzero⟩
          rcases hDclass x hx with rfl | rfl | rfl
          · exfalso; linarith
          · exfalso; linarith
          · rfl
        · rintro rfl
          exact ⟨⟨z, hzD, rfl⟩, hz⟩
      have hinter := convexHull_inter_of_affine_separation
        (C.image val) (D.image val) ({(z : Plane)} : Finset Plane) f
        (by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          exact hC x hx)
        (by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          exact hD x hx)
        hCzero hDzero
      have hCD : C ∩ D = {z} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxC, hxD⟩
          have hxpair := hCsub hxC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
          rcases hxpair with hxa | hxz
          · subst x
            exfalso
            linarith [hD a hxD]
          · exact hxz
        · rintro rfl
          exact ⟨hzC, hzD⟩
      rw [hCD]
      simpa [val] using hinter
    · have hDsingle : D ⊆ {b} := by
        intro x hx
        have hxpair := hDsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
        rcases hxpair with hxb | hxz
        · simp [hxb]
        · exact False.elim (hzD (hxz ▸ hx))
      have hDgeom : convexHull ℝ ((D.image val : Finset Plane) : Set Plane) ⊆ {(b : Plane)} :=
        convexHull_min (by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          simpa [val] using hDsingle hx) (convex_singleton _)
      have hCnonneg : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ⊆
          {p | 0 ≤ f p} := convexHull_min (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact hC x hx) ((convex_Ici (0 : ℝ)).affine_preimage f)
      have hleft : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ∩
          convexHull ℝ ((D.image val : Finset Plane) : Set Plane) = ∅ := by
        apply Set.Subset.antisymm
        · intro p hp
          have hpb := hDgeom hp.2
          simp only [Set.mem_singleton_iff] at hpb
          subst p
          exfalso
          have hbnonneg : 0 ≤ f (b : Plane) := hCnonneg hp.1
          linarith
        · exact Set.empty_subset _
      have hCD : C ∩ D = ∅ := by
        ext x
        constructor
        · intro hx
          have hx' := Finset.mem_inter.mp hx
          have hxb := hDsingle hx'.2
          simp only [Finset.mem_singleton] at hxb
          subst x
          exfalso
          linarith [hC b hx'.1]
        · intro hx
          simp at hx
      rw [hleft, hCD]
      simp
  · have hCsingle : C ⊆ {a} := by
      intro x hx
      have hxpair := hCsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
      rcases hxpair with hxa | hxz
      · simp [hxa]
      · exact False.elim (hzC (hxz ▸ hx))
    have hCgeom : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ⊆ {(a : Plane)} :=
      convexHull_min (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        simpa [val] using hCsingle hx) (convex_singleton _)
    have hDnonpos : convexHull ℝ ((D.image val : Finset Plane) : Set Plane) ⊆
        {p | f p ≤ 0} := convexHull_min (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact hD x hx) ((convex_Iic (0 : ℝ)).affine_preimage f)
    have hleft : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ∩
        convexHull ℝ ((D.image val : Finset Plane) : Set Plane) = ∅ := by
      apply Set.Subset.antisymm
      · intro p hp
        have hpa := hCgeom hp.1
        simp only [Set.mem_singleton_iff] at hpa
        subst p
        exfalso
        have hanonpos : f (a : Plane) ≤ 0 := hDnonpos hp.2
        linarith
      · exact Set.empty_subset _
    have hCD : C ∩ D = ∅ := by
      ext x
      constructor
      · intro hx
        have hx' := Finset.mem_inter.mp hx
        have hxa := hCsingle hx'.1
        simp only [Finset.mem_singleton] at hxa
        subst x
        exfalso
        linarith [hD a hx'.2]
      · intro hx
        simp at hx
    rw [hleft, hCD]
    simp

 
theorem convexHull_inter_of_signed_three_point_subsets
    {a b z : M.RefinedVertex f}
    (ha : 0 < f (a : Plane)) (hb : f (b : Plane) < 0) (hz : f (z : Plane) = 0)
    {A B : Finset (M.RefinedVertex f)}
    (hAclass : ∀ x ∈ A, x = a ∨ x = b ∨ x = z)
    (hBclass : ∀ x ∈ B, x = a ∨ x = b ∨ x = z)
    (hAmono : (∀ x ∈ A, 0 ≤ f (x : Plane)) ∨ (∀ x ∈ A, f (x : Plane) ≤ 0))
    (hBmono : (∀ x ∈ B, 0 ≤ f (x : Plane)) ∨ (∀ x ∈ B, f (x : Plane) ≤ 0)) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (A : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (B : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((A ∩ B : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  let val : M.RefinedVertex f → Plane := (↑)
  let AP : Finset Plane := A.image val
  let BP : Finset Plane := B.image val
  have ha_ne_z : (a : Plane) ≠ (z : Plane) := by
    intro h
    have := congrArg f h
    linarith
  have hb_ne_z : (b : Plane) ≠ (z : Plane) := by
    intro h
    have := congrArg f h
    linarith
  have sameSide
      (hA : ∀ x ∈ A, 0 ≤ f (x : Plane))
      (hB : ∀ x ∈ B, 0 ≤ f (x : Plane)) :
      convexHull ℝ (AP : Set Plane) ∩ convexHull ℝ (BP : Set Plane) =
        convexHull ℝ ((AP ∩ BP : Finset Plane) : Set Plane) := by
    have hAsub : A ⊆ {a, z} := by
      intro x hx
      rcases hAclass x hx with rfl | rfl | rfl
      · simp
      · exfalso; linarith [hA _ hx]
      · simp
    have hBsub : B ⊆ {a, z} := by
      intro x hx
      rcases hBclass x hx with rfl | rfl | rfl
      · simp
      · exfalso; linarith [hB _ hx]
      · simp
    have hPsub : (AP ∪ BP : Finset Plane) ⊆ {(a : Plane), (z : Plane)} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hAsub hv
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hBsub hv
    have hAI : AffineIndependent ℝ
        ((↑) : (AP ∪ BP : Finset Plane) → Plane) := by
      apply affineIndependent_subset_pair ha_ne_z
      intro x hx
      change x = (a : Plane) ∨ x = (z : Plane)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hPsub hx
    simpa only [Finset.coe_inter] using (hAI.convexHull_inter').symm
  have sameSideNeg
      (hA : ∀ x ∈ A, f (x : Plane) ≤ 0)
      (hB : ∀ x ∈ B, f (x : Plane) ≤ 0) :
      convexHull ℝ (AP : Set Plane) ∩ convexHull ℝ (BP : Set Plane) =
        convexHull ℝ ((AP ∩ BP : Finset Plane) : Set Plane) := by
    have hAsub : A ⊆ {b, z} := by
      intro x hx
      rcases hAclass x hx with rfl | rfl | rfl
      · exfalso; linarith [hA _ hx]
      · simp
      · simp
    have hBsub : B ⊆ {b, z} := by
      intro x hx
      rcases hBclass x hx with rfl | rfl | rfl
      · exfalso; linarith [hB _ hx]
      · simp
      · simp
    have hPsub : (AP ∪ BP : Finset Plane) ⊆ {(b : Plane), (z : Plane)} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hAsub hv
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hBsub hv
    have hAI : AffineIndependent ℝ
        ((↑) : (AP ∪ BP : Finset Plane) → Plane) := by
      apply affineIndependent_subset_pair hb_ne_z
      intro x hx
      change x = (b : Plane) ∨ x = (z : Plane)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hPsub hx
    simpa only [Finset.coe_inter] using (hAI.convexHull_inter').symm
  have oppositeSide {C D : Finset (M.RefinedVertex f)}
      (hCclass : ∀ x ∈ C, x = a ∨ x = b ∨ x = z)
      (hDclass : ∀ x ∈ D, x = a ∨ x = b ∨ x = z)
      (hC : ∀ x ∈ C, 0 ≤ f (x : Plane))
      (hD : ∀ x ∈ D, f (x : Plane) ≤ 0) :
      convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ∩
          convexHull ℝ ((D.image val : Finset Plane) : Set Plane) =
        convexHull ℝ (((C ∩ D).image val : Finset Plane) : Set Plane) := by
    simpa only [← Finset.coe_image] using
      convexHull_inter_of_opposite_three_point_subsets (M := M) (f := f)
        ha hb hz hCclass hDclass hC hD
  simp only [← Finset.coe_image]
  change convexHull ℝ (AP : Set Plane) ∩ convexHull ℝ (BP : Set Plane) =
    convexHull ℝ (((A ∩ B).image val : Finset Plane) : Set Plane)
  have himageInter : (A ∩ B).image val = AP ∩ BP := by
    exact Finset.image_inter _ _ Subtype.val_injective
  rcases hAmono with hA | hA <;> rcases hBmono with hB | hB
  · exact (sameSide hA hB).trans (congrArg (fun S : Set Plane => convexHull ℝ S)
      (by simpa only [Finset.coe_inj] using himageInter.symm))
  · exact oppositeSide hAclass hBclass hA hB
  · rw [Set.inter_comm, Finset.inter_comm]
    exact oppositeSide hBclass hAclass hB hA
  · exact (sameSideNeg hA hB).trans (congrArg (fun S : Set Plane => convexHull ℝ S)
      (by simpa only [Finset.coe_inj] using himageInter.symm))

theorem convexHull_inter_of_two_point_subsets
    {a b : M.RefinedVertex f} (hab : (a : Plane) ≠ (b : Plane))
    {A B : Finset (M.RefinedVertex f)}
    (hA : ∀ x ∈ A, x = a ∨ x = b) (hB : ∀ x ∈ B, x = a ∨ x = b) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (A : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (B : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((A ∩ B : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  let AP := A.image ((↑) : M.RefinedVertex f → Plane)
  let BP := B.image ((↑) : M.RefinedVertex f → Plane)
  have hsub : (AP ∪ BP : Finset Plane) ⊆ {(a : Plane), (b : Plane)} := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      simpa using hA x hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      simpa using hB x hx
  have hAI : AffineIndependent ℝ ((↑) : (AP ∪ BP : Finset Plane) → Plane) := by
    apply affineIndependent_subset_pair hab
    intro p hp
    change p = (a : Plane) ∨ p = (b : Plane)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hp
  have hinter := (hAI.convexHull_inter').symm
  simp only [← Finset.coe_image]
  have hi : (A ∩ B).image ((↑) : M.RefinedVertex f → Plane) = AP ∩ BP :=
    Finset.image_inter _ _ Subtype.val_injective
  exact hinter.trans (congrArg (fun S : Set Plane => convexHull ℝ S)
    (by simpa only [Finset.coe_inter] using
      congrArg ((↑) : Finset Plane → Set Plane) hi.symm))


theorem lineRefinementTriangles_inter_of_parent_inter_card_two
    (T U : M.Triangle)
    (hcard : (T.1 ∩ U.1).card = 2)
    {s q : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f T)
    (hq : q ∈ M.localMeshTriangles f U) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (q : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ q : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  let e : Finset M.Vertex := T.1 ∩ U.1
  have heT : e ⊆ T.1 := Finset.inter_subset_left
  have heU : e ⊆ U.1 := Finset.inter_subset_right
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcard
  have he' : e = {a, b} := he
  obtain ⟨kT, hkT⟩ := M.exists_oppositeEdgePoints_eq T heT hcard
  obtain ⟨kU, hkU⟩ := M.exists_oppositeEdgePoints_eq U heU hcard
  have hkT' : M.oppositeEdgePoints T kT = ({a, b} : Finset M.Vertex).image M.position := by
    rw [hkT, ← he']
  have hkU' : M.oppositeEdgePoints U kU = ({a, b} : Finset M.Vertex).image M.position := by
    rw [hkU, ← he']
  let A := M.childEdgeTrace f T kT s
  let B := M.childEdgeTrace f U kU q
  let S := convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
    (s : Set (M.RefinedVertex f)))
  let Q := convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
    (q : Set (M.RefinedVertex f)))
  let PT := convexHull ℝ (M.position '' (T.1 : Set M.Vertex))
  let PU := convexHull ℝ (M.position '' (U.1 : Set M.Vertex))
  let F := convexHull ℝ (M.position '' (e : Set M.Vertex))
  have hparent : PT ∩ PU = F := M.triangle_inter T.1 T.2 U.1 U.2
  have hSsub : S ⊆ PT := M.convexHull_child_subset_parent f T hs
  have hQsub : Q ⊆ PU := M.convexHull_child_subset_parent f U hq
  have hrestrict : S ∩ Q = (S ∩ F) ∩ (Q ∩ F) := by
    ext x
    constructor
    · intro hx
      have hxF : x ∈ F := by
        rw [← hparent]
        exact ⟨hSsub hx.1, hQsub hx.2⟩
      exact ⟨⟨hx.1, hxF⟩, hx.2, hxF⟩
    · intro hx
      exact ⟨hx.1.1, hx.2.1⟩
  have hTF : convexHull ℝ ((M.oppositeEdgePoints T kT : Finset Plane) : Set Plane) = F := by
    dsimp only [F]
    rw [hkT]
    simp only [Finset.coe_image]
  have hUF : convexHull ℝ ((M.oppositeEdgePoints U kU : Finset Plane) : Set Plane) = F := by
    dsimp only [F]
    rw [hkU]
    simp only [Finset.coe_image]
  have hST := M.child_inter_oppositeEdge f T kT hs
  have hQU := M.child_inter_oppositeEdge f U kU hq
  rw [hTF] at hST
  rw [hUF] at hQU
  have htraceInter : s ∩ q = A ∩ B := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · intro hx
      have hxparent : (x : Plane) ∈ PT ∩ PU :=
        ⟨M.child_vertex_mem_parent f T hs hx.1,
          M.child_vertex_mem_parent f U hq hx.2⟩
      rw [hparent] at hxparent
      have hxTzero : M.oppositeCoord T kT (x : Plane) = 0 := by
        have hxedge : (x : Plane) ∈
            convexHull ℝ ((M.oppositeEdgePoints T kT : Finset Plane) : Set Plane) := by
          rw [hTF]
          exact hxparent
        rw [← M.parent_inter_oppositeCoord_zero T kT] at hxedge
        exact hxedge.2
      have hxUzero : M.oppositeCoord U kU (x : Plane) = 0 := by
        have hxedge : (x : Plane) ∈
            convexHull ℝ ((M.oppositeEdgePoints U kU : Finset Plane) : Set Plane) := by
          rw [hUF]
          exact hxparent
        rw [← M.parent_inter_oppositeCoord_zero U kU] at hxedge
        exact hxedge.2
      exact ⟨Finset.mem_filter.mpr ⟨hx.1, hxTzero⟩,
        Finset.mem_filter.mpr ⟨hx.2, hxUzero⟩⟩
    · intro hx
      exact ⟨(Finset.mem_filter.mp hx.1).1, (Finset.mem_filter.mp hx.2).1⟩
  have hAB :
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (A : Set (M.RefinedVertex f))) ∩
          convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (B : Set (M.RefinedVertex f))) =
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
          ((A ∩ B : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
    by_cases hcross : f (M.position a) * f (M.position b) < 0
    · rcases mul_neg_iff.mp hcross with hsign | hsign
      · let z := M.cutRefinedVertex f a b hcross
        apply M.convexHull_inter_of_signed_three_point_subsets f
          (a := M.oldRefinedVertex f a) (b := M.oldRefinedVertex f b) (z := z)
          hsign.1 hsign.2
          (by simpa [z] using M.pairCutPosition_apply_eq_zero f a b hcross)
        · intro x hx
          exact M.trace_vertex_eq_endpoint_or_cut f T kT hab hkT' hs hsign.1 hsign.2 hx
        · intro x hx
          exact M.trace_vertex_eq_endpoint_or_cut f U kU hab hkU' hq hsign.1 hsign.2 hx
        · exact M.childEdgeTrace_monochromatic f T kT hs
        · exact M.childEdgeTrace_monochromatic f U kU hq
      · have hcross' : f (M.position b) * f (M.position a) < 0 := by
          simpa [mul_comm] using hcross
        let z := M.cutRefinedVertex f b a hcross'
        apply M.convexHull_inter_of_signed_three_point_subsets f
          (a := M.oldRefinedVertex f b) (b := M.oldRefinedVertex f a) (z := z)
          hsign.2 hsign.1
          (by simpa [z] using M.pairCutPosition_apply_eq_zero f b a hcross')
        · intro x hx
          exact M.trace_vertex_eq_endpoint_or_cut f T kT hab.symm
            (by simpa [Finset.pair_comm] using hkT') hs hsign.2 hsign.1 hx
        · intro x hx
          exact M.trace_vertex_eq_endpoint_or_cut f U kU hab.symm
            (by simpa [Finset.pair_comm] using hkU') hq hsign.2 hsign.1 hx
        · exact M.childEdgeTrace_monochromatic f T kT hs
        · exact M.childEdgeTrace_monochromatic f U kU hq
    · apply M.convexHull_inter_of_two_point_subsets f
          (a := M.oldRefinedVertex f a) (b := M.oldRefinedVertex f b)
          (fun h => hab (M.position_injective h))
      · intro x hx
        by_cases hboth : f (M.position a) = 0 ∧ f (M.position b) = 0
        · exact M.trace_vertex_eq_endpoint_of_edge_in_line f T kT hab hkT' hs
            hboth.1 hboth.2 hx
        · exact M.trace_vertex_eq_endpoint_of_mul_nonneg f T kT hab hkT' hs
            (not_lt.mp hcross) hboth hx
      · intro x hx
        by_cases hboth : f (M.position a) = 0 ∧ f (M.position b) = 0
        · exact M.trace_vertex_eq_endpoint_of_edge_in_line f U kU hab hkU' hq
            hboth.1 hboth.2 hx
        · exact M.trace_vertex_eq_endpoint_of_mul_nonneg f U kU hab hkU' hq
            (not_lt.mp hcross) hboth hx
  rw [hrestrict, hST, hQU, hAB, ← htraceInter]

 
noncomputable def vertexSupportCoord (t : M.Triangle) (i : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Plane 1 - M.oppositeCoord t i

@[simp] theorem vertexSupportCoord_vertex (t : M.Triangle) (i j : Fin 3) :
    M.vertexSupportCoord t i (M.position (M.orderedVertex t j)) =
      if i = j then 0 else 1 := by
  change 1 - M.oppositeCoord t i (M.position (M.orderedVertex t j)) = _
  rw [M.oppositeCoord_vertex]
  split_ifs <;> ring

theorem vertexSupportCoord_nonneg_of_mem_parent (t : M.Triangle) (i : Fin 3)
    {x : Plane} (hx : x ∈ convexHull ℝ (M.position '' (t.1 : Set M.Vertex))) :
    0 ≤ M.vertexSupportCoord t i x := by
  have hrange : Set.range (M.position ∘ M.orderedVertex t) =
      M.position '' (t.1 : Set M.Vertex) := by
    rw [Set.range_comp, M.range_orderedVertex t]
  rw [← hrange] at hx
  apply convexHull_min ?_
    ((convex_Ici (0 : ℝ)).affine_preimage (M.vertexSupportCoord t i)) hx
  rintro x ⟨j, rfl⟩
  change 0 ≤ M.vertexSupportCoord t i (M.position (M.orderedVertex t j))
  rw [M.vertexSupportCoord_vertex]
  split_ifs <;> norm_num

theorem parent_inter_vertexSupportCoord_zero (t : M.Triangle) (i : Fin 3) :
    convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) ∩
        {x | M.vertexSupportCoord t i x = 0} =
      {M.position (M.orderedVertex t i)} := by
  let p : Fin 3 → Plane := M.position ∘ M.orderedVertex t
  have hrange : M.position '' (t.1 : Set M.Vertex) =
      ((Finset.univ.image p : Finset Plane) : Set Plane) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
      M.range_orderedVertex t]
  rw [hrange]
  rw [convexHull_inter_affine_zero_of_nonneg]
  · have hfilter : (Finset.univ.image p).filter
        (fun x => M.vertexSupportCoord t i x = 0) = {p i} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj⟩, hzero⟩
        have hij : i = j := by
          by_contra hij
          have : M.vertexSupportCoord t i (p j) = 1 := by
            change M.vertexSupportCoord t i (M.position (M.orderedVertex t j)) = 1
            rw [M.vertexSupportCoord_vertex, if_neg hij]
          have hzero' : M.vertexSupportCoord t i (p j) = 0 := by
            rw [hj]
            exact hzero
          rw [this] at hzero'
          norm_num at hzero'
        subst j
        exact hj.symm
      · rintro rfl
        refine ⟨⟨i, rfl⟩, ?_⟩
        change M.vertexSupportCoord t i (M.position (M.orderedVertex t i)) = 0
        simp
    rw [hfilter, Finset.coe_singleton, convexHull_singleton]
    simp [p]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    change 0 ≤ M.vertexSupportCoord t i (M.position (M.orderedVertex t j))
    rw [M.vertexSupportCoord_vertex]
    split_ifs <;> norm_num

theorem old_vertex_mem_child_of_position_mem (t : M.Triangle) (i : Fin 3)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (hmem : M.position (M.orderedVertex t i) ∈
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        (s : Set (M.RefinedVertex f)))) :
    M.oldRefinedVertex f (M.orderedVertex t i) ∈ s := by
  classical
  let g := M.vertexSupportCoord t i
  let points : Finset Plane := s.image ((↑) : M.RefinedVertex f → Plane)
  have hg : ∀ x ∈ points, 0 ≤ g x := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact M.vertexSupportCoord_nonneg_of_mem_parent t i
      (M.child_vertex_mem_parent f t hs hv)
  have hinter := convexHull_inter_affine_zero_of_nonneg points g hg
  have hcorner : M.position (M.orderedVertex t i) ∈
      convexHull ℝ (points.filter (fun x => g x = 0) : Set Plane) := by
    rw [← hinter]
    refine ⟨?_, ?_⟩
    · simpa [points, Finset.coe_image] using hmem
    · change M.vertexSupportCoord t i (M.position (M.orderedVertex t i)) = 0
      simp
  have hne : (points.filter fun x => g x = 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hcorner
    simp at hcorner
  obtain ⟨p, hp⟩ := hne
  have hp' := Finset.mem_filter.mp hp
  obtain ⟨v, hv, hvp⟩ := Finset.mem_image.mp hp'.1
  have hvparent := M.child_vertex_mem_parent f t hs hv
  have hvcorner : (v : Plane) = M.position (M.orderedVertex t i) := by
    have : (v : Plane) ∈
        convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) ∩ {x | g x = 0} := by
      refine ⟨hvparent, ?_⟩
      change g (v : Plane) = 0
      have hpzero := hp'.2
      rw [← hvp] at hpzero
      exact hpzero
    rw [show g = M.vertexSupportCoord t i by rfl,
      M.parent_inter_vertexSupportCoord_zero t i] at this
    simpa using this
  have hvEq : v = M.oldRefinedVertex f (M.orderedVertex t i) := Subtype.ext hvcorner
  rwa [← hvEq]

theorem lineRefinementTriangles_inter_of_parent_inter_card_zero
    (T U : M.Triangle) (hcard : (T.1 ∩ U.1).card = 0)
    {s q : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f T)
    (hq : q ∈ M.localMeshTriangles f U) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (q : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ q : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  have he : T.1 ∩ U.1 = ∅ := Finset.card_eq_zero.mp hcard
  have hparents := M.triangle_inter T.1 T.2 U.1 U.2
  rw [he] at hparents
  have hinter : convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        (s : Set (M.RefinedVertex f))) ∩
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        (q : Set (M.RefinedVertex f))) = ∅ := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxparent : x ∈ convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) ∩
          convexHull ℝ (M.position '' (U.1 : Set M.Vertex)) :=
        ⟨M.convexHull_child_subset_parent f T hs hx.1,
          M.convexHull_child_subset_parent f U hq hx.2⟩
      rw [hparents] at hxparent
      simp at hxparent
    · exact Set.empty_subset _
  have hsq : s ∩ q = ∅ := by
    ext v
    constructor
    · intro hv
      have hv' := Finset.mem_inter.mp hv
      have hvparent : (v : Plane) ∈
          convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) ∩
            convexHull ℝ (M.position '' (U.1 : Set M.Vertex)) :=
        ⟨M.child_vertex_mem_parent f T hs hv'.1,
          M.child_vertex_mem_parent f U hq hv'.2⟩
      rw [hparents] at hvparent
      simp at hvparent
    · intro hv
      simp at hv
  rw [hinter, hsq]
  simp

theorem lineRefinementTriangles_inter_of_parent_inter_card_one
    (T U : M.Triangle) (hcard : (T.1 ∩ U.1).card = 1)
    {s q : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f T)
    (hq : q ∈ M.localMeshTriangles f U) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (q : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ q : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  obtain ⟨a, hea⟩ := Finset.card_eq_one.mp hcard
  have haT : a ∈ T.1 := Finset.mem_of_mem_inter_left (by rw [hea]; simp)
  have haU : a ∈ U.1 := Finset.mem_of_mem_inter_right (by rw [hea]; simp)
  have harangeT : a ∈ Set.range (M.orderedVertex T) := by
    rw [M.range_orderedVertex T]
    exact haT
  have harangeU : a ∈ Set.range (M.orderedVertex U) := by
    rw [M.range_orderedVertex U]
    exact haU
  obtain ⟨iT, hiT⟩ := harangeT
  obtain ⟨iU, hiU⟩ := harangeU
  have hparents := M.triangle_inter T.1 T.2 U.1 U.2
  rw [hea] at hparents
  simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hparents
  apply Set.Subset.antisymm
  · intro x hx
    have hxparent : x ∈ convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) ∩
        convexHull ℝ (M.position '' (U.1 : Set M.Vertex)) :=
      ⟨M.convexHull_child_subset_parent f T hs hx.1,
        M.convexHull_child_subset_parent f U hq hx.2⟩
    rw [hparents] at hxparent
    have hxa : x = M.position a := by simpa using hxparent
    have haS : M.oldRefinedVertex f a ∈ s := by
      rw [← hiT]
      apply M.old_vertex_mem_child_of_position_mem f T iT hs
      simpa [hiT, hxa] using hx.1
    have haQ : M.oldRefinedVertex f a ∈ q := by
      rw [← hiU]
      apply M.old_vertex_mem_child_of_position_mem f U iU hq
      simpa [hiU, hxa] using hx.2
    apply subset_convexHull ℝ
    exact ⟨M.oldRefinedVertex f a, Finset.mem_inter.mpr ⟨haS, haQ⟩,
      by simpa using hxa.symm⟩
  · intro x hx
    exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hx,
      convexHull_mono (Set.image_mono Finset.inter_subset_right) hx⟩

 
noncomputable def lineRefinementTriangles : Finset (Finset (M.RefinedVertex f)) :=
  Finset.univ.biUnion fun t : M.Triangle => M.localMeshTriangles f t

theorem mem_lineRefinementTriangles_iff {s : Finset (M.RefinedVertex f)} :
    s ∈ M.lineRefinementTriangles f ↔
      ∃ t : M.Triangle, s ∈ M.localMeshTriangles f t := by
  constructor
  · intro hs
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.mp hs
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩

theorem card_of_mem_lineRefinementTriangles {s : Finset (M.RefinedVertex f)}
    (hs : s ∈ M.lineRefinementTriangles f) : s.card = 3 := by
  obtain ⟨t, ht⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  exact M.card_of_mem_localMeshTriangles f t ht

theorem affineIndependent_of_mem_lineRefinementTriangles
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.lineRefinementTriangles f) :
    AffineIndependent ℝ fun v : s => (v.1 : Plane) := by
  obtain ⟨t, ht⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  exact M.affineIndependent_of_mem_localMeshTriangles f t ht

theorem lineRefinementTriangles_support :
    (⋃ s ∈ M.lineRefinementTriangles f,
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f)))) =
      M.toPlaneComplex.support := by
  rw [M.toPlaneComplex_support]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨t, hst⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
    refine ⟨t.1, t.2, ?_⟩
    rw [← M.localMeshTriangles_support f t]
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hst, hxs⟩⟩
  · rintro ⟨t, ht, hxt⟩
    let T : M.Triangle := ⟨t, ht⟩
    rw [← M.localMeshTriangles_support f T] at hxt
    obtain ⟨s, hxt⟩ := Set.mem_iUnion.mp hxt
    obtain ⟨hs, hxs⟩ := Set.mem_iUnion.mp hxt
    exact ⟨s, M.mem_lineRefinementTriangles_iff f |>.mpr ⟨T, hs⟩, hxs⟩

theorem lineRefinementTriangles_inter
    {s q : Finset (M.RefinedVertex f)} (hs : s ∈ M.lineRefinementTriangles f)
    (hq : q ∈ M.lineRefinementTriangles f) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (q : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ q : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  obtain ⟨T, hsT⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  obtain ⟨U, hqU⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hq
  by_cases hTU : T = U
  · subst U
    exact M.localMeshTriangles_inter f T hsT hqU
  · have hle : (T.1 ∩ U.1).card ≤ 3 := by
      calc
        (T.1 ∩ U.1).card ≤ T.1.card := Finset.card_le_card Finset.inter_subset_left
        _ = 3 := M.card_triangle T.1 T.2
    have hne3 : (T.1 ∩ U.1).card ≠ 3 := by
      intro hc
      have hT : T.1 ∩ U.1 = T.1 := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_left (by rw [M.card_triangle T.1 T.2, hc])
      have hU : T.1 ∩ U.1 = U.1 := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_right (by rw [M.card_triangle U.1 U.2, hc])
      apply hTU
      apply Subtype.ext
      exact hT.symm.trans hU
    have hcases : (T.1 ∩ U.1).card = 0 ∨ (T.1 ∩ U.1).card = 1 ∨
        (T.1 ∩ U.1).card = 2 := by omega
    rcases hcases with hc | hc | hc
    · exact M.lineRefinementTriangles_inter_of_parent_inter_card_zero f T U hc hsT hqU
    · exact M.lineRefinementTriangles_inter_of_parent_inter_card_one f T U hc hsT hqU
    · exact M.lineRefinementTriangles_inter_of_parent_inter_card_two f T U hc hsT hqU

 
noncomputable def lineRefinementMesh : TriangleMesh where
  Vertex := M.RefinedVertex f
  position := (↑)
  position_injective := Subtype.val_injective
  triangles := M.lineRefinementTriangles f
  card_triangle := fun _ hs => M.card_of_mem_lineRefinementTriangles f hs
  affineIndependent_triangle := fun _ hs =>
    M.affineIndependent_of_mem_lineRefinementTriangles f hs
  triangle_inter := fun _ hs _ hq => M.lineRefinementTriangles_inter f hs hq

theorem lineRefinementMesh_support :
    (M.lineRefinementMesh f).toPlaneComplex.support = M.toPlaneComplex.support := by
  rw [TriangleMesh.toPlaneComplex_support]
  exact M.lineRefinementTriangles_support f



theorem lineRefinementMesh_subdivides :
    (M.lineRefinementMesh f).toPlaneComplex.Subdivides M.toPlaneComplex := by
  constructor
  · exact M.lineRefinementMesh_support f
  · intro s hs
    obtain ⟨-, u, hu, hsu⟩ :=
      (M.lineRefinementMesh f).mem_faces_iff.mp hs
    obtain ⟨t, hut⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hu
    refine ⟨t.1, M.mem_faces_iff.mpr ⟨?_, t.1, t.2, subset_rfl⟩, ?_⟩
    · exact Finset.card_pos.mp (by rw [M.card_triangle t.1 t.2]; omega)
    · exact (convexHull_mono (Set.image_mono hsu)).trans
        (M.convexHull_child_subset_parent f t hut)

theorem lineRefinementMesh_isMonochromatic :
    (M.lineRefinementMesh f).IsMonochromatic f := by
  intro s hs
  obtain ⟨t, hst⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  exact M.localMeshTriangles_monochromatic f t s hst

theorem lineRefinementMesh_preserves_monochromatic (g : Plane →ᵃ[ℝ] ℝ)
    (hM : M.IsMonochromatic g) : (M.lineRefinementMesh f).IsMonochromatic g := by
  intro s hs
  obtain ⟨t, hst⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  rcases hM t.1 t.2 with ht | ht
  · left
    intro v hv
    have hvparent := M.child_vertex_mem_parent f t hst hv
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g) hvparent
    rintro x ⟨w, hw, rfl⟩
    exact ht w hw
  · right
    intro v hv
    have hvparent := M.child_vertex_mem_parent f t hst hv
    apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage g) hvparent
    rintro x ⟨w, hw, rfl⟩
    exact ht w hw

 
noncomputable def refineByLines : TriangleMesh → List (Plane →ᵃ[ℝ] ℝ) → TriangleMesh
  | M, [] => M
  | M, g :: gs => refineByLines (M.lineRefinementMesh g) gs

theorem refineByLines_support (lines : List (Plane →ᵃ[ℝ] ℝ)) :
    (M.refineByLines lines).toPlaneComplex.support = M.toPlaneComplex.support := by
  induction lines generalizing M with
  | nil => rfl
  | cons g gs ih =>
      rw [refineByLines, ih, lineRefinementMesh_support]

 
theorem refineByLines_subdivides (lines : List (Plane →ᵃ[ℝ] ℝ)) :
    (M.refineByLines lines).toPlaneComplex.Subdivides M.toPlaneComplex := by
  induction lines generalizing M with
  | nil => exact PlaneComplex.Subdivides.refl M.toPlaneComplex
  | cons g gs ih =>
      change (M.lineRefinementMesh g).refineByLines gs |>.toPlaneComplex |>.Subdivides
        M.toPlaneComplex
      exact (ih (M := M.lineRefinementMesh g)).trans (M.lineRefinementMesh_subdivides g)

theorem refineByLines_preserves_monochromatic
    (lines : List (Plane →ᵃ[ℝ] ℝ)) (g : Plane →ᵃ[ℝ] ℝ)
    (hM : M.IsMonochromatic g) : (M.refineByLines lines).IsMonochromatic g := by
  induction lines generalizing M with
  | nil => exact hM
  | cons f fs ih =>
      exact ih (M := M.lineRefinementMesh f)
        (M.lineRefinementMesh_preserves_monochromatic f g hM)

theorem refineByLines_isMonochromatic_of_mem
    (lines : List (Plane →ᵃ[ℝ] ℝ)) {g : Plane →ᵃ[ℝ] ℝ} (hg : g ∈ lines) :
    (M.refineByLines lines).IsMonochromatic g := by
  induction lines generalizing M with
  | nil => simp at hg
  | cons h hs ih =>
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact (M.lineRefinementMesh g).refineByLines_preserves_monochromatic hs g
          (M.lineRefinementMesh_isMonochromatic g)
      · exact ih (M := M.lineRefinementMesh h) hg

end TriangleMesh

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.ElementaryMove -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

 
def diamondFanPosition (a : ℝ) : Fin 5 → Plane :=
  ![planePoint (-1) 0, planePoint 1 0, planePoint 0 2, planePoint 0 (-2), planePoint 0 a]

 
def diamondFanTriangles : Finset (Finset (Fin 5)) :=
  {{0, 4, 2}, {1, 2, 4}, {0, 3, 4}, {1, 4, 3}}

@[simp] theorem diamondFanPosition_apply_zero (a : ℝ) :
    diamondFanPosition a 0 = planePoint (-1) 0 := rfl

@[simp] theorem diamondFanPosition_apply_one (a : ℝ) :
    diamondFanPosition a 1 = planePoint 1 0 := rfl

@[simp] theorem diamondFanPosition_apply_two (a : ℝ) :
    diamondFanPosition a 2 = planePoint 0 2 := rfl

@[simp] theorem diamondFanPosition_apply_three (a : ℝ) :
    diamondFanPosition a 3 = planePoint 0 (-2) := rfl

@[simp] theorem diamondFanPosition_apply_four (a : ℝ) :
    diamondFanPosition a 4 = planePoint 0 a := rfl

theorem diamondFanPosition_injective {a : ℝ} (ha0 : -2 < a) (ha1 : a < 2) :
    Function.Injective (diamondFanPosition a) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [diamondFanPosition, planePoint] at hij ⊢
  all_goals linarith

private theorem affineIndependent_finset_of_range {V : Type}
    (position : V → Plane) {t : Finset V} (p : Fin 3 → V)
    (hp : AffineIndependent ℝ (position ∘ p)) (hrange : Set.range p = (t : Set V)) :
    AffineIndependent ℝ fun v : t => position v := by
  classical
  let eFun : Fin 3 → t := fun i => ⟨p i, by
    change p i ∈ (t : Set V)
    rw [← hrange]
    exact Set.mem_range_self i⟩
  have heBijective : Function.Bijective eFun := by
    constructor
    · intro i j hij
      apply hp.injective
      exact congrArg (fun v : t => position v) hij
    · rintro ⟨v, hv⟩
      have : v ∈ Set.range p := by rwa [hrange]
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, rfl⟩
  let e : Fin 3 ≃ t := Equiv.ofBijective eFun heBijective
  apply (affineIndependent_equiv e).mp
  convert hp using 1
  funext i
  rfl

theorem diamondFan_affineIndependent {a : ℝ} (ha0 : -2 < a) (ha2 : a < 2)
    {t : Finset (Fin 5)} (ht : t ∈ diamondFanTriangles) :
    AffineIndependent ℝ fun v : t => diamondFanPosition a v := by
  simp only [diamondFanTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · apply affineIndependent_finset_of_range (diamondFanPosition a) ![0, 4, 2]
    · have h : AffineIndependent ℝ ![diamondFanPosition a 0,
          diamondFanPosition a 4, diamondFanPosition a 2] := by
        apply affineIndependent_plane_triple_of_det_ne_zero
        simp only [diamondFanPosition_apply_zero, diamondFanPosition_apply_four,
          diamondFanPosition_apply_two, planePoint_apply_zero, planePoint_apply_one,
          PiLp.sub_apply]
        linarith
      convert h using 1; funext i; fin_cases i <;> rfl
    · ext v
      fin_cases v <;> simp
  · apply affineIndependent_finset_of_range (diamondFanPosition a) ![1, 2, 4]
    · have h : AffineIndependent ℝ ![diamondFanPosition a 1,
          diamondFanPosition a 2, diamondFanPosition a 4] := by
        apply affineIndependent_plane_triple_of_det_ne_zero
        simp only [diamondFanPosition_apply_one, diamondFanPosition_apply_two,
          diamondFanPosition_apply_four, planePoint_apply_zero, planePoint_apply_one,
          PiLp.sub_apply]
        linarith
      convert h using 1; funext i; fin_cases i <;> rfl
    · ext v
      fin_cases v <;> simp
  · apply affineIndependent_finset_of_range (diamondFanPosition a) ![0, 3, 4]
    · have h : AffineIndependent ℝ ![diamondFanPosition a 0,
          diamondFanPosition a 3, diamondFanPosition a 4] := by
        apply affineIndependent_plane_triple_of_det_ne_zero
        simp only [diamondFanPosition_apply_zero, diamondFanPosition_apply_three,
          diamondFanPosition_apply_four, planePoint_apply_zero, planePoint_apply_one,
          PiLp.sub_apply]
        linarith
      convert h using 1; funext i; fin_cases i <;> rfl
    · ext v
      fin_cases v <;> simp
  · apply affineIndependent_finset_of_range (diamondFanPosition a) ![1, 4, 3]
    · have h : AffineIndependent ℝ ![diamondFanPosition a 1,
          diamondFanPosition a 4, diamondFanPosition a 3] := by
        apply affineIndependent_plane_triple_of_det_ne_zero
        simp only [diamondFanPosition_apply_one, diamondFanPosition_apply_four,
          diamondFanPosition_apply_three, planePoint_apply_zero, planePoint_apply_one,
          PiLp.sub_apply]
        linarith
      convert h using 1; funext i; fin_cases i <;> rfl
    · ext v
      fin_cases v <;> simp

 
noncomputable def diamondVerticalAffine : Plane →ᵃ[ℝ] ℝ := cartesianX

 
noncomputable def diamondLeftAffine (a : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  a • cartesianX - cartesianY + AffineMap.const ℝ Plane a

 
noncomputable def diamondRightAffine (a : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  a • cartesianX + cartesianY - AffineMap.const ℝ Plane a

 
noncomputable def diamondDownDiagonalAffine (a : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  cartesianX - cartesianY + AffineMap.const ℝ Plane a

 
noncomputable def diamondUpDiagonalAffine (a : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  cartesianX + cartesianY - AffineMap.const ℝ Plane a

@[simp] theorem diamondVerticalAffine_apply (x y : ℝ) :
    diamondVerticalAffine (planePoint x y) = x := rfl

@[simp] theorem diamondLeftAffine_apply (a x y : ℝ) :
    diamondLeftAffine a (planePoint x y) = a * x - y + a := rfl

@[simp] theorem diamondRightAffine_apply (a x y : ℝ) :
    diamondRightAffine a (planePoint x y) = a * x + y - a := rfl

@[simp] theorem diamondDownDiagonalAffine_apply (a x y : ℝ) :
    diamondDownDiagonalAffine a (planePoint x y) = x - y + a := rfl

@[simp] theorem diamondUpDiagonalAffine_apply (a x y : ℝ) :
    diamondUpDiagonalAffine a (planePoint x y) = x + y - a := rfl



theorem triangle_edge_split_union (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    convexHull ℝ (Set.range ![p 0, p 2, AffineMap.lineMap (p 0) (p 1) c]) ∪
        convexHull ℝ (Set.range ![p 1, p 2, AffineMap.lineMap (p 0) (p 1) c]) =
      convexHull ℝ (Set.range p) := by
  let s := standardTrianglePosition
  let e := triangleAffineEquiv s p standardTrianglePosition_affineIndependent hp
  have href := referenceEdgeSplit_union c hc0 hc1
  have hline : AffineMap.lineMap (planePoint 0 0) (planePoint 1 0) c = planePoint c 0 := by
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply, planePoint]
  have hcarrier0 :
      referenceEdgeSplitPosition c '' (({0, 2, 3} : Finset (Fin 4)) : Set _) =
        Set.range ![s 0, s 2, AffineMap.lineMap (s 0) (s 1) c] := by
    ext x
    change x ∈ referenceEdgeSplitPosition c '' (({0, 2, 3} : Finset (Fin 4)) : Set _) ↔
      x ∈ Set.range ![planePoint 0 0, planePoint 0 1,
        AffineMap.lineMap (planePoint 0 0) (planePoint 1 0) c]
    rw [hline]
    simp [referenceEdgeSplitPosition, planePoint]
    tauto
  have hcarrier1 :
      referenceEdgeSplitPosition c '' (({1, 2, 3} : Finset (Fin 4)) : Set _) =
        Set.range ![s 1, s 2, AffineMap.lineMap (s 0) (s 1) c] := by
    ext x
    change x ∈ referenceEdgeSplitPosition c '' (({1, 2, 3} : Finset (Fin 4)) : Set _) ↔
      x ∈ Set.range ![planePoint 1 0, planePoint 0 1,
        AffineMap.lineMap (planePoint 0 0) (planePoint 1 0) c]
    rw [hline]
    simp [referenceEdgeSplitPosition, planePoint]
    tauto
  have href' :
      convexHull ℝ (Set.range ![s 0, s 2, AffineMap.lineMap (s 0) (s 1) c]) ∪
          convexHull ℝ (Set.range ![s 1, s 2, AffineMap.lineMap (s 0) (s 1) c]) =
        convexHull ℝ (Set.range s) := by
    have href0 :
        convexHull ℝ (referenceEdgeSplitPosition c ''
            (({0, 2, 3} : Finset (Fin 4)) : Set _)) ∪
          convexHull ℝ (referenceEdgeSplitPosition c ''
            (({1, 2, 3} : Finset (Fin 4)) : Set _)) =
          convexHull ℝ (Set.range standardTrianglePosition) := by
      calc
        convexHull ℝ (referenceEdgeSplitPosition c ''
              (({0, 2, 3} : Finset (Fin 4)) : Set _)) ∪
            convexHull ℝ (referenceEdgeSplitPosition c ''
              (({1, 2, 3} : Finset (Fin 4)) : Set _)) =
            ⋃ t ∈ referenceEdgeSplitTriangles,
              convexHull ℝ (referenceEdgeSplitPosition c '' (t : Set _)) := by
                ext x
                simp only [Set.mem_union, Set.mem_iUnion]
                constructor
                · rintro (hx | hx)
                  · exact ⟨{0, 2, 3}, by simp [referenceEdgeSplitTriangles], hx⟩
                  · exact ⟨{1, 2, 3}, by simp [referenceEdgeSplitTriangles], hx⟩
                · rintro ⟨t, ht, hxt⟩
                  simp only [referenceEdgeSplitTriangles, Finset.mem_insert,
                    Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl
                  · exact Or.inl hxt
                  · exact Or.inr hxt
        _ = convexHull ℝ (Set.range standardTrianglePosition) := by
          simpa only [standardTrianglePosition] using href
    rw [hcarrier0, hcarrier1] at href0
    simpa [s] using href0
  have hImageHull (r : Fin 3 → Plane) :
      e '' convexHull ℝ (Set.range r) = convexHull ℝ (Set.range (e ∘ r)) := by
    change e.toAffineMap '' convexHull ℝ (Set.range r) = _
    rw [e.toAffineMap.image_convexHull]
    congr 1
    ext x
    simp [Set.mem_image]
  have himage := congrArg (fun A : Set Plane => e '' A) href'
  rw [Set.image_union, hImageHull, hImageHull, hImageHull] at himage
  have hcomp0 : e ∘ ![s 0, s 2, AffineMap.lineMap (s 0) (s 1) c] =
      ![p 0, p 2, AffineMap.lineMap (p 0) (p 1) c] := by
    funext i
    fin_cases i
    · exact triangleAffineEquiv_apply s p standardTrianglePosition_affineIndependent hp 0
    · exact triangleAffineEquiv_apply s p standardTrianglePosition_affineIndependent hp 2
    · exact triangleAffineEquiv_apply_lineMap s p
        standardTrianglePosition_affineIndependent hp 0 1 c
  have hcomp1 : e ∘ ![s 1, s 2, AffineMap.lineMap (s 0) (s 1) c] =
      ![p 1, p 2, AffineMap.lineMap (p 0) (p 1) c] := by
    funext i
    fin_cases i
    · exact triangleAffineEquiv_apply s p standardTrianglePosition_affineIndependent hp 1
    · exact triangleAffineEquiv_apply s p standardTrianglePosition_affineIndependent hp 2
    · exact triangleAffineEquiv_apply_lineMap s p
        standardTrianglePosition_affineIndependent hp 0 1 c
  have hcomp : e ∘ s = p := by
    funext i
    exact triangleAffineEquiv_apply s p standardTrianglePosition_affineIndependent hp i
  rw [hcomp0, hcomp1, hcomp] at himage
  exact himage

 
def diamondLeftRegion : Set Plane :=
  convexHull ℝ (Set.range ![planePoint 0 2, planePoint 0 (-2), planePoint (-1) 0])

 
def diamondRightRegion : Set Plane :=
  convexHull ℝ (Set.range ![planePoint 0 2, planePoint 0 (-2), planePoint 1 0])

 
def diamondPatch : Set Plane := diamondLeftRegion ∪ diamondRightRegion


private theorem diamondCenter_lineMap (a : ℝ) :
    AffineMap.lineMap (planePoint 0 2) (planePoint 0 (-2)) ((2 - a) / 4) =
      planePoint 0 a := by
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply, planePoint] ; ring

private theorem diamondLeft_affineIndependent :
    AffineIndependent ℝ ![planePoint 0 2, planePoint 0 (-2), planePoint (-1) 0] := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  norm_num [planePoint, PiLp.sub_apply]

private theorem diamondRight_affineIndependent :
    AffineIndependent ℝ ![planePoint 0 2, planePoint 0 (-2), planePoint 1 0] := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  norm_num [planePoint, PiLp.sub_apply]

theorem diamondFan_left_union {a : ℝ} (ha0 : -2 < a) (ha1 : a < 2) :
    convexHull ℝ (diamondFanPosition a '' (({0, 4, 2} : Finset (Fin 5)) : Set _)) ∪
        convexHull ℝ (diamondFanPosition a '' (({0, 3, 4} : Finset (Fin 5)) : Set _)) =
      diamondLeftRegion := by
  have hc0 : 0 < (2 - a) / 4 := by linarith
  have hc1 : (2 - a) / 4 < 1 := by linarith
  have hsplit := triangle_edge_split_union
    ![planePoint 0 2, planePoint 0 (-2), planePoint (-1) 0]
    diamondLeft_affineIndependent ((2 - a) / 4) hc0 hc1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hsplit
  rw [diamondCenter_lineMap] at hsplit
  have htop : diamondFanPosition a '' (({0, 4, 2} : Finset (Fin 5)) : Set _) =
      ({planePoint 0 a, planePoint (-1) 0, planePoint 0 2} : Set Plane) := by
    ext x
    simp [diamondFanPosition]
    tauto
  have hbottom : diamondFanPosition a '' (({0, 3, 4} : Finset (Fin 5)) : Set _) =
      ({planePoint 0 a, planePoint (-1) 0, planePoint 0 (-2)} : Set Plane) := by
    ext x
    simp [diamondFanPosition]
    tauto
  have houter : Set.range ![planePoint 0 2, planePoint 0 (-2), planePoint (-1) 0] =
      ({planePoint (-1) 0, planePoint 0 (-2), planePoint 0 2} : Set Plane) := by
    ext x
    simp
  rw [htop, hbottom, diamondLeftRegion, houter]
  simpa using hsplit

theorem diamondFan_right_union {a : ℝ} (ha0 : -2 < a) (ha1 : a < 2) :
    convexHull ℝ (diamondFanPosition a '' (({1, 2, 4} : Finset (Fin 5)) : Set _)) ∪
        convexHull ℝ (diamondFanPosition a '' (({1, 4, 3} : Finset (Fin 5)) : Set _)) =
      diamondRightRegion := by
  have hc0 : 0 < (2 - a) / 4 := by linarith
  have hc1 : (2 - a) / 4 < 1 := by linarith
  have hsplit := triangle_edge_split_union
    ![planePoint 0 2, planePoint 0 (-2), planePoint 1 0]
    diamondRight_affineIndependent ((2 - a) / 4) hc0 hc1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hsplit
  rw [diamondCenter_lineMap] at hsplit
  have htop : diamondFanPosition a '' (({1, 2, 4} : Finset (Fin 5)) : Set _) =
      ({planePoint 0 a, planePoint 1 0, planePoint 0 2} : Set Plane) := by
    ext x
    simp [diamondFanPosition]
    tauto
  have hbottom : diamondFanPosition a '' (({1, 4, 3} : Finset (Fin 5)) : Set _) =
      ({planePoint 0 a, planePoint 1 0, planePoint 0 (-2)} : Set Plane) := by
    ext x
    simp [diamondFanPosition]
    tauto
  have houter : Set.range ![planePoint 0 2, planePoint 0 (-2), planePoint 1 0] =
      ({planePoint 1 0, planePoint 0 (-2), planePoint 0 2} : Set Plane) := by
    ext x
    simp
  rw [htop, hbottom, diamondRightRegion, houter]
  simpa using hsplit

private theorem diamondFan_inter_02_12 {a : ℝ} (ha0 : -2 < a) (ha1 : a < 2) :
    convexHull ℝ (diamondFanPosition a '' (({0, 4, 2} : Finset (Fin 5)) : Set _)) ∩
        convexHull ℝ (diamondFanPosition a '' (({1, 2, 4} : Finset (Fin 5)) : Set _)) =
      convexHull ℝ (diamondFanPosition a ''
        ((({0, 4, 2} : Finset (Fin 5)) ∩ {1, 2, 4} : Finset (Fin 5)) : Set _)) := by
  apply convexHull_image_inter_of_affine_separation (diamondFanPosition a)
    (diamondFanPosition_injective ha0 ha1) {0, 4, 2} {1, 2, 4} (-diamondVerticalAffine)
  all_goals
    intro v hv
    fin_cases v <;> simp at hv ⊢

private theorem diamondFan_inter_03_13 {a : ℝ} (ha0 : -2 < a) (ha1 : a < 2) :
    convexHull ℝ (diamondFanPosition a '' (({0, 3, 4} : Finset (Fin 5)) : Set _)) ∩
        convexHull ℝ (diamondFanPosition a '' (({1, 4, 3} : Finset (Fin 5)) : Set _)) =
      convexHull ℝ (diamondFanPosition a ''
        ((({0, 3, 4} : Finset (Fin 5)) ∩ {1, 4, 3} : Finset (Fin 5)) : Set _)) := by
  apply convexHull_image_inter_of_affine_separation (diamondFanPosition a)
    (diamondFanPosition_injective ha0 ha1) {0, 3, 4} {1, 4, 3} (-diamondVerticalAffine)
  all_goals
    intro v hv
    fin_cases v <;> simp at hv ⊢

private theorem diamondFan_inter_02_03 {a : ℝ} (ha0 : -2 < a) (ha1 : a < 2) :
    convexHull ℝ (diamondFanPosition a '' (({0, 4, 2} : Finset (Fin 5)) : Set _)) ∩
        convexHull ℝ (diamondFanPosition a '' (({0, 3, 4} : Finset (Fin 5)) : Set _)) =
      convexHull ℝ (diamondFanPosition a ''
        ((({0, 4, 2} : Finset (Fin 5)) ∩ {0, 3, 4} : Finset (Fin 5)) : Set _)) := by
  apply convexHull_image_inter_of_affine_separation (diamondFanPosition a)
    (diamondFanPosition_injective ha0 ha1) {0, 4, 2} {0, 3, 4} (-diamondLeftAffine a)
  all_goals
    intro v hv
    fin_cases v <;> simp [diamondLeftAffine_apply] at hv ⊢ ; linarith

private theorem diamondFan_inter_12_13 {a : ℝ} (ha0 : -2 < a) (ha1 : a < 2) :
    convexHull ℝ (diamondFanPosition a '' (({1, 2, 4} : Finset (Fin 5)) : Set _)) ∩
        convexHull ℝ (diamondFanPosition a '' (({1, 4, 3} : Finset (Fin 5)) : Set _)) =
      convexHull ℝ (diamondFanPosition a ''
        ((({1, 2, 4} : Finset (Fin 5)) ∩ {1, 4, 3} : Finset (Fin 5)) : Set _)) := by
  apply convexHull_image_inter_of_affine_separation (diamondFanPosition a)
    (diamondFanPosition_injective ha0 ha1) {1, 2, 4} {1, 4, 3} (diamondRightAffine a)
  all_goals
    intro v hv
    fin_cases v <;> simp [diamondRightAffine_apply] at hv ⊢ ; linarith

private theorem diamondFan_inter_02_13 {a : ℝ} (ha0 : -2 < a) (ha1 : a < 2) :
    convexHull ℝ (diamondFanPosition a '' (({0, 4, 2} : Finset (Fin 5)) : Set _)) ∩
        convexHull ℝ (diamondFanPosition a '' (({1, 4, 3} : Finset (Fin 5)) : Set _)) =
      convexHull ℝ (diamondFanPosition a ''
        ((({0, 4, 2} : Finset (Fin 5)) ∩ {1, 4, 3} : Finset (Fin 5)) : Set _)) := by
  let s : Finset (Fin 5) := {0, 4, 2}
  let t : Finset (Fin 5) := {1, 4, 3}
  let upperEdge : Finset (Fin 5) := {4, 2}
  let lowerEdge : Finset (Fin 5) := {4, 3}
  have hUpper :
      convexHull ℝ (diamondFanPosition a '' (s : Set (Fin 5))) ∩
          {p | (-diamondVerticalAffine) p = 0} =
        convexHull ℝ (diamondFanPosition a '' (upperEdge : Set (Fin 5))) := by
    have h := convexHull_inter_affine_zero_of_nonneg
      (s.image (diamondFanPosition a)) (-diamondVerticalAffine) (by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> simp [s] at hv ⊢)
    have hfilter : (s.image (diamondFanPosition a)).filter
        (fun p => (-diamondVerticalAffine) p = 0) =
        upperEdge.image (diamondFanPosition a) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hz⟩
        refine ⟨v, ?_, rfl⟩
        fin_cases v <;> simp [s, upperEdge] at hv hz ⊢
      · rintro ⟨v, hv, rfl⟩
        refine ⟨⟨v, ?_, rfl⟩, ?_⟩
        · fin_cases v <;> simp [s, upperEdge] at hv ⊢
        · fin_cases v <;> simp [upperEdge] at hv ⊢
    rw [hfilter] at h
    simpa only [Finset.coe_image] using h
  have hLower :
      convexHull ℝ (diamondFanPosition a '' (t : Set (Fin 5))) ∩
          {p | diamondVerticalAffine p = 0} =
        convexHull ℝ (diamondFanPosition a '' (lowerEdge : Set (Fin 5))) := by
    have h := convexHull_inter_affine_zero_of_nonneg
      (t.image (diamondFanPosition a)) diamondVerticalAffine (by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> simp [t] at hv ⊢)
    have hfilter : (t.image (diamondFanPosition a)).filter
        (fun p => diamondVerticalAffine p = 0) =
        lowerEdge.image (diamondFanPosition a) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hz⟩
        refine ⟨v, ?_, rfl⟩
        fin_cases v <;> simp [t, lowerEdge] at hv hz ⊢
      · rintro ⟨v, hv, rfl⟩
        refine ⟨⟨v, ?_, rfl⟩, ?_⟩
        · fin_cases v <;> simp [t, lowerEdge] at hv ⊢
        · fin_cases v <;> simp [lowerEdge] at hv ⊢
    rw [hfilter] at h
    simpa only [Finset.coe_image] using h
  let horizontal : Plane →ᵃ[ℝ] ℝ := cartesianY - AffineMap.const ℝ Plane a
  have hEdges :
      convexHull ℝ (diamondFanPosition a '' (upperEdge : Set (Fin 5))) ∩
          convexHull ℝ (diamondFanPosition a '' (lowerEdge : Set (Fin 5))) =
        {diamondFanPosition a 4} := by
    have h := convexHull_inter_of_affine_separation
      (upperEdge.image (diamondFanPosition a))
      (lowerEdge.image (diamondFanPosition a))
      ({diamondFanPosition a 4} : Finset Plane) horizontal
      (by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> simp [upperEdge, horizontal] at hv ⊢ ; linarith)
      (by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> simp [lowerEdge, horizontal] at hv ⊢ ; linarith)
      (by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hz⟩
          fin_cases v <;> simp [upperEdge, horizontal] at hv hz ⊢ ; linarith
        · rintro rfl
          exact ⟨⟨4, by simp [upperEdge]⟩, by simp [horizontal]⟩)
      (by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hz⟩
          fin_cases v <;> simp [lowerEdge, horizontal] at hv hz ⊢ ; linarith
        · rintro rfl
          exact ⟨⟨4, by simp [lowerEdge]⟩, by simp [horizontal]⟩)
    simpa only [Finset.coe_image, Finset.coe_singleton, convexHull_singleton] using h
  change convexHull ℝ (diamondFanPosition a '' (s : Set (Fin 5))) ∩
      convexHull ℝ (diamondFanPosition a '' (t : Set (Fin 5))) = _
  apply Set.Subset.antisymm
  · intro p hp
    have hxle : p 0 ≤ 0 := by
      apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage diamondVerticalAffine) hp.1
      rintro q ⟨v, hv, rfl⟩
      fin_cases v <;> simp [s] at hv ⊢
    have hxge : 0 ≤ p 0 := by
      apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage diamondVerticalAffine) hp.2
      rintro q ⟨v, hv, rfl⟩
      fin_cases v <;> simp [t] at hv ⊢
    have hxzero : diamondVerticalAffine p = 0 := by
      change p 0 = 0
      linarith
    have hpUpper : p ∈ convexHull ℝ
        (diamondFanPosition a '' (upperEdge : Set (Fin 5))) := by
      rw [← hUpper]
      exact ⟨hp.1, by simpa using hxzero⟩
    have hpLower : p ∈ convexHull ℝ
        (diamondFanPosition a '' (lowerEdge : Set (Fin 5))) := by
      rw [← hLower]
      exact ⟨hp.2, hxzero⟩
    have hpBoth : p ∈ convexHull ℝ
        (diamondFanPosition a '' (upperEdge : Set (Fin 5))) ∩
          convexHull ℝ (diamondFanPosition a '' (lowerEdge : Set (Fin 5))) :=
      ⟨hpUpper, hpLower⟩
    rw [hEdges] at hpBoth
    have hp4 : p = diamondFanPosition a 4 := Set.mem_singleton_iff.mp hpBoth
    subst p
    exact subset_convexHull ℝ _ ⟨4, by simp [], rfl⟩
  · intro p hp
    exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hp,
      convexHull_mono (Set.image_mono Finset.inter_subset_right) hp⟩

private theorem diamondFan_inter_12_03 {a : ℝ} (ha0 : -2 < a) (ha1 : a < 2) :
    convexHull ℝ (diamondFanPosition a '' (({1, 2, 4} : Finset (Fin 5)) : Set _)) ∩
        convexHull ℝ (diamondFanPosition a '' (({0, 3, 4} : Finset (Fin 5)) : Set _)) =
      convexHull ℝ (diamondFanPosition a ''
        ((({1, 2, 4} : Finset (Fin 5)) ∩ {0, 3, 4} : Finset (Fin 5)) : Set _)) := by
  let s : Finset (Fin 5) := {1, 2, 4}
  let t : Finset (Fin 5) := {0, 3, 4}
  let upperEdge : Finset (Fin 5) := {2, 4}
  let lowerEdge : Finset (Fin 5) := {3, 4}
  have hUpper :
      convexHull ℝ (diamondFanPosition a '' (s : Set (Fin 5))) ∩
          {p | diamondVerticalAffine p = 0} =
        convexHull ℝ (diamondFanPosition a '' (upperEdge : Set (Fin 5))) := by
    have h := convexHull_inter_affine_zero_of_nonneg
      (s.image (diamondFanPosition a)) diamondVerticalAffine (by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> simp [s] at hv ⊢)
    have hfilter : (s.image (diamondFanPosition a)).filter
        (fun p => diamondVerticalAffine p = 0) =
        upperEdge.image (diamondFanPosition a) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hz⟩
        refine ⟨v, ?_, rfl⟩
        fin_cases v <;> simp [s, upperEdge] at hv hz ⊢
      · rintro ⟨v, hv, rfl⟩
        refine ⟨⟨v, ?_, rfl⟩, ?_⟩
        · fin_cases v <;> simp [s, upperEdge] at hv ⊢
        · fin_cases v <;> simp [upperEdge] at hv ⊢
    rw [hfilter] at h
    simpa only [Finset.coe_image] using h
  have hLower :
      convexHull ℝ (diamondFanPosition a '' (t : Set (Fin 5))) ∩
          {p | (-diamondVerticalAffine) p = 0} =
        convexHull ℝ (diamondFanPosition a '' (lowerEdge : Set (Fin 5))) := by
    have h := convexHull_inter_affine_zero_of_nonneg
      (t.image (diamondFanPosition a)) (-diamondVerticalAffine) (by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> simp [t] at hv ⊢)
    have hfilter : (t.image (diamondFanPosition a)).filter
        (fun p => (-diamondVerticalAffine) p = 0) =
        lowerEdge.image (diamondFanPosition a) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hz⟩
        refine ⟨v, ?_, rfl⟩
        fin_cases v <;> simp [t, lowerEdge] at hv hz ⊢
      · rintro ⟨v, hv, rfl⟩
        refine ⟨⟨v, ?_, rfl⟩, ?_⟩
        · fin_cases v <;> simp [t, lowerEdge] at hv ⊢
        · fin_cases v <;> simp [lowerEdge] at hv ⊢
    rw [hfilter] at h
    simpa only [Finset.coe_image] using h
  let horizontal : Plane →ᵃ[ℝ] ℝ := cartesianY - AffineMap.const ℝ Plane a
  have hEdges :
      convexHull ℝ (diamondFanPosition a '' (upperEdge : Set (Fin 5))) ∩
          convexHull ℝ (diamondFanPosition a '' (lowerEdge : Set (Fin 5))) =
        {diamondFanPosition a 4} := by
    have h := convexHull_inter_of_affine_separation
      (upperEdge.image (diamondFanPosition a))
      (lowerEdge.image (diamondFanPosition a))
      ({diamondFanPosition a 4} : Finset Plane) horizontal
      (by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> simp [upperEdge, horizontal] at hv ⊢ ; linarith)
      (by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> simp [lowerEdge, horizontal] at hv ⊢ ; linarith)
      (by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hz⟩
          fin_cases v <;> simp [upperEdge, horizontal] at hv hz ⊢ ; linarith
        · rintro rfl
          exact ⟨⟨4, by simp [upperEdge]⟩, by simp [horizontal]⟩)
      (by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hz⟩
          fin_cases v <;> simp [lowerEdge, horizontal] at hv hz ⊢ ; linarith
        · rintro rfl
          exact ⟨⟨4, by simp [lowerEdge]⟩, by simp [horizontal]⟩)
    simpa only [Finset.coe_image, Finset.coe_singleton, convexHull_singleton] using h
  change convexHull ℝ (diamondFanPosition a '' (s : Set (Fin 5))) ∩
      convexHull ℝ (diamondFanPosition a '' (t : Set (Fin 5))) = _
  apply Set.Subset.antisymm
  · intro p hp
    have hxge : 0 ≤ p 0 := by
      apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage diamondVerticalAffine) hp.1
      rintro q ⟨v, hv, rfl⟩
      fin_cases v <;> simp [s] at hv ⊢
    have hxle : p 0 ≤ 0 := by
      apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage diamondVerticalAffine) hp.2
      rintro q ⟨v, hv, rfl⟩
      fin_cases v <;> simp [t] at hv ⊢
    have hxzero : diamondVerticalAffine p = 0 := by
      change p 0 = 0
      linarith
    have hpUpper : p ∈ convexHull ℝ
        (diamondFanPosition a '' (upperEdge : Set (Fin 5))) := by
      rw [← hUpper]
      exact ⟨hp.1, hxzero⟩
    have hpLower : p ∈ convexHull ℝ
        (diamondFanPosition a '' (lowerEdge : Set (Fin 5))) := by
      rw [← hLower]
      exact ⟨hp.2, by simpa using hxzero⟩
    have hpBoth : p ∈ convexHull ℝ
        (diamondFanPosition a '' (upperEdge : Set (Fin 5))) ∩
          convexHull ℝ (diamondFanPosition a '' (lowerEdge : Set (Fin 5))) :=
      ⟨hpUpper, hpLower⟩
    rw [hEdges] at hpBoth
    have hp4 : p = diamondFanPosition a 4 := Set.mem_singleton_iff.mp hpBoth
    subst p
    exact subset_convexHull ℝ _ ⟨4, by simp [], rfl⟩
  · intro p hp
    exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hp,
      convexHull_mono (Set.image_mono Finset.inter_subset_right) hp⟩

 
noncomputable def diamondFanMesh (a : ℝ) (ha0 : -2 < a) (ha1 : a < 2) : TriangleMesh where
  Vertex := Fin 5
  position := diamondFanPosition a
  position_injective := diamondFanPosition_injective ha0 ha1
  triangles := diamondFanTriangles
  card_triangle := by
    intro t ht
    simp only [diamondFanTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> decide
  affineIndependent_triangle := fun t ht =>
    diamondFan_affineIndependent ha0 ha1 ht
  triangle_inter := by
    intro s hs t ht
    simp only [diamondFanTriangles, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
    · simp
    · exact diamondFan_inter_02_12 ha0 ha1
    · exact diamondFan_inter_02_03 ha0 ha1
    · exact diamondFan_inter_02_13 ha0 ha1
    · simpa [Set.inter_comm, Finset.pair_comm] using diamondFan_inter_02_12 ha0 ha1
    · simp
    · exact diamondFan_inter_12_03 ha0 ha1
    · exact diamondFan_inter_12_13 ha0 ha1
    · simpa [Set.inter_comm] using diamondFan_inter_02_03 ha0 ha1
    · simpa [Set.inter_comm] using diamondFan_inter_12_03 ha0 ha1
    · simp
    · exact diamondFan_inter_03_13 ha0 ha1
    · simpa [Set.inter_comm] using diamondFan_inter_02_13 ha0 ha1
    · simpa [Set.inter_comm] using diamondFan_inter_12_13 ha0 ha1
    · simpa [Set.inter_comm, Finset.pair_comm] using diamondFan_inter_03_13 ha0 ha1
    · simp

theorem diamondFanMesh_support (a : ℝ) (ha0 : -2 < a) (ha1 : a < 2) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.support = diamondPatch := by
  rw [TriangleMesh.toPlaneComplex_support, diamondPatch,
    ← diamondFan_left_union ha0 ha1, ← diamondFan_right_union ha0 ha1]
  change (⋃ t ∈ diamondFanTriangles,
      convexHull ℝ (diamondFanPosition a '' (t : Set (Fin 5)))) = _
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨t, ht, hxt⟩
    simp only [diamondFanTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl hxt)
    · exact Or.inr (Or.inl hxt)
    · exact Or.inl (Or.inr hxt)
    · exact Or.inr (Or.inr hxt)
  · rintro ((hxt | hxt) | (hxt | hxt))
    · exact ⟨{0, 4, 2}, by simp [diamondFanTriangles], hxt⟩
    · exact ⟨{0, 3, 4}, by simp [diamondFanTriangles], hxt⟩
    · exact ⟨{1, 2, 4}, by simp [diamondFanTriangles], hxt⟩
    · exact ⟨{1, 4, 3}, by simp [diamondFanTriangles], hxt⟩

 
noncomputable def diamondSlackUR : Plane →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Plane 2 - 2 • cartesianX - cartesianY

 
noncomputable def diamondSlackUL : Plane →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Plane 2 + 2 • cartesianX - cartesianY

 
noncomputable def diamondSlackLR : Plane →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Plane 2 - 2 • cartesianX + cartesianY

 
noncomputable def diamondSlackLL : Plane →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Plane 2 + 2 • cartesianX + cartesianY


@[simp] theorem diamondSlackUR_eq (p : Plane) :
    diamondSlackUR p = 2 - 2 * p 0 - p 1 := by
  simp [diamondSlackUR]

@[simp] theorem diamondSlackUL_eq (p : Plane) :
    diamondSlackUL p = 2 + 2 * p 0 - p 1 := by
  simp [diamondSlackUL]

@[simp] theorem diamondSlackLR_eq (p : Plane) :
    diamondSlackLR p = 2 - 2 * p 0 + p 1 := by
  simp [diamondSlackLR]

@[simp] theorem diamondSlackLL_eq (p : Plane) :
    diamondSlackLL p = 2 + 2 * p 0 + p 1 := by
  simp [diamondSlackLL]

theorem diamondSlackUR_baryEval (a : ℝ) (ha0 : -2 < a) (ha1 : a < 2)
    (x : Fin 5 → ℝ) (hsum : ∑ v, x v = 1) :
    diamondSlackUR ((diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval x) =
      4 * x 0 + 4 * x 3 + (2 - a) * x 4 := by
  change diamondSlackUR (∑ v : Fin 5, x v • diamondFanPosition a v) = _
  rw [diamondSlackUR_eq]
  simp [diamondFanPosition, planePoint, Fin.sum_univ_succ] at hsum ⊢
  linarith

theorem diamondSlackUL_baryEval (a : ℝ) (ha0 : -2 < a) (ha1 : a < 2)
    (x : Fin 5 → ℝ) (hsum : ∑ v, x v = 1) :
    diamondSlackUL ((diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval x) =
      4 * x 1 + 4 * x 3 + (2 - a) * x 4 := by
  change diamondSlackUL (∑ v : Fin 5, x v • diamondFanPosition a v) = _
  rw [diamondSlackUL_eq]
  simp [diamondFanPosition, planePoint, Fin.sum_univ_succ] at hsum ⊢
  linarith

theorem diamondSlackLR_baryEval (a : ℝ) (ha0 : -2 < a) (ha1 : a < 2)
    (x : Fin 5 → ℝ) (hsum : ∑ v, x v = 1) :
    diamondSlackLR ((diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval x) =
      4 * x 0 + 4 * x 2 + (2 + a) * x 4 := by
  change diamondSlackLR (∑ v : Fin 5, x v • diamondFanPosition a v) = _
  rw [diamondSlackLR_eq]
  simp [diamondFanPosition, planePoint, Fin.sum_univ_succ] at hsum ⊢
  linarith

theorem diamondSlackLL_baryEval (a : ℝ) (ha0 : -2 < a) (ha1 : a < 2)
    (x : Fin 5 → ℝ) (hsum : ∑ v, x v = 1) :
    diamondSlackLL ((diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval x) =
      4 * x 1 + 4 * x 2 + (2 + a) * x 4 := by
  change diamondSlackLL (∑ v : Fin 5, x v • diamondFanPosition a v) = _
  rw [diamondSlackLL_eq]
  simp [diamondFanPosition, planePoint, Fin.sum_univ_succ] at hsum ⊢
  linarith

 
def InDiamond (p : Plane) : Prop :=
  0 ≤ diamondSlackUR p ∧ 0 ≤ diamondSlackUL p ∧
    0 ≤ diamondSlackLR p ∧ 0 ≤ diamondSlackLL p

theorem diamondPatch_eq_inDiamond : diamondPatch = {p | InDiamond p} := by
  apply Set.Subset.antisymm
  · rintro p (hp | hp)
    all_goals
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage _ ) hp
        rintro q ⟨i, rfl⟩
        fin_cases i <;> simp []
  · intro p hp
    rcases hp with ⟨hUR, hUL, hLR, hLL⟩
    rw [diamondSlackUR_eq] at hUR
    rw [diamondSlackUL_eq] at hUL
    rw [diamondSlackLR_eq] at hLR
    rw [diamondSlackLL_eq] at hLL
    by_cases hx : p 0 ≤ 0
    · left
      rw [diamondLeftRegion]
      let w : Fin 3 → ℝ :=
        ![(p 1 + 2 + 2 * p 0) / 4, (2 + 2 * p 0 - p 1) / 4, -p 0]
      apply mem_convexHull_range_fin3_of_weights _ p w
      · intro i
        fin_cases i <;> simp [w] <;>
          change 0 ≤ _ at hUR hUL hLR hLL <;> linarith
      · simp [w]
        ring
      · ext i
        fin_cases i <;> simp [w, planePoint]
        all_goals ring
    · right
      rw [diamondRightRegion]
      have hx' : 0 ≤ p 0 := le_of_not_ge hx
      let w : Fin 3 → ℝ :=
        ![(p 1 + 2 - 2 * p 0) / 4, (2 - 2 * p 0 - p 1) / 4, p 0]
      apply mem_convexHull_range_fin3_of_weights _ p w
      · intro i
        fin_cases i <;> simp [w] <;>
          change 0 ≤ _ at hUR hUL hLR hLL <;> linarith
      · simp [w]
        ring
      · ext i
        fin_cases i <;> simp [w, planePoint]
        all_goals ring

 
def StrictlyInDiamond : Set Plane :=
  {p | 0 < diamondSlackUR p ∧ 0 < diamondSlackUL p ∧
    0 < diamondSlackLR p ∧ 0 < diamondSlackLL p}

theorem baryEval_mem_strictlyInDiamond_of_center_pos (a : ℝ) (ha0 : -2 < a) (ha1 : a < 2)
    (x : Fin 5 → ℝ) (h0 : ∀ v, 0 ≤ x v) (hsum : ∑ v, x v = 1) (h4 : 0 < x 4) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval x ∈ StrictlyInDiamond := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diamondSlackUR_baryEval a ha0 ha1 x hsum]
    nlinarith [h0 0, h0 3]
  · rw [diamondSlackUL_baryEval a ha0 ha1 x hsum]
    nlinarith [h0 1, h0 3]
  · rw [diamondSlackLR_baryEval a ha0 ha1 x hsum]
    nlinarith [h0 0, h0 2]
  · rw [diamondSlackLL_baryEval a ha0 ha1 x hsum]
    nlinarith [h0 1, h0 2]

theorem isOpen_strictlyInDiamond : IsOpen StrictlyInDiamond := by
  change IsOpen ((diamondSlackUR ⁻¹' Set.Ioi 0) ∩
    ((diamondSlackUL ⁻¹' Set.Ioi 0) ∩ ((diamondSlackLR ⁻¹' Set.Ioi 0) ∩
      (diamondSlackLL ⁻¹' Set.Ioi 0))))
  exact (isOpen_Ioi.preimage diamondSlackUR.continuous_of_finiteDimensional).inter
    ((isOpen_Ioi.preimage diamondSlackUL.continuous_of_finiteDimensional).inter
      ((isOpen_Ioi.preimage diamondSlackLR.continuous_of_finiteDimensional).inter
        (isOpen_Ioi.preimage diamondSlackLL.continuous_of_finiteDimensional)))

theorem strictlyInDiamond_subset_patch : StrictlyInDiamond ⊆ diamondPatch := by
  rw [diamondPatch_eq_inDiamond]
  rintro p ⟨hUR, hUL, hLR, hLL⟩
  exact ⟨hUR.le, hUL.le, hLR.le, hLL.le⟩

theorem strictlyInDiamond_subset_interior : StrictlyInDiamond ⊆ interior diamondPatch :=
  interior_maximal strictlyInDiamond_subset_patch isOpen_strictlyInDiamond

 
noncomputable def diamondFanReposition (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) : TriangleMesh :=
  (diamondFanMesh a ha0 ha1).reposition (diamondFanPosition b)
    (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter

theorem diamondFanReposition_support (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) :
    (diamondFanReposition a b ha0 ha1 hb0 hb1).toPlaneComplex.support = diamondPatch := by
  rw [TriangleMesh.toPlaneComplex_support]
  change (⋃ t ∈ diamondFanTriangles,
    convexHull ℝ (diamondFanPosition b '' (t : Set (Fin 5)))) = diamondPatch
  simpa only [TriangleMesh.toPlaneComplex_support, diamondFanMesh] using
    diamondFanMesh_support b hb0 hb1

theorem diamondFanReposition_support_eq_source (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) :
    (diamondFanReposition a b ha0 ha1 hb0 hb1).toPlaneComplex.support =
      (diamondFanMesh a ha0 ha1).toPlaneComplex.support :=
  (diamondFanReposition_support a b ha0 ha1 hb0 hb1).trans
    (diamondFanMesh_support a ha0 ha1).symm

theorem diamondFanReposition_baryEval_eq_of_center_zero (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2)
    (x : Fin 5 → ℝ) (h4 : x 4 = 0) :
    (diamondFanReposition a b ha0 ha1 hb0 hb1).toPlaneComplex.baryEval x =
      (diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval x := by
  change (∑ v : Fin 5, x v • diamondFanPosition b v) =
    ∑ v : Fin 5, x v • diamondFanPosition a v
  simp [diamondFanPosition, Fin.sum_univ_succ, h4]

 
noncomputable def diamondFanSupportHomeomorph (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.support ≃ₜ
      (diamondFanReposition a b ha0 ha1 hb0 hb1).toPlaneComplex.support :=
  (diamondFanMesh a ha0 ha1).repositionHomeomorph (diamondFanPosition b)
    (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter

 
noncomputable def diamondFanCenterRealization (a : ℝ) (ha0 : -2 < a) (ha1 : a < 2) :
    GeometricRealization (Fin 5) (diamondFanMesh a ha0 ha1).toPlaneComplex.cells := by
  let x : Fin 5 → ℝ := Pi.single 4 1
  refine ⟨x, single_mem_stdSimplex ℝ 4, {0, 4, 2}, ?_, ?_⟩
  · simp [PlaneComplex.cells, TriangleMesh.toPlaneComplex, TriangleMesh.faces,
      diamondFanMesh, diamondFanTriangles]
  · intro v hv
    simp only [x, Pi.single_apply]
    split_ifs with h
    · subst v
      simp at hv
    · rfl

@[simp] theorem diamondFanCenterRealization_baryEval (a : ℝ) (ha0 : -2 < a) (ha1 : a < 2) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval
        (diamondFanCenterRealization a ha0 ha1).1 = planePoint 0 a := by
  change (∑ v : Fin 5, Pi.single 4 1 v • diamondFanPosition a v) = planePoint 0 a
  simp [Pi.single_apply]


noncomputable def diamondFanPatchHomeomorph (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.support ≃ₜ
      (diamondFanMesh a ha0 ha1).toPlaneComplex.support :=
  (diamondFanSupportHomeomorph a b ha0 ha1 hb0 hb1).trans
    (Homeomorph.setCongr (diamondFanReposition_support_eq_source a b ha0 ha1 hb0 hb1))

theorem diamondFanPatchHomeomorph_apply_val (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2)
    (z : (diamondFanMesh a ha0 ha1).toPlaneComplex.support) :
    (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1 z : Plane) =
      (diamondFanSupportHomeomorph a b ha0 ha1 hb0 hb1 z : Plane) := by
  simp only [diamondFanPatchHomeomorph, Homeomorph.trans_apply]
  apply coe_setCongr_apply

theorem diamondFanPatchHomeomorph_fixed_frontier (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2)
    (p : Plane) (hp : p ∈ frontier (diamondFanMesh a ha0 ha1).toPlaneComplex.support) :
    (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1
      ⟨p,
        (diamondFanMesh a ha0 ha1).toPlaneComplex.isCompact_support.isClosed.frontier_subset hp⟩
      : Plane) = p := by
  let e := (diamondFanMesh a ha0 ha1).toPlaneComplex.realizationHomeomorph
    (diamondFanMesh a ha0 ha1).toPlaneComplex_isPure2
  let z : (diamondFanMesh a ha0 ha1).toPlaneComplex.support :=
    ⟨p, (diamondFanMesh a ha0 ha1).toPlaneComplex.isCompact_support.isClosed.frontier_subset hp⟩
  let x : GeometricRealization (Fin 5)
      (diamondFanMesh a ha0 ha1).toPlaneComplex.cells := e.symm z
  let weights : Fin 5 → ℝ := x.1
  have hxstd : weights ∈ stdSimplex ℝ (Fin 5) := by
    simpa only [weights, diamondFanMesh, TriangleMesh.toPlaneComplex] using x.property.1
  have hxeval : (diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval weights = p := by
    have he : e x = z := e.apply_symm_apply z
    exact congrArg Subtype.val he
  have hx4 : weights 4 = 0 := by
    by_contra hne
    have hpos : 0 < weights 4 := lt_of_le_of_ne (hxstd.1 4) (Ne.symm hne)
    have hstrict := baryEval_mem_strictlyInDiamond_of_center_pos a ha0 ha1 weights
      hxstd.1 hxstd.2 hpos
    have hint : p ∈ interior diamondPatch := by
      rw [← hxeval]
      exact strictlyInDiamond_subset_interior hstrict
    have hfront : p ∈ frontier diamondPatch := by
      simpa only [diamondFanMesh_support a ha0 ha1] using hp
    exact (Set.disjoint_left.1 disjoint_interior_frontier hint hfront)
  have hbary :
      (diamondFanReposition a b ha0 ha1 hb0 hb1).toPlaneComplex.baryEval weights = p :=
    (diamondFanReposition_baryEval_eq_of_center_zero a b ha0 ha1 hb0 hb1 weights hx4).trans
      hxeval
  have hmove : (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1 z : Plane) =
      (diamondFanReposition a b ha0 ha1 hb0 hb1).toPlaneComplex.baryEval
        (((diamondFanMesh a ha0 ha1).toPlaneComplex.realizationHomeomorph
          (diamondFanMesh a ha0 ha1).toPlaneComplex_isPure2).symm z).1 := by
    exact TriangleMesh.coe_repositionHomeomorph_trans_setCongr_apply
      (diamondFanMesh a ha0 ha1) (diamondFanPosition b)
      (diamondFanPosition_injective hb0 hb1)
      (diamondFanMesh b hb0 hb1).affineIndependent_triangle
      (diamondFanMesh b hb0 hb1).triangle_inter
      (diamondFanReposition_support_eq_source a b ha0 ha1 hb0 hb1) z
  calc
    (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1
        ⟨p,
          (diamondFanMesh a ha0 ha1).toPlaneComplex.isCompact_support.isClosed.frontier_subset hp⟩ :
      Plane) = (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1 z : Plane) := rfl
    _ = _ := hmove
    _ = p := by simpa only [weights, x, e] using hbary

 
noncomputable def diamondFanAmbientHomeomorph (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) : Plane ≃ₜ Plane :=
  (diamondFanMesh a ha0 ha1).ambientRepositionHomeomorph (diamondFanPosition b)
    (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter
    (diamondFanReposition_support_eq_source a b ha0 ha1 hb0 hb1)
    (diamondFanPatchHomeomorph_fixed_frontier a b ha0 ha1 hb0 hb1)


theorem diamondFanAmbientHomeomorph_eqOn_compl (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) :
    Set.EqOn (diamondFanAmbientHomeomorph a b ha0 ha1 hb0 hb1) id diamondPatchᶜ := by
  intro p hp
  apply (diamondFanMesh a ha0 ha1).ambientRepositionHomeomorph_eqOn_compl
    (diamondFanPosition b) (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter
    (diamondFanReposition_support_eq_source a b ha0 ha1 hb0 hb1)
    (diamondFanPatchHomeomorph_fixed_frontier a b ha0 ha1 hb0 hb1)
  rwa [diamondFanMesh_support a ha0 ha1]

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.FreeTriangle -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

namespace TriangleMesh

variable (M : TriangleMesh)

 
def triangleCarrier (t : Finset M.Vertex) : Set Plane :=
  convexHull ℝ (M.position '' (t : Set M.Vertex))

 
def edges : Finset (Finset M.Vertex) :=
  M.triangles.biUnion fun t => t.powersetCard 2

 
def incidentTriangles (e : Finset M.Vertex) : Finset (Finset M.Vertex) :=
  M.triangles.filter fun t => e ⊆ t

 
def IsBoundaryEdge (e : Finset M.Vertex) : Prop :=
  e ∈ M.edges ∧ (M.incidentTriangles e).card = 1


def IsFreeTriangle (t : Finset M.Vertex) : Prop :=
  t ∈ M.triangles ∧ ∃ e, M.IsBoundaryEdge e ∧ e ⊆ t

 
def triangleEdges (t : Finset M.Vertex) : Finset (Finset M.Vertex) :=
  t.powersetCard 2

 
noncomputable def boundaryEdges (t : Finset M.Vertex) : Finset (Finset M.Vertex) :=
  by
    classical
    exact (M.triangleEdges t).filter M.IsBoundaryEdge

 
noncomputable def allBoundaryEdges : Finset (Finset M.Vertex) := by
  classical
  exact M.edges.filter M.IsBoundaryEdge

theorem mem_allBoundaryEdges_iff {e : Finset M.Vertex} :
    e ∈ M.allBoundaryEdges ↔ M.IsBoundaryEdge e := by
  classical
  simp [allBoundaryEdges, IsBoundaryEdge]

 
noncomputable def boundaryCarrier : Set Plane :=
  ⋃ e ∈ M.allBoundaryEdges, convexHull ℝ (M.position '' (e : Set M.Vertex))

theorem isCompact_boundaryCarrier : IsCompact M.boundaryCarrier := by
  classical
  exact M.allBoundaryEdges.finite_toSet.isCompact_biUnion fun e _ =>
    (e.finite_toSet.image M.position).isCompact_convexHull ℝ

theorem card_of_mem_edges {e : Finset M.Vertex} (he : e ∈ M.edges) : e.card = 2 := by
  obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_powersetCard.mp het).2

theorem mem_incidentTriangles_iff {e t : Finset M.Vertex} :
    t ∈ M.incidentTriangles e ↔ t ∈ M.triangles ∧ e ⊆ t := by
  simp [incidentTriangles]

theorem frontier_biUnion_subset (F : Finset (Finset M.Vertex)) :
    frontier (⋃ t ∈ F, M.triangleCarrier t) ⊆
      ⋃ t ∈ F, frontier (M.triangleCarrier t) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert t F ht ih =>
      simpa [ht] using (frontier_union_subset (M.triangleCarrier t)
        (⋃ u ∈ F, M.triangleCarrier u)).trans
          (Set.union_subset_union Set.inter_subset_left (Set.inter_subset_right.trans ih))

 
noncomputable def triangleIndexEquiv {t : Finset M.Vertex} (ht : t ∈ M.triangles) :
    Fin 3 ≃ t :=
  Fintype.equivOfCardEq (by simpa using (M.card_triangle t ht).symm)

 
noncomputable def triangleAffineBasis {t : Finset M.Vertex} (ht : t ∈ M.triangles) :
    AffineBasis (Fin 3) ℝ Plane := by
  let e := M.triangleIndexEquiv ht
  let p : Fin 3 → Plane := fun i => M.position (e i)
  have hp : AffineIndependent ℝ p :=
    (M.affineIndependent_triangle t ht).comp_embedding e.toEmbedding
  refine ⟨p, hp, ?_⟩
  apply hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  simp [Plane]

theorem range_triangleAffineBasis {t : Finset M.Vertex} (ht : t ∈ M.triangles) :
    Set.range (M.triangleAffineBasis ht) = M.position '' (t : Set M.Vertex) := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨M.triangleIndexEquiv ht i, (M.triangleIndexEquiv ht i).property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    let w : t := ⟨v, hv⟩
    refine ⟨(M.triangleIndexEquiv ht).symm w, ?_⟩
    change M.position (M.triangleIndexEquiv ht ((M.triangleIndexEquiv ht).symm w)) =
      M.position v
    rw [Equiv.apply_symm_apply]

 
noncomputable def triangleEdgeOpposite {t : Finset M.Vertex} (ht : t ∈ M.triangles)
    (i : Fin 3) : Finset M.Vertex :=
  t.erase (M.triangleIndexEquiv ht i)

theorem triangleEdgeOpposite_card {t : Finset M.Vertex} (ht : t ∈ M.triangles) (i : Fin 3) :
    (M.triangleEdgeOpposite ht i).card = 2 := by
  rw [triangleEdgeOpposite, Finset.card_erase_of_mem (M.triangleIndexEquiv ht i).property,
    M.card_triangle t ht]

theorem triangleEdgeOpposite_subset {t : Finset M.Vertex} (ht : t ∈ M.triangles) (i : Fin 3) :
    M.triangleEdgeOpposite ht i ⊆ t :=
  Finset.erase_subset _ _

theorem image_compl_eq_triangleEdgeOpposite {t : Finset M.Vertex} (ht : t ∈ M.triangles)
    (i : Fin 3) :
    M.triangleAffineBasis ht '' ({i}ᶜ : Set (Fin 3)) =
      M.position '' (M.triangleEdgeOpposite ht i : Set M.Vertex) := by
  ext p
  constructor
  · rintro ⟨j, hji, rfl⟩
    refine ⟨M.triangleIndexEquiv ht j, ?_, rfl⟩
    exact Finset.mem_erase.mpr ⟨by simpa using hji, (M.triangleIndexEquiv ht j).property⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' := Finset.mem_erase.mp hv
    let w : t := ⟨v, hv'.2⟩
    refine ⟨(M.triangleIndexEquiv ht).symm w, ?_, ?_⟩
    · intro heq
      apply hv'.1
      have h := congrArg (fun j => ((M.triangleIndexEquiv ht j : t) : M.Vertex)) heq
      simpa [w] using h
    · change M.position (M.triangleIndexEquiv ht ((M.triangleIndexEquiv ht).symm w)) =
        M.position v
      rw [Equiv.apply_symm_apply]

 
theorem exists_edge_of_mem_frontier_triangle {t : Finset M.Vertex} (ht : t ∈ M.triangles)
    {p : Plane} (hp : p ∈ frontier (M.triangleCarrier t)) :
    ∃ e : Finset M.Vertex, e.card = 2 ∧ e ⊆ t ∧
      p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
  let b := M.triangleAffineBasis ht
  have hrange := M.range_triangleAffineBasis ht
  have hclosed : IsClosed (M.triangleCarrier t) :=
    (t.finite_toSet.image M.position).isClosed_convexHull ℝ
  have hpCarrier : p ∈ M.triangleCarrier t := hclosed.frontier_subset hp
  have hpNotInterior : p ∉ interior (M.triangleCarrier t) :=
    (mem_frontier_iff_notMem_interior hpCarrier).mp hp
  have hpHull : p ∈ convexHull ℝ (Set.range b) := by
    simpa only [b, hrange, triangleCarrier] using hpCarrier
  have hnonneg : ∀ i, 0 ≤ b.coord i p := by
    rw [b.convexHull_eq_nonneg_coord] at hpHull
    exact hpHull
  have hnotpos : ¬∀ i, 0 < b.coord i p := by
    intro hpos
    apply hpNotInterior
    rw [triangleCarrier, ← hrange, b.interior_convexHull]
    exact hpos
  push Not at hnotpos
  obtain ⟨i, hi⟩ := hnotpos
  have hzero : b.coord i p = 0 := le_antisymm hi (hnonneg i)
  let s : Finset (Fin 3) := Finset.univ.erase i
  have hsum : ∑ j ∈ s, b.coord j p = 1 := by
    have htotal := b.sum_coord_apply_eq_one p
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hzero, add_zero] at htotal
    exact htotal
  have hcenter : s.centerMass (fun j => b.coord j p) b = p := by
    rw [s.centerMass_eq_of_sum_1 _ hsum]
    calc
      (∑ j ∈ s, b.coord j p • b j) = ∑ j, b.coord j p • b j := by
        dsimp [s]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hzero, zero_smul, add_zero]
      _ = p := b.linear_combination_coord_eq_self p
  have hpEdge : p ∈ convexHull ℝ (b '' ({i}ᶜ : Set (Fin 3))) := by
    rw [← hcenter]
    apply s.centerMass_mem_convexHull
    · intro j _
      exact hnonneg j
    · rw [hsum]
      norm_num
    · intro j hj
      exact ⟨j, by simpa [s] using (Finset.mem_erase.mp hj).1, rfl⟩
  refine ⟨M.triangleEdgeOpposite ht i, M.triangleEdgeOpposite_card ht i,
    M.triangleEdgeOpposite_subset ht i, ?_⟩
  rwa [M.image_compl_eq_triangleEdgeOpposite ht i] at hpEdge

theorem oppositeCoord_eq_zero_of_mem_oppositeEdge (T : M.Triangle) (k : Fin 3)
    {p : Plane}
    (hp : p ∈ convexHull ℝ ((M.oppositeEdgePoints T k : Finset Plane) : Set Plane)) :
    M.oppositeCoord T k p = 0 := by
  have h := hp
  rw [← M.parent_inter_oppositeCoord_zero T k] at h
  exact h.2

 
theorem oppositeCoord_pos_of_mem_oppositeEdge_of_not_vertex (T : M.Triangle) (k j : Fin 3)
    (hjk : j ≠ k) {p : Plane}
    (hp : p ∈ convexHull ℝ ((M.oppositeEdgePoints T k : Finset Plane) : Set Plane))
    (hpv : ∀ i : Fin 3, p ≠ M.position (M.orderedVertex T i)) :
    0 < M.oppositeCoord T j p := by
  have hpParent : p ∈ convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) := by
    rw [← M.parent_inter_oppositeCoord_zero T k] at hp
    exact hp.1
  have hnonneg := M.oppositeCoord_nonneg_of_mem_parent T j hpParent
  apply lt_of_le_of_ne hnonneg
  intro hzero'
  have hzeroj : M.oppositeCoord T j p = 0 := hzero'.symm
  have hzerok := M.oppositeCoord_eq_zero_of_mem_oppositeEdge T k hp
  let b := affineBasisOfTriangle (M.position ∘ M.orderedVertex T)
    (M.orderedVertex_affineIndependent T)
  have hsum : b.coord 0 p + b.coord 1 p + b.coord 2 p = 1 := by
    simpa only [Fin.sum_univ_three] using b.sum_coord_apply_eq_one p
  change b.coord j p = 0 at hzeroj
  change b.coord k p = 0 at hzerok
  have eq_vertex_of_two_zero (r : Fin 3)
      (hz : ∀ l : Fin 3, l ≠ r → M.oppositeCoord T l p = 0) :
      p = M.position (M.orderedVertex T r) := by
    have hcoordr : M.oppositeCoord T r p = 1 := by
      fin_cases r
      · have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        change b.coord 1 p = 0 at h1
        change b.coord 2 p = 0 at h2
        change b.coord 0 p = 1
        linarith
      · have h0 := hz 0 (by decide)
        have h2 := hz 2 (by decide)
        change b.coord 0 p = 0 at h0
        change b.coord 2 p = 0 at h2
        change b.coord 1 p = 1
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hz 1 (by decide)
        change b.coord 0 p = 0 at h0
        change b.coord 1 p = 0 at h1
        change b.coord 2 p = 1
        linarith
    apply b.ext_elem
    intro l
    change M.oppositeCoord T l p =
      M.oppositeCoord T l (M.position (M.orderedVertex T r))
    rw [M.oppositeCoord_vertex]
    by_cases hl : l = r
    · subst l
      simpa using hcoordr
    · simpa [hl] using hz l hl
  have hpv' : ∃ r : Fin 3, p = M.position (M.orderedVertex T r) := by
    fin_cases k <;> fin_cases j
    · exact (hjk rfl).elim
    · refine ⟨2, eq_vertex_of_two_zero 2 (fun l hl => ?_)⟩
      fin_cases l <;>
        simp only [Fin.zero_eta, Fin.isValue, ne_eq, Fin.reduceEq,
          not_false_eq_true, Fin.mk_one, Fin.reduceFinMk, not_true_eq_false] at hl ⊢ <;>
        assumption
    · refine ⟨1, eq_vertex_of_two_zero 1 (fun l hl => ?_)⟩
      fin_cases l <;>
        simp only [Fin.zero_eta, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
          Fin.mk_one, not_true_eq_false, Fin.reduceFinMk, Fin.reduceEq] at hl ⊢ <;>
        assumption
    · refine ⟨2, eq_vertex_of_two_zero 2 (fun l hl => ?_)⟩
      fin_cases l <;>
        simp only [Fin.zero_eta, Fin.isValue, ne_eq, Fin.reduceEq,
          not_false_eq_true, Fin.mk_one, Fin.reduceFinMk, not_true_eq_false] at hl ⊢ <;>
        assumption
    · exact (hjk rfl).elim
    · refine ⟨0, eq_vertex_of_two_zero 0 (fun l hl => ?_)⟩
      fin_cases l <;>
        simp only [Fin.zero_eta, Fin.isValue, ne_eq, not_true_eq_false, Fin.mk_one,
          one_ne_zero, not_false_eq_true, Fin.reduceFinMk, Fin.reduceEq] at hl ⊢ <;>
        assumption
    · refine ⟨1, eq_vertex_of_two_zero 1 (fun l hl => ?_)⟩
      fin_cases l <;>
        simp only [Fin.zero_eta, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
          Fin.mk_one, not_true_eq_false, Fin.reduceFinMk, Fin.reduceEq] at hl ⊢ <;>
        assumption
    · refine ⟨0, eq_vertex_of_two_zero 0 (fun l hl => ?_)⟩
      fin_cases l <;>
        simp only [Fin.zero_eta, Fin.isValue, ne_eq, not_true_eq_false, Fin.mk_one,
          one_ne_zero, not_false_eq_true, Fin.reduceFinMk, Fin.reduceEq] at hl ⊢ <;>
        assumption
    · exact (hjk rfl).elim
  obtain ⟨r, hr⟩ := hpv'
  exact hpv r hr

theorem oppositeCoord_smul_eq_of_same_edge (T U : M.Triangle) (kT kU : Fin 3)
    (hedge : M.oppositeEdgePoints T kT = M.oppositeEdgePoints U kU) :
    (M.oppositeCoord T kT (M.position (M.orderedVertex U kU))) •
        M.oppositeCoord U kU = M.oppositeCoord T kT := by
  let bU := affineBasisOfTriangle (M.position ∘ M.orderedVertex U)
    (M.orderedVertex_affineIndependent U)
  apply AffineMap.ext_on bU.tot
  rintro x ⟨i, rfl⟩
  change M.oppositeCoord T kT (M.position (M.orderedVertex U kU)) *
      M.oppositeCoord U kU (M.position (M.orderedVertex U i)) =
    M.oppositeCoord T kT (M.position (M.orderedVertex U i))
  by_cases hi : i = kU
  · subst i
    simp
  · have hmemU : M.position (M.orderedVertex U i) ∈ M.oppositeEdgePoints U kU := by
      unfold oppositeEdgePoints
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
    have hmemT : M.position (M.orderedVertex U i) ∈ M.oppositeEdgePoints T kT := by
      rw [hedge]
      exact hmemU
    have hz := M.oppositeCoord_eq_zero_of_mem_oppositeEdge T kT
      (subset_convexHull ℝ _ hmemT)
    simp [M.oppositeCoord_vertex U kU i, Ne.symm hi, hz]

theorem oppositeCoord_ne_zero_of_same_edge (T U : M.Triangle) (kT kU : Fin 3)
    (hedge : M.oppositeEdgePoints T kT = M.oppositeEdgePoints U kU) :
    M.oppositeCoord T kT (M.position (M.orderedVertex U kU)) ≠ 0 := by
  intro hc
  have hrel := M.oppositeCoord_smul_eq_of_same_edge T U kT kU hedge
  rw [hc, zero_smul] at hrel
  have h := congrArg (fun f : Plane →ᵃ[ℝ] ℝ =>
    f (M.position (M.orderedVertex T kT))) hrel
  simp at h

theorem interior_triangleCarrier (T : M.Triangle) :
    interior (M.triangleCarrier T.1) =
      {p | ∀ i : Fin 3, 0 < M.oppositeCoord T i p} := by
  let b := affineBasisOfTriangle (M.position ∘ M.orderedVertex T)
    (M.orderedVertex_affineIndependent T)
  have hrange : Set.range b = M.position '' (T.1 : Set M.Vertex) := by
    change Set.range (M.position ∘ M.orderedVertex T) = _
    rw [Set.range_comp, M.range_orderedVertex T]
  rw [triangleCarrier, ← hrange, b.interior_convexHull]
  rfl

theorem interior_triangleCarrier_nonempty (T : M.Triangle) :
    (interior (M.triangleCarrier T.1)).Nonempty := by
  let b := M.triangleAffineBasis T.2
  have hspan : affineSpan ℝ (Set.range b) = ⊤ := b.tot
  have hnonempty := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  simpa only [triangleCarrier, b, M.range_triangleAffineBasis T.2] using hnonempty

 
theorem closure_interior_triangleCarrier (T : M.Triangle) :
    closure (interior (M.triangleCarrier T.1)) = M.triangleCarrier T.1 := by
  unfold triangleCarrier
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    (M.interior_triangleCarrier_nonempty T)]
  exact (T.1.finite_toSet.image M.position).isClosed_convexHull ℝ |>.closure_eq


theorem disjoint_interior_triangleCarrier_convexHull_of_subset_card_le_two
    (T : M.Triangle) {s : Finset M.Vertex} (hs : s ⊆ T.1) (hcard : s.card ≤ 2) :
    Disjoint (interior (M.triangleCarrier T.1))
      (convexHull ℝ (M.position '' (s : Set M.Vertex))) := by
  have hproper : s ⊂ T.1 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hs, ?_⟩
    intro h
    have := congrArg Finset.card h
    rw [M.card_triangle T.1 T.2] at this
    omega
  obtain ⟨v, hvT, hvNotS⟩ := Finset.exists_of_ssubset hproper
  obtain ⟨k, hkv⟩ : ∃ k : Fin 3, M.orderedVertex T k = v := by
    have hvRange : v ∈ Set.range (M.orderedVertex T) := by
      rw [M.range_orderedVertex T]
      exact hvT
    simpa only [Set.mem_range] using hvRange
  have hsOpposite : M.position '' (s : Set M.Vertex) ⊆
      ((M.oppositeEdgePoints T k : Finset Plane) : Set Plane) := by
    rintro p ⟨w, hw, rfl⟩
    obtain ⟨i, hiw⟩ : ∃ i : Fin 3, M.orderedVertex T i = w := by
      have hwRange : w ∈ Set.range (M.orderedVertex T) := by
        rw [M.range_orderedVertex T]
        exact hs hw
      simpa only [Set.mem_range] using hwRange
    change M.position w ∈ M.oppositeEdgePoints T k
    unfold oppositeEdgePoints
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩, ?_⟩
    · intro hik
      apply hvNotS
      rw [← hkv, ← hik, hiw]
      exact hw
    · simp only [Function.comp_apply, hiw]
  rw [Set.disjoint_left]
  intro p hpInterior hpFace
  have hpOpposite : p ∈ convexHull ℝ
      ((M.oppositeEdgePoints T k : Finset Plane) : Set Plane) :=
    convexHull_mono hsOpposite hpFace
  have hzero := M.oppositeCoord_eq_zero_of_mem_oppositeEdge T k hpOpposite
  have hpos : 0 < M.oppositeCoord T k p := by
    rw [M.interior_triangleCarrier T] at hpInterior
    exact hpInterior k
  linarith



theorem disjoint_interior_triangleCarrier_edgeCarrier (T : M.Triangle)
    {e : Finset M.Vertex} (he : e ∈ M.edges) :
    Disjoint (interior (M.triangleCarrier T.1))
      (convexHull ℝ (M.position '' (e : Set M.Vertex))) := by
  obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp he
  have heData := Finset.mem_powersetCard.mp heu
  let U : M.Triangle := ⟨u, hu⟩
  by_cases hTU : T.1 = U.1
  · apply M.disjoint_interior_triangleCarrier_convexHull_of_subset_card_le_two
      T _ heData.2.le
    rw [hTU]
    exact heData.1
  have hInterCard : (T.1 ∩ U.1 : Finset M.Vertex).card ≤ 2 := by
    by_contra h
    have hcard : (T.1 ∩ U.1 : Finset M.Vertex).card = 3 := by
      have hle : (T.1 ∩ U.1 : Finset M.Vertex).card ≤ T.1.card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [M.card_triangle T.1 T.2] at hle
      omega
    have hinterT : T.1 ∩ U.1 = T.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
        rw [hcard, M.card_triangle T.1 T.2])
    have hsubset : T.1 ⊆ U.1 := by
      rw [← hinterT]
      exact Finset.inter_subset_right
    have hEq : T.1 = U.1 := Finset.eq_of_subset_of_card_le hsubset (by
      rw [M.card_triangle T.1 T.2, M.card_triangle U.1 U.2])
    exact hTU hEq
  rw [Set.disjoint_left]
  intro p hpT hpEdge
  have hpU : p ∈ M.triangleCarrier U.1 :=
    convexHull_mono (Set.image_mono heData.1) hpEdge
  have hpInter : p ∈ convexHull ℝ
      (M.position '' ((T.1 ∩ U.1 : Finset M.Vertex) : Set M.Vertex)) := by
    rw [← M.triangle_inter T.1 T.2 U.1 U.2]
    exact ⟨interior_subset hpT, hpU⟩
  exact Set.disjoint_left.mp
    (M.disjoint_interior_triangleCarrier_convexHull_of_subset_card_le_two T
      Finset.inter_subset_left hInterCard) hpT hpInter


theorem eq_of_interior_triangleCarrier_inter_nonempty (T U : M.Triangle)
    (hinterior : (interior (M.triangleCarrier T.1) ∩
      interior (M.triangleCarrier U.1)).Nonempty) : T.1 = U.1 := by
  let f : Finset M.Vertex := T.1 ∩ U.1
  have hfne : f.Nonempty := by
    by_contra hf
    have hfempty : f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
    obtain ⟨p, hpT, hpU⟩ := hinterior
    have hpInter : p ∈ convexHull ℝ (M.position '' (f : Set M.Vertex)) := by
      rw [show f = T.1 ∩ U.1 by rfl, ← M.triangle_inter T.1 T.2 U.1 U.2]
      exact ⟨interior_subset hpT, interior_subset hpU⟩
    rw [hfempty] at hpInter
    simp at hpInter
  have hfSimplex : f ∈ M.toPlaneComplex.simplexes :=
    M.mem_faces_iff.mpr ⟨hfne, T.1, T.2, Finset.inter_subset_left⟩
  have hOpenSubset :
      interior (M.triangleCarrier T.1) ∩ interior (M.triangleCarrier U.1) ⊆
        convexHull ℝ (M.position '' (f : Set M.Vertex)) := by
    intro p hp
    rw [show f = T.1 ∩ U.1 by rfl, ← M.triangle_inter T.1 T.2 U.1 U.2]
    exact ⟨interior_subset hp.1, interior_subset hp.2⟩
  have hfInterior :
      (interior (convexHull ℝ (M.position '' (f : Set M.Vertex)))).Nonempty := by
    obtain ⟨p, hp⟩ := hinterior
    exact ⟨p, interior_maximal hOpenSubset (isOpen_interior.inter isOpen_interior) hp⟩
  have hspan : affineSpan ℝ (M.position '' (f : Set M.Vertex)) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hfInterior
  let e : {v // v ∈ f} ↪ {v // v ∈ T.1} :=
    ⟨fun v => ⟨v, Finset.inter_subset_left v.2⟩,
      fun a b hab => by
        apply Subtype.ext
        exact congrArg (fun x : {v // v ∈ T.1} => (x : M.Vertex)) hab⟩
  have hAI : AffineIndependent ℝ (fun v : f => M.position v) :=
    (M.affineIndependent_triangle T.1 T.2).comp_embedding e
  have hrange : Set.range (fun v : f => M.position v) =
      M.position '' (f : Set M.Vertex) := by
    ext p
    simp
  have hfcard : f.card = 3 := by
    have hspan' : affineSpan ℝ (Set.range (fun v : f => M.position v)) = ⊤ := by
      rw [hrange]
      exact hspan
    have := hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hspan'
    rw [Fintype.card_coe] at this
    have hfinrank : Module.finrank ℝ Plane = 2 := by simp [Plane]
    omega
  have hfT : f = T.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
    rw [hfcard, M.card_triangle T.1 T.2])
  have hfU : f = U.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
    rw [hfcard, M.card_triangle U.1 U.2])
  exact hfT.symm.trans hfU

theorem disjoint_interior_triangleCarrier {T U : M.Triangle} (hne : T.1 ≠ U.1) :
    Disjoint (interior (M.triangleCarrier T.1))
      (interior (M.triangleCarrier U.1)) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  exact Set.not_nonempty_iff_eq_empty.mp fun h =>
    hne (M.eq_of_interior_triangleCarrier_inter_nonempty T U h)


theorem eraseTriangle_support_eq_closure_diff_triangleCarrier (T : M.Triangle) :
    (M.eraseTriangle T.1).toPlaneComplex.support =
      closure (M.toPlaneComplex.support \ M.triangleCarrier T.1) := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [TriangleMesh.toPlaneComplex_support] at hp
    simp only [TriangleMesh.eraseTriangle_triangles, Set.mem_iUnion] at hp
    obtain ⟨u, hu, hpU⟩ := hp
    have huData := Finset.mem_erase.mp hu
    let U : M.Triangle := ⟨u, huData.2⟩
    change p ∈ M.triangleCarrier U.1 at hpU
    rw [← M.closure_interior_triangleCarrier U] at hpU
    apply closure_mono (s := interior (M.triangleCarrier U.1)) ?_ hpU
    intro q hq
    refine ⟨?_, ?_⟩
    · rw [M.toPlaneComplex_support]
      exact Set.mem_iUnion_of_mem U.1 (Set.mem_iUnion_of_mem U.2 (interior_subset hq))
    · intro hqT
      have hinterCard : (U.1 ∩ T.1 : Finset M.Vertex).card ≤ 2 := by
        have hle := Finset.card_le_card
          (Finset.inter_subset_left : U.1 ∩ T.1 ⊆ U.1)
        rw [M.card_triangle U.1 U.2] at hle
        by_contra hcard
        have hcardEq : (U.1 ∩ T.1 : Finset M.Vertex).card = 3 := by omega
        have hinterU : U.1 ∩ T.1 = U.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
            rw [hcardEq, M.card_triangle U.1 U.2])
        have hsub : U.1 ⊆ T.1 := hinterU ▸ Finset.inter_subset_right
        have hUT : U.1 = T.1 := Finset.eq_of_subset_of_card_le hsub (by
          rw [M.card_triangle U.1 U.2, M.card_triangle T.1 T.2])
        exact huData.1 hUT
      have hqInter : q ∈ convexHull ℝ
          (M.position '' ((U.1 ∩ T.1 : Finset M.Vertex) : Set M.Vertex)) := by
        rw [← M.triangle_inter U.1 U.2 T.1 T.2]
        exact ⟨interior_subset hq, hqT⟩
      exact Set.disjoint_left.mp
        (M.disjoint_interior_triangleCarrier_convexHull_of_subset_card_le_two U
          Finset.inter_subset_left hinterCard) hq hqInter
  · apply closure_minimal
    · intro p hp
      rw [M.toPlaneComplex_support] at hp
      rw [TriangleMesh.toPlaneComplex_support]
      simp only [Set.mem_sdiff, Set.mem_iUnion,
        TriangleMesh.eraseTriangle_triangles] at hp ⊢
      obtain ⟨u, hu, hpU⟩ := hp.1
      by_cases huT : u = T.1
      · exact False.elim (hp.2 (huT ▸ hpU))
      · exact ⟨u, Finset.mem_erase.mpr ⟨huT, hu⟩, hpU⟩
    · exact (M.eraseTriangle T.1).toPlaneComplex.isCompact_support.isClosed

 
theorem disjoint_eraseTriangle_support_interior_triangleCarrier (T : M.Triangle) :
    Disjoint (M.eraseTriangle T.1).toPlaneComplex.support
      (interior (M.triangleCarrier T.1)) := by
  rw [M.eraseTriangle_support_eq_closure_diff_triangleCarrier T, Set.disjoint_left]
  intro p hpClosure hpInterior
  have hpClosureCompl : p ∈ closure (M.triangleCarrier T.1)ᶜ :=
    closure_mono (by
      intro q hq
      exact hq.2) hpClosure
  rw [closure_compl] at hpClosureCompl
  exact hpClosureCompl hpInterior



theorem frontier_eraseTriangle_support (T : M.Triangle) :
    frontier (M.eraseTriangle T.1).toPlaneComplex.support =
      (frontier M.toPlaneComplex.support \ M.triangleCarrier T.1) ∪
        ((M.eraseTriangle T.1).toPlaneComplex.support ∩ M.triangleCarrier T.1) := by
  let A := M.toPlaneComplex.support
  let B := (M.eraseTriangle T.1).toPlaneComplex.support
  let K := M.triangleCarrier T.1
  have hAclosed : IsClosed A := M.toPlaneComplex.isCompact_support.isClosed
  have hBclosed : IsClosed B := (M.eraseTriangle T.1).toPlaneComplex.isCompact_support.isClosed
  have hKclosed : IsClosed K :=
    (T.1.finite_toSet.image M.position).isClosed_convexHull ℝ
  have hBA : B ⊆ A := M.eraseTriangle_support_subset T.1
  have hAunion : A = B ∪ K := M.support_eq_eraseTriangle_union_triangleCarrier T.2
  have hBdisjoint : Disjoint B (interior K) :=
    M.disjoint_eraseTriangle_support_interior_triangleCarrier T
  ext p
  constructor
  · intro hp
    have hpData : p ∈ B ∧ p ∉ interior B := by
      rw [hBclosed.frontier_eq] at hp
      exact hp
    by_cases hpK : p ∈ K
    · exact Or.inr ⟨hpData.1, hpK⟩
    · left
      refine ⟨?_, hpK⟩
      rw [hAclosed.frontier_eq]
      refine ⟨hBA hpData.1, ?_⟩
      intro hpIntA
      apply hpData.2
      apply interior_maximal (t := interior A ∩ Kᶜ)
      · intro q hq
        have hqA : q ∈ A := interior_subset hq.1
        rw [hAunion] at hqA
        exact hqA.resolve_right hq.2
      · exact isOpen_interior.inter hKclosed.isOpen_compl
      · exact ⟨hpIntA, hpK⟩
  · rintro (hpOld | hpAttach)
    · rw [hBclosed.frontier_eq]
      refine ⟨?_, ?_⟩
      · have hpA : p ∈ A := by
          rw [hAclosed.frontier_eq] at hpOld
          exact hpOld.1.1
        rw [hAunion] at hpA
        exact hpA.resolve_right hpOld.2
      · intro hpIntB
        have hpIntA : p ∈ interior A := interior_mono hBA hpIntB
        have hpNotIntA : p ∉ interior A := by
          rw [hAclosed.frontier_eq] at hpOld
          exact hpOld.1.2
        exact hpNotIntA hpIntA
    · rw [hBclosed.frontier_eq]
      refine ⟨hpAttach.1, ?_⟩
      intro hpIntB
      have hpClosureIntK : p ∈ closure (interior K) := by
        rw [M.closure_interior_triangleCarrier T]
        exact hpAttach.2
      have hpClosureMeet : p ∈ closure (interior B ∩ interior K) :=
        isOpen_interior.inter_closure ⟨hpIntB, hpClosureIntK⟩
      obtain ⟨q, hqB, hqK⟩ := Set.Nonempty.of_closure ⟨p, hpClosureMeet⟩
      exact Set.disjoint_left.mp hBdisjoint (interior_subset hqB) hqK

theorem triangleCarrier_eq_nonnegCoords (T : M.Triangle) :
    M.triangleCarrier T.1 = {p | ∀ i : Fin 3, 0 ≤ M.oppositeCoord T i p} := by
  let b := affineBasisOfTriangle (M.position ∘ M.orderedVertex T)
    (M.orderedVertex_affineIndependent T)
  have hrange : Set.range b = M.position '' (T.1 : Set M.Vertex) := by
    change Set.range (M.position ∘ M.orderedVertex T) = _
    rw [Set.range_comp, M.range_orderedVertex T]
  rw [triangleCarrier, ← hrange, b.convexHull_eq_nonneg_coord]
  rfl



def nonOppositeCoordNeighborhood (T : M.Triangle) (k : Fin 3) : Set Plane :=
  {p | ∀ j : Fin 3, j ≠ k → 0 < M.oppositeCoord T j p}

theorem isOpen_nonOppositeCoordNeighborhood (T : M.Triangle) (k : Fin 3) :
    IsOpen (M.nonOppositeCoordNeighborhood T k) := by
  have heq : M.nonOppositeCoordNeighborhood T k =
      ⋂ j : Fin 3, ⋂ (_ : j ≠ k), M.oppositeCoord T j ⁻¹' Set.Ioi 0 := by
    ext p
    simp [nonOppositeCoordNeighborhood]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  exact isOpen_Ioi.preimage (M.oppositeCoord T j).continuous_of_finiteDimensional

theorem mem_nonOppositeCoordNeighborhood_of_mem_edge (T : M.Triangle) (k : Fin 3)
    {p : Plane}
    (hp : p ∈ convexHull ℝ ((M.oppositeEdgePoints T k : Finset Plane) : Set Plane))
    (hpv : ∀ i : Fin 3, p ≠ M.position (M.orderedVertex T i)) :
    p ∈ M.nonOppositeCoordNeighborhood T k := by
  intro j hj
  exact M.oppositeCoord_pos_of_mem_oppositeEdge_of_not_vertex T k j hj hp hpv

theorem triangle_inter_eq_edge {T U : M.Triangle} (hTU : T.1 ≠ U.1)
    {e : Finset M.Vertex} (hecard : e.card = 2) (heT : e ⊆ T.1) (heU : e ⊆ U.1) :
    T.1 ∩ U.1 = e := by
  have heInter : e ⊆ (T.1 ∩ U.1 : Finset M.Vertex) := fun v hv =>
    Finset.mem_inter.mpr ⟨heT hv, heU hv⟩
  have hcard : (T.1 ∩ U.1 : Finset M.Vertex).card ≤ 2 := by
    by_contra h
    have hge : 3 ≤ (T.1 ∩ U.1 : Finset M.Vertex).card := by omega
    have hleT : (T.1 ∩ U.1 : Finset M.Vertex).card ≤ 3 := by
      have h := Finset.card_le_card
        (Finset.inter_subset_left : (T.1 ∩ U.1 : Finset M.Vertex) ⊆ T.1)
      rwa [M.card_triangle T.1 T.2] at h
    have hcard3 : (T.1 ∩ U.1 : Finset M.Vertex).card = 3 := le_antisymm hleT hge
    have hEqT : (T.1 ∩ U.1 : Finset M.Vertex) = T.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
        rw [hcard3, M.card_triangle T.1 T.2])
    have hEqU : (T.1 ∩ U.1 : Finset M.Vertex) = U.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
        rw [hcard3, M.card_triangle U.1 U.2])
    exact hTU (hEqT.symm.trans hEqU)
  symm
  exact Finset.eq_of_subset_of_card_le heInter (by simpa [hecard] using hcard)

theorem oppositeCoord_negative_across_shared_edge {T U : M.Triangle} (hTU : T.1 ≠ U.1)
    {e : Finset M.Vertex} (hecard : e.card = 2) (heT : e ⊆ T.1) (heU : e ⊆ U.1)
    (kT kU : Fin 3)
    (hedgeT : M.oppositeEdgePoints T kT = e.image M.position)
    (hedgeU : M.oppositeEdgePoints U kU = e.image M.position)
    {p : Plane} (hpEdge : p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)))
    (hpvT : ∀ i : Fin 3, p ≠ M.position (M.orderedVertex T i))
    (hpvU : ∀ i : Fin 3, p ≠ M.position (M.orderedVertex U i)) :
    M.oppositeCoord T kT (M.position (M.orderedVertex U kU)) < 0 := by
  let c := M.oppositeCoord T kT (M.position (M.orderedVertex U kU))
  have hedge : M.oppositeEdgePoints T kT = M.oppositeEdgePoints U kU :=
    hedgeT.trans hedgeU.symm
  have hcne : c ≠ 0 := M.oppositeCoord_ne_zero_of_same_edge T U kT kU hedge
  apply lt_of_le_of_ne (not_lt.mp ?_) hcne
  intro hcpos
  have hEdgeSetT : convexHull ℝ ((M.oppositeEdgePoints T kT : Finset Plane) : Set Plane) =
      convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
    rw [hedgeT, Finset.coe_image]
  have hEdgeSetU : convexHull ℝ ((M.oppositeEdgePoints U kU : Finset Plane) : Set Plane) =
      convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
    rw [hedgeU, Finset.coe_image]
  have hpEdgeU : p ∈ convexHull ℝ
      ((M.oppositeEdgePoints U kU : Finset Plane) : Set Plane) := by
    rw [hEdgeSetU]
    exact hpEdge
  have hpEdgeT : p ∈ convexHull ℝ
      ((M.oppositeEdgePoints T kT : Finset Plane) : Set Plane) := by
    rw [hEdgeSetT]
    exact hpEdge
  have hpOT : p ∈ M.nonOppositeCoordNeighborhood T kT :=
    M.mem_nonOppositeCoordNeighborhood_of_mem_edge T kT hpEdgeT hpvT
  have hpOU : p ∈ M.nonOppositeCoordNeighborhood U kU :=
    M.mem_nonOppositeCoordNeighborhood_of_mem_edge U kU hpEdgeU hpvU
  let q := M.position (M.orderedVertex U kU)
  have hpclosure : p ∈ closure (openSegment ℝ p q) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ p q)
  obtain ⟨z, hzOT, hzseg⟩ := (mem_closure_iff.mp hpclosure)
    (M.nonOppositeCoordNeighborhood T kT)
    (M.isOpen_nonOppositeCoordNeighborhood T kT) hpOT
  have hzU : z ∈ interior (M.triangleCarrier U.1) := by
    rw [M.interior_triangleCarrier U]
    rw [openSegment_eq_image_lineMap] at hzseg
    obtain ⟨θ, hθ, rfl⟩ := hzseg
    intro i
    rw [AffineMap.apply_lineMap]
    by_cases hi : i = kU
    · subst i
      rw [M.oppositeCoord_eq_zero_of_mem_oppositeEdge U kU hpEdgeU,
        M.oppositeCoord_vertex]
      simp [AffineMap.lineMap_apply_module, hθ.1]
    · have hpi := hpOU i hi
      rw [M.oppositeCoord_vertex]
      simp [hi, AffineMap.lineMap_apply_module]
      nlinarith [hpi, hθ.2]
  have hzT : z ∈ interior (M.triangleCarrier T.1) := by
    rw [M.interior_triangleCarrier T]
    intro i
    by_cases hi : i = kT
    · subst i
      rw [openSegment_eq_image_lineMap] at hzseg
      obtain ⟨θ, hθ, rfl⟩ := hzseg
      rw [AffineMap.apply_lineMap,
        M.oppositeCoord_eq_zero_of_mem_oppositeEdge T kT hpEdgeT]
      change 0 < AffineMap.lineMap 0 c θ
      simp [AffineMap.lineMap_apply_module]
      nlinarith [hcpos, hθ.1]
    · exact hzOT i hi
  have hinter := M.triangle_inter T.1 T.2 U.1 U.2
  rw [M.triangle_inter_eq_edge hTU hecard heT heU] at hinter
  have hzEdge : z ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
    rw [← hinter]
    exact ⟨interior_subset hzT, interior_subset hzU⟩
  have hzZero : M.oppositeCoord T kT z = 0 := by
    apply M.oppositeCoord_eq_zero_of_mem_oppositeEdge T kT
    rw [hEdgeSetT]
    exact hzEdge
  have hzPos : 0 < M.oppositeCoord T kT z := by
    rw [M.interior_triangleCarrier T] at hzT
    exact hzT kT
  linarith

 
theorem edgeCarrier_infinite {e : Finset M.Vertex} (hecard : e.card = 2) :
    (convexHull ℝ (M.position '' (e : Set M.Vertex))).Infinite := by
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hecard
  have hpne : M.position v ≠ M.position w := M.position_injective.ne hvw
  rw [show M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex) =
      {M.position v, M.position w} by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    · intro hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨v, by simp, rfl⟩
      · exact ⟨w, by simp, rfl⟩]
  rw [convexHull_pair, segment_eq_image_lineMap]
  exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image
    (AffineMap.lineMap_injective ℝ hpne).injOn

 
theorem exists_nonvertex_mem_edgeCarrier {e : Finset M.Vertex} (hecard : e.card = 2) :
    ∃ p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)),
      ∀ v : M.Vertex, p ≠ M.position v := by
  let vertexPositions : Finset Plane := Finset.univ.image M.position
  obtain ⟨p, hp, hpnot⟩ := (M.edgeCarrier_infinite hecard).exists_notMem_finset
    vertexPositions
  refine ⟨p, hp, fun v hpv => ?_⟩
  apply hpnot
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hpv.symm⟩

 
theorem edge_eq_of_nonvertex_mem_edgeCarriers {e f : Finset M.Vertex}
    (he : e ∈ M.edges) (hf : f ∈ M.edges) {p : Plane}
    (hpe : p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)))
    (hpf : p ∈ convexHull ℝ (M.position '' (f : Set M.Vertex)))
    (hpv : ∀ v : M.Vertex, p ≠ M.position v) : e = f := by
  have hecard := M.card_of_mem_edges he
  have hfcard := M.card_of_mem_edges hf
  have heFace : e ∈ M.toPlaneComplex.simplexes := by
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    have hetData := Finset.mem_powersetCard.mp het
    exact M.mem_faces_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hecard]; omega), t, ht, hetData.1⟩
  have hfFace : f ∈ M.toPlaneComplex.simplexes := by
    obtain ⟨t, ht, hft⟩ := Finset.mem_biUnion.mp hf
    have hftData := Finset.mem_powersetCard.mp hft
    exact M.mem_faces_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hfcard]; omega), t, ht, hftData.1⟩
  have hface := M.toPlaneComplex.face_inter e heFace f hfFace
  change convexHull ℝ (M.position '' (e : Set M.Vertex)) ∩
      convexHull ℝ (M.position '' (f : Set M.Vertex)) =
        convexHull ℝ (M.position '' ((e ∩ f : Finset M.Vertex) : Set M.Vertex))
    at hface
  have hpInter : p ∈ convexHull ℝ
      (M.position '' ((e ∩ f : Finset M.Vertex) : Set M.Vertex)) := by
    rw [← hface]
    exact ⟨hpe, hpf⟩
  have hinterCard : (e ∩ f).card = 2 := by
    have hle := Finset.card_le_card (Finset.inter_subset_left : e ∩ f ⊆ e)
    rw [hecard] at hle
    by_contra hne
    have hsmall : (e ∩ f).card ≤ 1 := by omega
    obtain hempty | hnonempty := (e ∩ f).eq_empty_or_nonempty
    · rw [hempty] at hpInter
      simp at hpInter
    · obtain ⟨v, hv⟩ := hnonempty
      have hsingleton : e ∩ f = {v} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hv, fun w hw => ?_⟩
        by_contra hwv
        have hvw : v ≠ w := Ne.symm hwv
        have hpairs : ({v, w} : Finset M.Vertex) ⊆ e ∩ f := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have := Finset.card_le_card hpairs
        simp [hvw] at this
        omega
      rw [hsingleton] at hpInter
      have hp : p = M.position v := by simpa using hpInter
      exact hpv v hp
  have heqE : e ∩ f = e :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hinterCard, hecard])
  have heqF : e ∩ f = f :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hinterCard, hfcard])
  exact heqE.symm.trans heqF



theorem edgeCarrier_inter_edgeCarrier {e f : Finset M.Vertex}
    (he : e ∈ M.edges) (hf : f ∈ M.edges) :
    convexHull ℝ (M.position '' (e : Set M.Vertex)) ∩
        convexHull ℝ (M.position '' (f : Set M.Vertex)) =
      convexHull ℝ (M.position '' ((e ∩ f : Finset M.Vertex) : Set M.Vertex)) := by
  have heFace : e ∈ M.toPlaneComplex.simplexes := by
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    have hetData := Finset.mem_powersetCard.mp het
    exact M.mem_faces_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hetData.2]; omega), t, ht, hetData.1⟩
  have hfFace : f ∈ M.toPlaneComplex.simplexes := by
    obtain ⟨t, ht, hft⟩ := Finset.mem_biUnion.mp hf
    have hftData := Finset.mem_powersetCard.mp hft
    exact M.mem_faces_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hftData.2]; omega), t, ht, hftData.1⟩
  exact M.toPlaneComplex.face_inter e heFace f hfFace

 
theorem vertex_mem_edge_of_position_mem_edgeCarrier {v : M.Vertex} {e t : Finset M.Vertex}
    (ht : t ∈ M.triangles) (hvt : v ∈ t) (he : e ∈ M.edges)
    (hv : M.position v ∈ convexHull ℝ (M.position '' (e : Set M.Vertex))) : v ∈ e := by
  have hvFace : {v} ∈ M.toPlaneComplex.simplexes := by
    change ({v} : Finset M.Vertex) ∈ M.faces
    exact M.mem_faces_iff.mpr ⟨by simp, t, ht, by simpa using hvt⟩
  have heFace : e ∈ M.toPlaneComplex.simplexes := by
    obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp he
    have heuData := Finset.mem_powersetCard.mp heu
    exact M.mem_faces_iff.mpr
      ⟨Finset.card_pos.mp (by rw [heuData.2]; omega), u, hu, heuData.1⟩
  have hface := M.toPlaneComplex.face_inter {v} hvFace e heFace
  change convexHull ℝ (M.position '' (({v} : Finset M.Vertex) : Set M.Vertex)) ∩
      convexHull ℝ (M.position '' (e : Set M.Vertex)) =
        convexHull ℝ
          (M.position '' ((({v} : Finset M.Vertex) ∩ e : Finset M.Vertex) : Set M.Vertex))
    at hface
  by_contra hve
  have hinter : ({v} : Finset M.Vertex) ∩ e = ∅ := by
    simp [hve]
  have hp : M.position v ∈
      convexHull ℝ (M.position '' ((({v} : Finset M.Vertex) ∩ e : Finset M.Vertex) :
        Set M.Vertex)) := by
    rw [← hface]
    exact ⟨by simp, hv⟩
  rw [hinter] at hp
  simp at hp



theorem incidentTriangle_eq_of_ne {e t u v : Finset M.Vertex} (hecard : e.card = 2)
    (ht : t ∈ M.incidentTriangles e) (hu : u ∈ M.incidentTriangles e)
    (hv : v ∈ M.incidentTriangles e) (hut : u ≠ t) (hvt : v ≠ t) : u = v := by
  by_contra huv
  have htData := M.mem_incidentTriangles_iff.mp ht
  have huData := M.mem_incidentTriangles_iff.mp hu
  have hvData := M.mem_incidentTriangles_iff.mp hv
  let T : M.Triangle := ⟨t, htData.1⟩
  let U : M.Triangle := ⟨u, huData.1⟩
  let V : M.Triangle := ⟨v, hvData.1⟩
  obtain ⟨kT, hedgeT⟩ := M.exists_oppositeEdgePoints_eq T htData.2 hecard
  obtain ⟨kU, hedgeU⟩ := M.exists_oppositeEdgePoints_eq U huData.2 hecard
  obtain ⟨kV, hedgeV⟩ := M.exists_oppositeEdgePoints_eq V hvData.2 hecard
  obtain ⟨p, hpEdge, hpv⟩ := M.exists_nonvertex_mem_edgeCarrier hecard
  have hcTU : M.oppositeCoord T kT (M.position (M.orderedVertex U kU)) < 0 :=
    M.oppositeCoord_negative_across_shared_edge hut.symm hecard htData.2 huData.2
      kT kU hedgeT hedgeU hpEdge (fun i => hpv (M.orderedVertex T i))
        (fun i => hpv (M.orderedVertex U i))
  have hcTV : M.oppositeCoord T kT (M.position (M.orderedVertex V kV)) < 0 :=
    M.oppositeCoord_negative_across_shared_edge hvt.symm hecard htData.2 hvData.2
      kT kV hedgeT hedgeV hpEdge (fun i => hpv (M.orderedVertex T i))
        (fun i => hpv (M.orderedVertex V i))
  have hcUV : M.oppositeCoord U kU (M.position (M.orderedVertex V kV)) < 0 :=
    M.oppositeCoord_negative_across_shared_edge huv hecard huData.2 hvData.2
      kU kV hedgeU hedgeV hpEdge (fun i => hpv (M.orderedVertex U i))
        (fun i => hpv (M.orderedVertex V i))
  have hrel := M.oppositeCoord_smul_eq_of_same_edge T U kT kU
    (hedgeT.trans hedgeU.symm)
  have hrelV := congrArg (fun f : Plane →ᵃ[ℝ] ℝ =>
    f (M.position (M.orderedVertex V kV))) hrel
  change M.oppositeCoord T kT (M.position (M.orderedVertex U kU)) *
      M.oppositeCoord U kU (M.position (M.orderedVertex V kV)) =
    M.oppositeCoord T kT (M.position (M.orderedVertex V kV)) at hrelV
  nlinarith

 
theorem card_incidentTriangles_le_two {e : Finset M.Vertex} (hecard : e.card = 2) :
    (M.incidentTriangles e).card ≤ 2 := by
  by_contra hcard
  have hthree : 2 < (M.incidentTriangles e).card := by omega
  obtain ⟨t, u, v, ht, hu, hv, htu, htv, huv⟩ := Finset.two_lt_card_iff.mp hthree
  have huv' := M.incidentTriangle_eq_of_ne hecard ht hu hv htu.symm htv.symm
  exact huv huv'



theorem edge_subset_of_nonvertex_mem_triangleCarrier {e t u : Finset M.Vertex} {p : Plane}
    (hecard : e.card = 2) (het : e ⊆ t) (ht : t ∈ M.triangles)
    (hu : u ∈ M.triangles)
    (hpEdge : p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)))
    (hpU : p ∈ M.triangleCarrier u) (hpv : ∀ v : M.Vertex, p ≠ M.position v) :
    e ⊆ u := by
  have hpT : p ∈ M.triangleCarrier t :=
    convexHull_mono (Set.image_mono het) hpEdge
  have hinter := M.triangle_inter t ht u hu
  have hpInter : p ∈ convexHull ℝ (M.position '' ((t ∩ u : Finset M.Vertex) : Set M.Vertex)) := by
    rw [← hinter]
    exact ⟨hpT, hpU⟩
  let f : Finset M.Vertex := t ∩ u
  have hfne : f.Nonempty := by
    by_contra hf
    have hfempty : f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
    rw [show (t ∩ u : Finset M.Vertex) = f by rfl, hfempty] at hpInter
    simp at hpInter
  have heSimplex : e ∈ M.toPlaneComplex.simplexes :=
    M.mem_faces_iff.mpr ⟨Finset.card_pos.mp (by omega), t, ht, het⟩
  have hfSimplex : f ∈ M.toPlaneComplex.simplexes :=
    M.mem_faces_iff.mpr ⟨hfne, t, ht, by exact Finset.inter_subset_left⟩
  have hface := M.toPlaneComplex.face_inter e heSimplex f hfSimplex
  change convexHull ℝ (M.position '' (e : Set M.Vertex)) ∩
      convexHull ℝ (M.position '' (f : Set M.Vertex)) =
    convexHull ℝ (M.position '' ((e ∩ f : Finset M.Vertex) : Set M.Vertex)) at hface
  have hpCommon : p ∈
      convexHull ℝ (M.position '' ((e ∩ f : Finset M.Vertex) : Set M.Vertex)) := by
    rw [← hface]
    exact ⟨hpEdge, by simpa only [f] using hpInter⟩
  by_contra hsub
  have hcardCommon : (e ∩ f).card ≤ 1 := by
    have hle := Finset.card_le_card (Finset.inter_subset_left : e ∩ f ⊆ e)
    rw [hecard] at hle
    by_contra hnot
    have hcardeq : (e ∩ f).card = 2 := by omega
    have heq : e ∩ f = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
      rw [hcardeq, hecard])
    apply hsub
    intro v hv
    have hvinter : v ∈ e ∩ f := by rw [heq]; exact hv
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp hvinter).2).2
  obtain hempty | hnonempty := (e ∩ f).eq_empty_or_nonempty
  · rw [hempty] at hpCommon
    simp at hpCommon
  · obtain ⟨v, hv⟩ := hnonempty
    have hsingleton : e ∩ f = {v} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hv, fun w hw => ?_⟩
      have hcardPair : ({v, w} : Finset M.Vertex).card ≤ 1 :=
        (Finset.card_le_card (show ({v, w} : Finset M.Vertex) ⊆ e ∩ f by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)).trans hcardCommon
      by_contra hwv
      have hvw : v ≠ w := Ne.symm hwv
      have hcardTwo : ({v, w} : Finset M.Vertex).card = 2 := by simp [hvw]
      omega
    rw [hsingleton] at hpCommon
    have hpEq : p = M.position v := by
      simpa using hpCommon
    exact hpv v hpEq

 
theorem mem_frontier_of_mem_boundaryEdge {e : Finset M.Vertex} (he : M.IsBoundaryEdge e)
    {p : Plane} (hpEdge : p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)))
    (hpv : ∀ v : M.Vertex, p ≠ M.position v) :
    p ∈ frontier M.toPlaneComplex.support := by
  classical
  obtain ⟨t, ht, hetPower⟩ := Finset.mem_biUnion.mp he.1
  have hetData := Finset.mem_powersetCard.mp hetPower
  have het : e ⊆ t := hetData.1
  have hecard : e.card = 2 := hetData.2
  have htinc : t ∈ M.incidentTriangles e :=
    M.mem_incidentTriangles_iff.mpr ⟨ht, het⟩
  let A := M.triangleCarrier t
  let B := ⋃ u ∈ M.triangles.erase t, M.triangleCarrier u
  have hBcompact : IsCompact B := by
    exact (M.triangles.erase t).finite_toSet.isCompact_biUnion fun u _ =>
      (u.finite_toSet.image M.position).isCompact_convexHull ℝ
  have hpNotB : p ∉ B := by
    intro hpB
    simp only [B, Set.mem_iUnion] at hpB
    obtain ⟨u, huErase, hpU⟩ := hpB
    have huData := Finset.mem_erase.mp huErase
    have heu : e ⊆ u := M.edge_subset_of_nonvertex_mem_triangleCarrier hecard het ht
      huData.2 hpEdge hpU hpv
    have huinc : u ∈ M.incidentTriangles e :=
      M.mem_incidentTriangles_iff.mpr ⟨huData.2, heu⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp he.2
    have htw : t = w := by
      rw [hw] at htinc
      simpa using htinc
    have huw : u = w := by
      rw [hw] at huinc
      simpa using huinc
    exact huData.1 (huw.trans htw.symm)
  have hsupport : M.toPlaneComplex.support = A ∪ B := by
    rw [M.toPlaneComplex_support]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, A, B]
    constructor
    · rintro ⟨u, hu, hxu⟩
      by_cases hut : u = t
      · left
        rwa [hut] at hxu
      · right
        exact ⟨u, Finset.mem_erase.mpr ⟨hut, hu⟩, hxu⟩
    · rintro (hxt | ⟨u, hu, hxu⟩)
      · exact ⟨t, ht, hxt⟩
      · exact ⟨u, (Finset.mem_erase.mp hu).2, hxu⟩
  let T : M.Triangle := ⟨t, ht⟩
  obtain ⟨k, hedge⟩ := M.exists_oppositeEdgePoints_eq T het hecard
  have hpOpposite : p ∈ convexHull ℝ
      ((M.oppositeEdgePoints T k : Finset Plane) : Set Plane) := by
    rw [hedge, Finset.coe_image]
    exact hpEdge
  have hpA : p ∈ A := convexHull_mono (Set.image_mono het) hpEdge
  have hpNotInteriorA : p ∉ interior A := by
    rw [M.interior_triangleCarrier T]
    intro hpos
    have hz := M.oppositeCoord_eq_zero_of_mem_oppositeEdge T k hpOpposite
    linarith [hpos k]
  have hpFrontierA : p ∈ frontier A :=
    (mem_frontier_iff_notMem_interior hpA).mpr hpNotInteriorA
  have hpSupport : p ∈ M.toPlaneComplex.support := by
    rw [hsupport]
    exact Or.inl hpA
  have hpNotInteriorSupport : p ∉ interior M.toPlaneComplex.support := by
    intro hpInterior
    let O := interior M.toPlaneComplex.support ∩ Bᶜ
    have hOopen : IsOpen O := isOpen_interior.inter hBcompact.isClosed.isOpen_compl
    have hpO : p ∈ O := ⟨hpInterior, hpNotB⟩
    have hOsub : O ⊆ A := by
      intro x hx
      have hxsupport : x ∈ M.toPlaneComplex.support := interior_subset hx.1
      rw [hsupport] at hxsupport
      rcases hxsupport with hxA | hxB
      · exact hxA
      · exact False.elim (hx.2 hxB)
    have hpInteriorA : p ∈ interior A := interior_maximal hOsub hOopen hpO
    exact Set.disjoint_left.mp disjoint_interior_frontier hpInteriorA hpFrontierA
  rw [M.toPlaneComplex.isCompact_support.isClosed.frontier_eq]
  exact ⟨hpSupport, hpNotInteriorSupport⟩

 
theorem boundaryEdgeCarrier_subset_frontier {e : Finset M.Vertex} (he : M.IsBoundaryEdge e) :
    convexHull ℝ (M.position '' (e : Set M.Vertex)) ⊆
      frontier M.toPlaneComplex.support := by
  classical
  have hecard := M.card_of_mem_edges he.1
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hecard
  let a := M.position v
  let b := M.position w
  have hab : a ≠ b := M.position_injective.ne hvw
  have himage : M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex) = {a, b} := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [a, b]
    · intro hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨v, by simp, rfl⟩
      · exact ⟨w, by simp, rfl⟩
  rw [himage, convexHull_pair]
  let line : ℝ → Plane := AffineMap.lineMap a b
  let bad : Set ℝ := line ⁻¹' Set.range M.position
  have hbadFinite : bad.Finite := by
    apply Set.Finite.preimage (AffineMap.lineMap_injective ℝ hab).injOn
    exact Set.finite_range M.position
  have hdense : Dense badᶜ := hbadFinite.countable.dense_compl ℝ
  let good : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ badᶜ
  have hIooGood : Set.Ioo (0 : ℝ) 1 ⊆ closure good := by
    exact hdense.open_subset_closure_inter isOpen_Ioo
  have hgoodImage : line '' good ⊆ frontier M.toPlaneComplex.support := by
    rintro p ⟨c, hc, rfl⟩
    apply M.mem_frontier_of_mem_boundaryEdge he
    · rw [himage, convexHull_pair]
      exact lineMap_mem_segment ℝ a b ⟨hc.1.1.le, hc.1.2.le⟩
    · intro x hx
      apply hc.2
      exact ⟨x, hx.symm⟩
  intro p hp
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨c, hc, rfl⟩ := hp
  have hcClosureIoo : c ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact hc
  have hcClosureGood : c ∈ closure good := by
    have : c ∈ closure (closure good) := closure_mono hIooGood hcClosureIoo
    simpa using this
  have hlineContinuous : Continuous line := by
    exact AffineMap.lineMap_continuous
  have hmemClosureImage : line c ∈ closure (line '' good) :=
    image_closure_subset_closure_image hlineContinuous ⟨c, hcClosureGood, rfl⟩
  exact (closure_minimal hgoodImage isClosed_frontier) hmemClosureImage

theorem boundaryCarrier_subset_frontier :
    M.boundaryCarrier ⊆ frontier M.toPlaneComplex.support := by
  intro p hp
  simp only [boundaryCarrier, Set.mem_iUnion] at hp
  obtain ⟨e, he, hpe⟩ := hp
  exact M.boundaryEdgeCarrier_subset_frontier
    (M.mem_allBoundaryEdges_iff.mp he) hpe

theorem card_triangleEdges {t : Finset M.Vertex} (ht : t ∈ M.triangles) :
    (M.triangleEdges t).card = 3 := by
  simp [triangleEdges, M.card_triangle t ht]

theorem boundaryEdges_subset_triangleEdges (t : Finset M.Vertex) :
    M.boundaryEdges t ⊆ M.triangleEdges t := by
  classical
  intro e he
  exact (Finset.mem_filter.mp (show e ∈ (M.triangleEdges t).filter M.IsBoundaryEdge by
    simpa [boundaryEdges] using he)).1

theorem mem_boundaryEdges_iff {e t : Finset M.Vertex} :
    e ∈ M.boundaryEdges t ↔ e ⊆ t ∧ e.card = 2 ∧ M.IsBoundaryEdge e := by
  classical
  simp [boundaryEdges, triangleEdges, Finset.mem_powersetCard]
  tauto

theorem boundaryEdges_nonempty_of_isFreeTriangle {t : Finset M.Vertex}
    (ht : M.IsFreeTriangle t) : (M.boundaryEdges t).Nonempty := by
  obtain ⟨htM, e, he, het⟩ := ht
  exact ⟨e, M.mem_boundaryEdges_iff.mpr
    ⟨het, M.card_of_mem_edges he.1, he⟩⟩

 
theorem card_incidentTriangles_eq_two_of_not_boundary {e t : Finset M.Vertex}
    (ht : t ∈ M.triangles) (hecard : e.card = 2) (het : e ⊆ t)
    (he : ¬M.IsBoundaryEdge e) : (M.incidentTriangles e).card = 2 := by
  have htinc : t ∈ M.incidentTriangles e :=
    M.mem_incidentTriangles_iff.mpr ⟨ht, het⟩
  have hpos : 0 < (M.incidentTriangles e).card := Finset.card_pos.mpr ⟨t, htinc⟩
  have hle := M.card_incidentTriangles_le_two hecard
  have hne : (M.incidentTriangles e).card ≠ 1 := by
    intro hcard
    apply he
    refine ⟨?_, hcard⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨t, ht, Finset.mem_powersetCard.mpr ⟨het, hecard⟩⟩
  omega

 
def AreEdgeNeighbors (t u : Finset M.Vertex) : Prop :=
  ∃ e : Finset M.Vertex, e.card = 2 ∧ e ⊆ t ∧ e ⊆ u

 
theorem card_boundaryEdges_le_two_of_neighbor {t u : Finset M.Vertex}
    (ht : t ∈ M.triangles) (hu : u ∈ M.triangles) (htu : t ≠ u)
    (hneigh : M.AreEdgeNeighbors t u) : (M.boundaryEdges t).card ≤ 2 := by
  by_contra hcard
  have hthree : (M.boundaryEdges t).card = 3 := by
    have hle := Finset.card_le_card (M.boundaryEdges_subset_triangleEdges t)
    rw [M.card_triangleEdges ht] at hle
    omega
  have hall : M.boundaryEdges t = M.triangleEdges t :=
    Finset.eq_of_subset_of_card_le (M.boundaryEdges_subset_triangleEdges t) (by
      rw [hthree, M.card_triangleEdges ht])
  obtain ⟨e, hecard, het, heu⟩ := hneigh
  have heBoundary : M.IsBoundaryEdge e := by
    have heTri : e ∈ M.triangleEdges t :=
      Finset.mem_powersetCard.mpr ⟨het, hecard⟩
    rw [← hall] at heTri
    exact (M.mem_boundaryEdges_iff.mp heTri).2.2
  have htinc : t ∈ M.incidentTriangles e :=
    M.mem_incidentTriangles_iff.mpr ⟨ht, het⟩
  have huinc : u ∈ M.incidentTriangles e :=
    M.mem_incidentTriangles_iff.mpr ⟨hu, heu⟩
  have htwo : 2 ≤ (M.incidentTriangles e).card := by
    exact Finset.one_lt_card.mpr ⟨t, htinc, u, huinc, htu⟩
  rw [heBoundary.2] at htwo
  omega



theorem mem_interior_union_triangleCarrier_of_shared_edge {T U : M.Triangle}
    (hTU : T.1 ≠ U.1) {e : Finset M.Vertex} (hecard : e.card = 2)
    (heT : e ⊆ T.1) (heU : e ⊆ U.1) {p : Plane}
    (hpEdge : p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)))
    (hpvT : ∀ i : Fin 3, p ≠ M.position (M.orderedVertex T i))
    (hpvU : ∀ i : Fin 3, p ≠ M.position (M.orderedVertex U i)) :
    p ∈ interior (M.triangleCarrier T.1 ∪ M.triangleCarrier U.1) := by
  obtain ⟨kT, hedgeT⟩ := M.exists_oppositeEdgePoints_eq T heT hecard
  obtain ⟨kU, hedgeU⟩ := M.exists_oppositeEdgePoints_eq U heU hecard
  have hEdgeSetT : convexHull ℝ ((M.oppositeEdgePoints T kT : Finset Plane) : Set Plane) =
      convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
    rw [hedgeT, Finset.coe_image]
  have hEdgeSetU : convexHull ℝ ((M.oppositeEdgePoints U kU : Finset Plane) : Set Plane) =
      convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
    rw [hedgeU, Finset.coe_image]
  have hpEdgeT : p ∈ convexHull ℝ
      ((M.oppositeEdgePoints T kT : Finset Plane) : Set Plane) := by
    rw [hEdgeSetT]
    exact hpEdge
  have hpEdgeU : p ∈ convexHull ℝ
      ((M.oppositeEdgePoints U kU : Finset Plane) : Set Plane) := by
    rw [hEdgeSetU]
    exact hpEdge
  let c := M.oppositeCoord T kT (M.position (M.orderedVertex U kU))
  have hc : c < 0 := M.oppositeCoord_negative_across_shared_edge hTU hecard heT heU
    kT kU hedgeT hedgeU hpEdge hpvT hpvU
  have hrel := M.oppositeCoord_smul_eq_of_same_edge T U kT kU
    (hedgeT.trans hedgeU.symm)
  let O := M.nonOppositeCoordNeighborhood T kT ∩
    M.nonOppositeCoordNeighborhood U kU
  have hOpen : IsOpen O :=
    (M.isOpen_nonOppositeCoordNeighborhood T kT).inter
      (M.isOpen_nonOppositeCoordNeighborhood U kU)
  have hpO : p ∈ O := ⟨
    M.mem_nonOppositeCoordNeighborhood_of_mem_edge T kT hpEdgeT hpvT,
    M.mem_nonOppositeCoordNeighborhood_of_mem_edge U kU hpEdgeU hpvU⟩
  have hOsub : O ⊆ M.triangleCarrier T.1 ∪ M.triangleCarrier U.1 := by
    intro x hx
    by_cases hfx : 0 ≤ M.oppositeCoord T kT x
    · left
      rw [M.triangleCarrier_eq_nonnegCoords T]
      intro i
      by_cases hi : i = kT
      · simpa [hi] using hfx
      · exact (hx.1 i hi).le
    · right
      rw [M.triangleCarrier_eq_nonnegCoords U]
      intro i
      by_cases hi : i = kU
      · subst i
        have hrelx := congrArg (fun f : Plane →ᵃ[ℝ] ℝ => f x) hrel
        change c * M.oppositeCoord U kU x = M.oppositeCoord T kT x at hrelx
        have hfx' : M.oppositeCoord T kT x < 0 := lt_of_not_ge hfx
        nlinarith
      · exact (hx.2 i hi).le
  exact interior_maximal hOsub hOpen hpO

theorem orderedVertex_ne_of_not_mem_edgeVertices (T : M.Triangle) (k : Fin 3)
    {e : Finset M.Vertex}
    (hedge : M.oppositeEdgePoints T k = e.image M.position)
    {p : Plane} (hpEdge : p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)))
    (hpNotVertices : p ∉ M.position '' (e : Set M.Vertex)) :
    ∀ i : Fin 3, p ≠ M.position (M.orderedVertex T i) := by
  intro i hpi
  by_cases hi : i = k
  · subst i
    have hpEdge' : p ∈ convexHull ℝ
        ((M.oppositeEdgePoints T k : Finset Plane) : Set Plane) := by
      rw [hedge, Finset.coe_image]
      exact hpEdge
    have hz := M.oppositeCoord_eq_zero_of_mem_oppositeEdge T k hpEdge'
    rw [hpi, M.oppositeCoord_vertex] at hz
    simp at hz
  · apply hpNotVertices
    have hmemOpposite : M.position (M.orderedVertex T i) ∈
        M.oppositeEdgePoints T k := by
      unfold oppositeEdgePoints
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
    rw [hedge] at hmemOpposite
    obtain ⟨v, hve, hv⟩ := Finset.mem_image.mp hmemOpposite
    exact ⟨v, hve, hv.trans hpi.symm⟩



theorem mem_interior_union_triangleCarrier_of_shared_edge_of_not_mem_edgeVertices
    {T U : M.Triangle} (hTU : T.1 ≠ U.1)
    {e : Finset M.Vertex} (hecard : e.card = 2)
    (heT : e ⊆ T.1) (heU : e ⊆ U.1) {p : Plane}
    (hpEdge : p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)))
    (hpNotVertices : p ∉ M.position '' (e : Set M.Vertex)) :
    p ∈ interior (M.triangleCarrier T.1 ∪ M.triangleCarrier U.1) := by
  obtain ⟨kT, hedgeT⟩ := M.exists_oppositeEdgePoints_eq T heT hecard
  obtain ⟨kU, hedgeU⟩ := M.exists_oppositeEdgePoints_eq U heU hecard
  exact M.mem_interior_union_triangleCarrier_of_shared_edge hTU hecard heT heU hpEdge
    (M.orderedVertex_ne_of_not_mem_edgeVertices T kT hedgeT hpEdge hpNotVertices)
    (M.orderedVertex_ne_of_not_mem_edgeVertices U kU hedgeU hpEdge hpNotVertices)

 
theorem edgeCarrier_diff_vertices_subset_interior_support
    {e t : Finset M.Vertex} (ht : t ∈ M.triangles)
    (hecard : e.card = 2) (heT : e ⊆ t) (heNotBoundary : ¬M.IsBoundaryEdge e) :
    convexHull ℝ (M.position '' (e : Set M.Vertex)) \
        (M.position '' (e : Set M.Vertex)) ⊆ interior M.toPlaneComplex.support := by
  intro p hp
  have hcard := M.card_incidentTriangles_eq_two_of_not_boundary
    ht hecard heT heNotBoundary
  have htIncident : t ∈ M.incidentTriangles e :=
    M.mem_incidentTriangles_iff.mpr ⟨ht, heT⟩
  have hother : ∃ u ∈ M.incidentTriangles e, u ≠ t := by
    by_contra h
    push Not at h
    have hsingleton : M.incidentTriangles e = {t} := by
      ext u
      constructor
      · exact fun hu => Finset.mem_singleton.mpr (h u hu)
      · intro hu
        rw [Finset.mem_singleton.mp hu]
        exact htIncident
    rw [hsingleton] at hcard
    simp at hcard
  obtain ⟨u, huIncident, hut⟩ := hother
  have huData := M.mem_incidentTriangles_iff.mp huIncident
  let T : M.Triangle := ⟨t, ht⟩
  let U : M.Triangle := ⟨u, huData.1⟩
  have hpInteriorUnion :=
    M.mem_interior_union_triangleCarrier_of_shared_edge_of_not_mem_edgeVertices
      (T := T) (U := U) hut.symm hecard heT huData.2 hp.1 hp.2
  have hUnionSubset : M.triangleCarrier T.1 ∪ M.triangleCarrier U.1 ⊆
      M.toPlaneComplex.support := by
    rw [M.toPlaneComplex_support]
    exact Set.union_subset
      (Set.subset_iUnion_of_subset T.1
        (Set.subset_iUnion_of_subset T.2 (by rfl)))
      (Set.subset_iUnion_of_subset U.1
        (Set.subset_iUnion_of_subset U.2 (by rfl)))
  exact interior_mono hUnionSubset hpInteriorUnion

 
theorem exists_boundaryEdge_through_frontier_point {p : Plane}
    (hpFrontier : p ∈ frontier M.toPlaneComplex.support)
    (hpv : ∀ v : M.Vertex, p ≠ M.position v) :
    ∃ t ∈ M.triangles, ∃ e : Finset M.Vertex,
      M.IsBoundaryEdge e ∧ e ⊆ t ∧
        p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
  classical
  have hpFrontierUnion : p ∈ frontier (⋃ t ∈ M.triangles, M.triangleCarrier t) := by
    rw [M.toPlaneComplex_support] at hpFrontier
    simpa only [triangleCarrier] using hpFrontier
  have hpTriangleFrontier := M.frontier_biUnion_subset M.triangles hpFrontierUnion
  simp only [Set.mem_iUnion] at hpTriangleFrontier
  obtain ⟨t, ht, hpT⟩ := hpTriangleFrontier
  obtain ⟨e, hecard, heT, hpEdge⟩ := M.exists_edge_of_mem_frontier_triangle ht hpT
  have heEdges : e ∈ M.edges := by
    apply Finset.mem_biUnion.mpr
    exact ⟨t, ht, Finset.mem_powersetCard.mpr ⟨heT, hecard⟩⟩
  have htIncident : t ∈ M.incidentTriangles e :=
    M.mem_incidentTriangles_iff.mpr ⟨ht, heT⟩
  have hIncidentCard : (M.incidentTriangles e).card = 1 := by
    by_contra hne
    have hother : ∃ u ∈ M.incidentTriangles e, u ≠ t := by
      by_contra h
      push Not at h
      have hsingleton : M.incidentTriangles e = {t} := by
        ext u
        constructor
        · intro hu
          exact Finset.mem_singleton.mpr (h u hu)
        · intro hu
          rw [Finset.mem_singleton.mp hu]
          exact htIncident
      apply hne
      rw [hsingleton]
      simp
    obtain ⟨u, huIncident, hut⟩ := hother
    have huData := M.mem_incidentTriangles_iff.mp huIncident
    let T : M.Triangle := ⟨t, ht⟩
    let U : M.Triangle := ⟨u, huData.1⟩
    have hpInteriorUnion : p ∈ interior
        (M.triangleCarrier T.1 ∪ M.triangleCarrier U.1) :=
      M.mem_interior_union_triangleCarrier_of_shared_edge
        (T := T) (U := U) hut.symm hecard heT huData.2 hpEdge
          (fun i => hpv (M.orderedVertex T i))
          (fun i => hpv (M.orderedVertex U i))
    have hUnionSubset : M.triangleCarrier T.1 ∪ M.triangleCarrier U.1 ⊆
        M.toPlaneComplex.support := by
      change M.triangleCarrier t ∪ M.triangleCarrier u ⊆ M.toPlaneComplex.support
      rw [M.toPlaneComplex_support]
      exact Set.union_subset
        (Set.subset_iUnion_of_subset t
          (Set.subset_iUnion_of_subset ht (by rfl)))
        (Set.subset_iUnion_of_subset u
          (Set.subset_iUnion_of_subset huData.1 (by rfl)))
    have hpInteriorSupport : p ∈ interior M.toPlaneComplex.support :=
      interior_mono hUnionSubset hpInteriorUnion
    exact (Set.disjoint_left.1 disjoint_interior_frontier hpInteriorSupport hpFrontier)
  exact ⟨t, ht, e, ⟨heEdges, hIncidentCard⟩, heT, hpEdge⟩

theorem mem_frontier_iff_exists_boundaryEdge_of_nonvertex {p : Plane}
    (hpv : ∀ v : M.Vertex, p ≠ M.position v) :
    p ∈ frontier M.toPlaneComplex.support ↔
      ∃ e : Finset M.Vertex, M.IsBoundaryEdge e ∧
        p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
  constructor
  · intro hp
    obtain ⟨-, -, e, he, -, hpe⟩ :=
      M.exists_boundaryEdge_through_frontier_point hp hpv
    exact ⟨e, he, hpe⟩
  · rintro ⟨e, he, hpe⟩
    exact M.mem_frontier_of_mem_boundaryEdge he hpe hpv


theorem frontier_inter_triangleCarrier_diff_vertices {t : Finset M.Vertex}
    (ht : t ∈ M.triangles) :
    (frontier M.toPlaneComplex.support ∩ M.triangleCarrier t) \ Set.range M.position =
      (⋃ e ∈ M.boundaryEdges t,
        convexHull ℝ (M.position '' (e : Set M.Vertex))) \ Set.range M.position := by
  ext p
  constructor
  · rintro ⟨⟨hpFrontier, hpT⟩, hpNotVertex⟩
    have hpv : ∀ v : M.Vertex, p ≠ M.position v := by
      intro v hp
      exact hpNotVertex ⟨v, hp.symm⟩
    obtain ⟨e, he, hpEdge⟩ :=
      (M.mem_frontier_iff_exists_boundaryEdge_of_nonvertex hpv).mp hpFrontier
    obtain ⟨u, hu, heuPower⟩ := Finset.mem_biUnion.mp he.1
    have heuData := Finset.mem_powersetCard.mp heuPower
    have het : e ⊆ t := M.edge_subset_of_nonvertex_mem_triangleCarrier heuData.2
      heuData.1 hu ht hpEdge hpT hpv
    have heBoundary : e ∈ M.boundaryEdges t :=
      M.mem_boundaryEdges_iff.mpr ⟨het, heuData.2, he⟩
    exact ⟨Set.mem_iUnion_of_mem e (Set.mem_iUnion_of_mem heBoundary hpEdge), hpNotVertex⟩
  · rintro ⟨hpUnion, hpNotVertex⟩
    simp only [Set.mem_iUnion] at hpUnion
    obtain ⟨e, heBoundary, hpEdge⟩ := hpUnion
    have heData := M.mem_boundaryEdges_iff.mp heBoundary
    have hpv : ∀ v : M.Vertex, p ≠ M.position v := by
      intro v hp
      exact hpNotVertex ⟨v, hp.symm⟩
    refine ⟨⟨M.mem_frontier_of_mem_boundaryEdge heData.2.2 hpEdge hpv, ?_⟩,
      hpNotVertex⟩
    exact convexHull_mono (Set.image_mono heData.1) hpEdge

 
def HasNoIsolatedFrontierVertex (t : Finset M.Vertex) : Prop :=
  ∀ v : M.Vertex, M.position v ∈ frontier M.toPlaneComplex.support →
    M.position v ∈ M.triangleCarrier t →
      ∃ e ∈ M.boundaryEdges t,
        M.position v ∈ convexHull ℝ (M.position '' (e : Set M.Vertex))



theorem vertex_mem_triangle_of_frontier_not_mem_boundaryEdges (T : M.Triangle)
    (v : M.Vertex) (hvFrontier : M.position v ∈ frontier M.toPlaneComplex.support)
    (hvTriangle : M.position v ∈ M.triangleCarrier T.1)
    (hvBoundary : ∀ e ∈ M.boundaryEdges T.1,
      M.position v ∉ convexHull ℝ (M.position '' (e : Set M.Vertex))) :
    v ∈ T.1 := by
  have htriangleSubset : M.triangleCarrier T.1 ⊆ M.toPlaneComplex.support := by
    rw [M.toPlaneComplex_support]
    exact Set.subset_iUnion_of_subset T.1
      (Set.subset_iUnion_of_subset T.2 (by rfl))
  have hvNotInterior : M.position v ∉ interior (M.triangleCarrier T.1) := by
    intro hvInterior
    have hvSupportInterior := interior_mono htriangleSubset hvInterior
    exact Set.disjoint_left.mp disjoint_interior_frontier hvSupportInterior hvFrontier
  have htriangleClosed : IsClosed (M.triangleCarrier T.1) :=
    (T.1.finite_toSet.image M.position).isClosed_convexHull ℝ
  have hvTriangleFrontier : M.position v ∈ frontier (M.triangleCarrier T.1) := by
    rw [htriangleClosed.frontier_eq]
    exact ⟨hvTriangle, hvNotInterior⟩
  obtain ⟨e, hecard, heT, hvEdge⟩ :=
    M.exists_edge_of_mem_frontier_triangle T.2 hvTriangleFrontier
  have hvEdgeVertices : M.position v ∈ M.position '' (e : Set M.Vertex) := by
    by_contra hvNotVertices
    by_cases heBoundary : M.IsBoundaryEdge e
    · have heMem : e ∈ M.boundaryEdges T.1 :=
        M.mem_boundaryEdges_iff.mpr ⟨heT, hecard, heBoundary⟩
      exact hvBoundary e heMem hvEdge
    · have hcard := M.card_incidentTriangles_eq_two_of_not_boundary
          T.2 hecard heT heBoundary
      have hTIncident : T.1 ∈ M.incidentTriangles e :=
        M.mem_incidentTriangles_iff.mpr ⟨T.2, heT⟩
      have hother : ∃ u ∈ M.incidentTriangles e, u ≠ T.1 := by
        by_contra h
        push Not at h
        have hsingleton : M.incidentTriangles e = {T.1} := by
          ext u
          constructor
          · exact fun hu => Finset.mem_singleton.mpr (h u hu)
          · intro hu
            rw [Finset.mem_singleton.mp hu]
            exact hTIncident
        rw [hsingleton] at hcard
        simp at hcard
      obtain ⟨u, huIncident, huT⟩ := hother
      have huData := M.mem_incidentTriangles_iff.mp huIncident
      let U : M.Triangle := ⟨u, huData.1⟩
      have hvInteriorUnion :=
        M.mem_interior_union_triangleCarrier_of_shared_edge_of_not_mem_edgeVertices
          (T := T) (U := U) huT.symm hecard heT huData.2 hvEdge hvNotVertices
      have hUnionSubset : M.triangleCarrier T.1 ∪ M.triangleCarrier U.1 ⊆
          M.toPlaneComplex.support := by
        rw [M.toPlaneComplex_support]
        exact Set.union_subset
          (Set.subset_iUnion_of_subset T.1
            (Set.subset_iUnion_of_subset T.2 (by rfl)))
          (Set.subset_iUnion_of_subset U.1
            (Set.subset_iUnion_of_subset U.2 (by rfl)))
      have hvSupportInterior := interior_mono hUnionSubset hvInteriorUnion
      exact Set.disjoint_left.mp disjoint_interior_frontier hvSupportInterior hvFrontier
  obtain ⟨w, hwe, hwv⟩ := hvEdgeVertices
  have hw : w = v := M.position_injective (hwv.trans rfl)
  rw [← hw]
  exact heT hwe



theorem hasNoIsolatedFrontierVertex_of_boundaryEdges_card_two (T : M.Triangle)
    (hcard : (M.boundaryEdges T.1).card = 2) :
    M.HasNoIsolatedFrontierVertex T.1 := by
  intro v hvFrontier hvTriangle
  by_contra hexists
  push Not at hexists
  have hvT := M.vertex_mem_triangle_of_frontier_not_mem_boundaryEdges
    T v hvFrontier hvTriangle hexists
  obtain ⟨e, f, hef, hboundary⟩ := Finset.card_eq_two.mp hcard
  have heMem : e ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
  have hfMem : f ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
  have heData := M.mem_boundaryEdges_iff.mp heMem
  have hfData := M.mem_boundaryEdges_iff.mp hfMem
  have hvNotE : v ∉ e := by
    intro hve
    exact hexists e heMem (subset_convexHull ℝ _ ⟨v, hve, rfl⟩)
  have hvNotF : v ∉ f := by
    intro hvf
    exact hexists f hfMem (subset_convexHull ℝ _ ⟨v, hvf, rfl⟩)
  have heraseCard : (T.1.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hvT, M.card_triangle T.1 T.2]
  have heErase : e = T.1.erase v :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => Finset.mem_erase.mpr
        ⟨fun hwv => hvNotE (hwv ▸ hw), heData.1 hw⟩)
      (by rw [heData.2.1, heraseCard])
  have hfErase : f = T.1.erase v :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => Finset.mem_erase.mpr
        ⟨fun hwv => hvNotF (hwv ▸ hw), hfData.1 hw⟩)
      (by rw [hfData.2.1, heraseCard])
  exact hef (heErase.trans hfErase.symm)

theorem frontier_inter_triangleCarrier_eq_boundaryEdges {t : Finset M.Vertex}
    (ht : t ∈ M.triangles) (hvertices : M.HasNoIsolatedFrontierVertex t) :
    frontier M.toPlaneComplex.support ∩ M.triangleCarrier t =
      ⋃ e ∈ M.boundaryEdges t,
        convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
  apply Set.Subset.antisymm
  · intro p hp
    by_cases hpVertex : p ∈ Set.range M.position
    · obtain ⟨v, rfl⟩ := hpVertex
      obtain ⟨e, he, hpe⟩ := hvertices v hp.1 hp.2
      exact Set.mem_iUnion_of_mem e (Set.mem_iUnion_of_mem he hpe)
    · have hpDiff : p ∈
          (frontier M.toPlaneComplex.support ∩ M.triangleCarrier t) \
            Set.range M.position := ⟨hp, hpVertex⟩
      rw [M.frontier_inter_triangleCarrier_diff_vertices ht] at hpDiff
      exact hpDiff.1
  · intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨e, he, hpe⟩ := hp
    have heData := M.mem_boundaryEdges_iff.mp he
    exact ⟨M.boundaryEdgeCarrier_subset_frontier heData.2.2 hpe,
      convexHull_mono (Set.image_mono heData.1) hpe⟩



theorem exists_free_triangle (hfrontier : (frontier M.toPlaneComplex.support).Infinite) :
    ∃ t, M.IsFreeTriangle t := by
  classical
  let vertexPositions : Finset Plane := Finset.univ.image M.position
  obtain ⟨p, hpFrontier, hpNotVertex⟩ :=
    hfrontier.exists_notMem_finset vertexPositions
  have hpv : ∀ v : M.Vertex, p ≠ M.position v := by
    intro v hpv
    apply hpNotVertex
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hpv.symm⟩
  obtain ⟨t, ht, e, he, het, -⟩ :=
    M.exists_boundaryEdge_through_frontier_point hpFrontier hpv
  exact ⟨t, ht, e, he, het⟩

 
theorem frontier_infinite_of_triangles_nonempty (hne : M.triangles.Nonempty) :
    (frontier M.toPlaneComplex.support).Infinite := by
  classical
  obtain ⟨t, ht⟩ := hne
  let T : M.Triangle := ⟨t, ht⟩
  have hcarrierInterior : (interior (M.triangleCarrier t)).Nonempty := by
    let b := M.triangleAffineBasis ht
    have hrange := M.range_triangleAffineBasis ht
    have hspan : affineSpan ℝ (Set.range b) = ⊤ := b.tot
    have hnonempty := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
    simpa only [triangleCarrier, b, hrange] using hnonempty
  have hcarrierSubset : M.triangleCarrier t ⊆ M.toPlaneComplex.support := by
    rw [M.toPlaneComplex_support]
    exact Set.subset_iUnion_of_subset t
      (Set.subset_iUnion_of_subset ht (by rfl))
  have hinterior : (interior M.toPlaneComplex.support).Nonempty :=
    hcarrierInterior.mono (interior_mono hcarrierSubset)
  have hsupportClosed : IsClosed M.toPlaneComplex.support :=
    M.toPlaneComplex.isCompact_support.isClosed
  have hsupportNe : M.toPlaneComplex.support ≠ Set.univ :=
    M.toPlaneComplex.isCompact_support.ne_univ
  obtain ⟨q, hq⟩ : (M.toPlaneComplex.supportᶜ).Nonempty :=
    Set.nonempty_compl.mpr hsupportNe
  have hqInterior : q ∈ interior M.toPlaneComplex.supportᶜ := by
    rw [hsupportClosed.isOpen_compl.interior_eq]
    exact hq
  intro hfinite
  have hconnected : IsConnected ((frontier M.toPlaneComplex.support)ᶜ) :=
    hfinite.countable.isConnected_compl_of_one_lt_rank (by
      apply Module.one_lt_rank_of_one_lt_finrank
      simp [Plane])
  have hdecomp : (frontier M.toPlaneComplex.support)ᶜ =
      interior M.toPlaneComplex.support ∪ interior M.toPlaneComplex.supportᶜ :=
    compl_frontier_eq_union_interior
  have hdisjoint : Disjoint (interior M.toPlaneComplex.support)
      (interior M.toPlaneComplex.supportᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  obtain ⟨p, hpInterior⟩ := hinterior
  have hpComplFrontier : p ∈ (frontier M.toPlaneComplex.support)ᶜ := by
    rw [hdecomp]
    exact Or.inl hpInterior
  have hallInterior : (frontier M.toPlaneComplex.support)ᶜ ⊆
      interior M.toPlaneComplex.support :=
    hconnected.isPreconnected.subset_left_of_subset_union isOpen_interior isOpen_interior
      hdisjoint (by rw [hdecomp]) ⟨p, hpComplFrontier, hpInterior⟩
  have hqComplFrontier : q ∈ (frontier M.toPlaneComplex.support)ᶜ := by
    rw [hdecomp]
    exact Or.inr hqInterior
  exact Set.disjoint_left.mp hdisjoint (hallInterior hqComplFrontier) hqInterior

theorem exists_free_triangle_of_triangles_nonempty (hne : M.triangles.Nonempty) :
    ∃ t, M.IsFreeTriangle t :=
  M.exists_free_triangle (M.frontier_infinite_of_triangles_nonempty hne)

end TriangleMesh

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.CommonSubdivision -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise


namespace TriangleMesh

variable (M : TriangleMesh)


noncomputable def triangleCoords (T : M.Triangle) :
    Plane →ᵃ[ℝ] (M.Vertex → ℝ) := by
  classical
  let b := affineBasisOfTriangle
    (M.position ∘ M.orderedVertex T)
    (M.orderedVertex_affineIndependent T)
  exact AffineMap.pi fun v =>
    if hv : v ∈ T.1 then
      b.coord (M.triangleEquiv T ⟨v, hv⟩)
    else
      AffineMap.const ℝ Plane 0

@[simp] theorem triangleCoords_apply_of_mem (T : M.Triangle)
    {v : M.Vertex} (hv : v ∈ T.1) (p : Plane) :
    M.triangleCoords T p v =
      (affineBasisOfTriangle
        (M.position ∘ M.orderedVertex T)
        (M.orderedVertex_affineIndependent T)).coord
          (M.triangleEquiv T ⟨v, hv⟩) p := by
  classical
  simp [triangleCoords, hv]

@[simp] theorem triangleCoords_apply_of_notMem (T : M.Triangle)
    {v : M.Vertex} (hv : v ∉ T.1) (p : Plane) :
    M.triangleCoords T p v = 0 := by
  classical
  simp [triangleCoords, hv]


noncomputable def coordinateLines : List (Plane →ᵃ[ℝ] ℝ) :=
  (Finset.univ : Finset M.Triangle).toList.flatMap fun t =>
    (Finset.univ : Finset (Fin 3)).toList.map (M.oppositeCoord t)

theorem oppositeCoord_mem_coordinateLines (t : M.Triangle) (k : Fin 3) :
    M.oppositeCoord t k ∈ M.coordinateLines := by
  simp [coordinateLines]

 
noncomputable def refineTo (M N : TriangleMesh) : TriangleMesh :=
  M.refineByLines N.coordinateLines

theorem refineTo_support (N : TriangleMesh) :
    (M.refineTo N).toPlaneComplex.support = M.toPlaneComplex.support :=
  M.refineByLines_support N.coordinateLines

theorem refineTo_subdivides_left (N : TriangleMesh) :
    (M.refineTo N).toPlaneComplex.Subdivides M.toPlaneComplex :=
  M.refineByLines_subdivides N.coordinateLines

theorem refineTo_isMonochromatic (N : TriangleMesh) (t : N.Triangle) (k : Fin 3) :
    (M.refineTo N).IsMonochromatic (N.oppositeCoord t k) :=
  M.refineByLines_isMonochromatic_of_mem N.coordinateLines
    (N.oppositeCoord_mem_coordinateLines t k)

 
theorem interior_affine_nonneg_of_surjective (f : Plane →ᵃ[ℝ] ℝ)
    (hf : Function.Surjective f) :
    interior {x | 0 ≤ f x} = {x | 0 < f x} := by
  change interior (f ⁻¹' Set.Ici 0) = f ⁻¹' Set.Ioi 0
  rw [← (f.isOpenMap f.continuous_of_finiteDimensional hf).preimage_interior_eq_interior_preimage
      f.continuous_of_finiteDimensional, interior_Ici]

 
theorem interior_affine_nonpos_of_surjective (f : Plane →ᵃ[ℝ] ℝ)
    (hf : Function.Surjective f) :
    interior {x | f x ≤ 0} = {x | f x < 0} := by
  change interior (f ⁻¹' Set.Iic 0) = f ⁻¹' Set.Iio 0
  rw [← (f.isOpenMap f.continuous_of_finiteDimensional hf).preimage_interior_eq_interior_preimage
      f.continuous_of_finiteDimensional, interior_Iic]



theorem exists_target_triangle_of_refineTo
    (N : TriangleMesh) (hsupport : M.toPlaneComplex.support = N.toPlaneComplex.support)
    (T : (M.refineTo N).Triangle) :
    ∃ U : N.Triangle,
      (M.refineTo N).triangleCarrier T.1 ⊆ N.triangleCarrier U.1 := by
  let R := M.refineTo N
  obtain ⟨x, hx⟩ := R.interior_triangleCarrier_nonempty T
  have hxSupport : x ∈ N.toPlaneComplex.support := by
    rw [← hsupport, ← M.refineTo_support N]
    rw [R.toPlaneComplex_support]
    exact Set.mem_iUnion.mpr ⟨T.1, Set.mem_iUnion.mpr ⟨T.2, interior_subset hx⟩⟩
  rw [N.toPlaneComplex_support] at hxSupport
  simp only [Set.mem_iUnion] at hxSupport
  obtain ⟨u, hu, hxu⟩ := hxSupport
  let U : N.Triangle := ⟨u, hu⟩
  refine ⟨U, ?_⟩
  have hxCoordPos (k : Fin 3) : 0 < N.oppositeCoord U k x := by
    have hxnonneg : 0 ≤ N.oppositeCoord U k x :=
      N.oppositeCoord_nonneg_of_mem_parent U k hxu
    rcases M.refineTo_isMonochromatic N U k T.1 T.2 with hpos | hneg
    · have hsubset : R.triangleCarrier T.1 ⊆ {p | 0 ≤ N.oppositeCoord U k p} := by
        apply convexHull_min
        · rintro p ⟨v, hv, rfl⟩
          exact hpos v hv
        · exact ((convex_Ici (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
      have hxint := interior_mono hsubset hx
      have hsurj : Function.Surjective (N.oppositeCoord U k) := by
        simpa only [oppositeCoord] using
          (affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
            (N.orderedVertex_affineIndependent U)).surjective_coord k
      rw [interior_affine_nonneg_of_surjective (N.oppositeCoord U k)
        hsurj] at hxint
      exact hxint
    · have hsubset : R.triangleCarrier T.1 ⊆ {p | N.oppositeCoord U k p ≤ 0} := by
        apply convexHull_min
        · rintro p ⟨v, hv, rfl⟩
          exact hneg v hv
        · exact ((convex_Iic (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
      have hxint := interior_mono hsubset hx
      have hsurj : Function.Surjective (N.oppositeCoord U k) := by
        simpa only [oppositeCoord] using
          (affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
            (N.orderedVertex_affineIndependent U)).surjective_coord k
      rw [interior_affine_nonpos_of_surjective (N.oppositeCoord U k)
        hsurj] at hxint
      change N.oppositeCoord U k x < 0 at hxint
      linarith
  intro p hp
  let b := affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
    (N.orderedVertex_affineIndependent U)
  have hcarrier : N.triangleCarrier U.1 = {q | ∀ k : Fin 3, 0 ≤ b.coord k q} := by
    rw [TriangleMesh.triangleCarrier]
    have hrange : N.position '' (U.1 : Set N.Vertex) = Set.range b := by
      change N.position '' (U.1 : Set N.Vertex) =
        Set.range (N.position ∘ N.orderedVertex U)
      rw [Set.range_comp, N.range_orderedVertex U]
    rw [hrange, b.convexHull_eq_nonneg_coord]
  rw [hcarrier]
  intro k
  change 0 ≤ N.oppositeCoord U k p
  rcases M.refineTo_isMonochromatic N U k T.1 T.2 with hpos | hneg
  · apply convexHull_min ?_
      ((convex_Ici (0 : ℝ)).affine_preimage (N.oppositeCoord U k)) hp
    rintro q ⟨v, hv, rfl⟩
    exact hpos v hv
  · have hsubset : R.triangleCarrier T.1 ⊆ {q | N.oppositeCoord U k q ≤ 0} := by
      apply convexHull_min
      · rintro q ⟨v, hv, rfl⟩
        exact hneg v hv
      · exact ((convex_Iic (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
    have hpnonpos := hsubset hp
    have hxpos := hxCoordPos k
    have hxnonpos := hsubset (interior_subset hx)
    exfalso
    exact (not_lt_of_ge hxnonpos) hxpos



theorem exists_target_triangle_of_refineByLines_of_interior_inter_support
    (N : TriangleMesh) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hlines : ∀ a ∈ N.coordinateLines, a ∈ lines)
    (T : (M.refineByLines lines).Triangle)
    (hhit : (interior ((M.refineByLines lines).triangleCarrier T.1) ∩
      N.toPlaneComplex.support).Nonempty) :
    ∃ U : N.Triangle,
      (M.refineByLines lines).triangleCarrier T.1 ⊆ N.triangleCarrier U.1 := by
  let R := M.refineByLines lines
  obtain ⟨x, hxint, hxSupport⟩ := hhit
  rw [N.toPlaneComplex_support] at hxSupport
  simp only [Set.mem_iUnion] at hxSupport
  obtain ⟨u, hu, hxu⟩ := hxSupport
  let U : N.Triangle := ⟨u, hu⟩
  refine ⟨U, ?_⟩
  have hmono (k : Fin 3) : R.IsMonochromatic (N.oppositeCoord U k) :=
    M.refineByLines_isMonochromatic_of_mem lines
      (hlines _ (N.oppositeCoord_mem_coordinateLines U k))
  have hxCoordPos (k : Fin 3) : 0 < N.oppositeCoord U k x := by
    have hxnonneg : 0 ≤ N.oppositeCoord U k x :=
      N.oppositeCoord_nonneg_of_mem_parent U k hxu
    rcases hmono k T.1 T.2 with hpos | hneg
    · have hsubset : R.triangleCarrier T.1 ⊆ {p | 0 ≤ N.oppositeCoord U k p} := by
        apply convexHull_min
        · rintro p ⟨v, hv, rfl⟩
          exact hpos v hv
        · exact ((convex_Ici (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
      have hxint' := interior_mono hsubset hxint
      have hsurj : Function.Surjective (N.oppositeCoord U k) := by
        simpa only [oppositeCoord] using
          (affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
            (N.orderedVertex_affineIndependent U)).surjective_coord k
      rw [interior_affine_nonneg_of_surjective (N.oppositeCoord U k)
        hsurj] at hxint'
      exact hxint'
    · have hsubset : R.triangleCarrier T.1 ⊆ {p | N.oppositeCoord U k p ≤ 0} := by
        apply convexHull_min
        · rintro p ⟨v, hv, rfl⟩
          exact hneg v hv
        · exact ((convex_Iic (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
      have hxint' := interior_mono hsubset hxint
      have hsurj : Function.Surjective (N.oppositeCoord U k) := by
        simpa only [oppositeCoord] using
          (affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
            (N.orderedVertex_affineIndependent U)).surjective_coord k
      rw [interior_affine_nonpos_of_surjective (N.oppositeCoord U k)
        hsurj] at hxint'
      change N.oppositeCoord U k x < 0 at hxint'
      linarith
  intro p hp
  let b := affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
    (N.orderedVertex_affineIndependent U)
  have hcarrier : N.triangleCarrier U.1 = {q | ∀ k : Fin 3, 0 ≤ b.coord k q} := by
    rw [TriangleMesh.triangleCarrier]
    have hrange : N.position '' (U.1 : Set N.Vertex) = Set.range b := by
      change N.position '' (U.1 : Set N.Vertex) =
        Set.range (N.position ∘ N.orderedVertex U)
      rw [Set.range_comp, N.range_orderedVertex U]
    rw [hrange, b.convexHull_eq_nonneg_coord]
  rw [hcarrier]
  intro k
  change 0 ≤ N.oppositeCoord U k p
  rcases hmono k T.1 T.2 with hpos | hneg
  · apply convexHull_min ?_
      ((convex_Ici (0 : ℝ)).affine_preimage (N.oppositeCoord U k)) hp
    rintro q ⟨v, hv, rfl⟩
    exact hpos v hv
  · have hsubset : R.triangleCarrier T.1 ⊆ {q | N.oppositeCoord U k q ≤ 0} := by
      apply convexHull_min
      · rintro q ⟨v, hv, rfl⟩
        exact hneg v hv
      · exact ((convex_Iic (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
    have hxnonpos := hsubset (interior_subset hxint)
    exact False.elim ((not_lt_of_ge hxnonpos) (hxCoordPos k))



theorem exists_target_triangle_of_refineTo_of_interior_inter_support
    (N : TriangleMesh) (T : (M.refineTo N).Triangle)
    (hhit : (interior ((M.refineTo N).triangleCarrier T.1) ∩
      N.toPlaneComplex.support).Nonempty) :
    ∃ U : N.Triangle,
      (M.refineTo N).triangleCarrier T.1 ⊆ N.triangleCarrier U.1 := by
  exact M.exists_target_triangle_of_refineByLines_of_interior_inter_support N
    N.coordinateLines (fun _ ha => ha) T hhit


theorem refineTo_subdivides_right (N : TriangleMesh)
    (hsupport : M.toPlaneComplex.support = N.toPlaneComplex.support) :
    (M.refineTo N).toPlaneComplex.Subdivides N.toPlaneComplex := by
  constructor
  · exact (M.refineTo_support N).trans hsupport
  · intro s hs
    obtain ⟨-, t, ht, hst⟩ := (M.refineTo N).mem_faces_iff.mp hs
    let T : (M.refineTo N).Triangle := ⟨t, ht⟩
    obtain ⟨U, hTU⟩ := M.exists_target_triangle_of_refineTo N hsupport T
    refine ⟨U.1, N.mem_faces_iff.mpr ⟨?_, U.1, U.2, subset_rfl⟩, ?_⟩
    · exact Finset.card_pos.mp (by rw [N.card_triangle U.1 U.2]; omega)
    · exact (convexHull_mono (Set.image_mono hst)).trans hTU

 
theorem exists_common_subdivision (N : TriangleMesh)
    (hsupport : M.toPlaneComplex.support = N.toPlaneComplex.support) :
    ∃ R : TriangleMesh,
      R.toPlaneComplex.Subdivides M.toPlaneComplex ∧
        R.toPlaneComplex.Subdivides N.toPlaneComplex := by
  exact ⟨M.refineTo N, M.refineTo_subdivides_left N,
    M.refineTo_subdivides_right N hsupport⟩

end TriangleMesh

namespace PlaneComplex

variable (K : PlaneComplex)

 
noncomputable def toTriangleMesh : TriangleMesh where
  Vertex := K.Vertex
  position := K.position
  position_injective := K.position_injective
  triangles := K.cells
  card_triangle := fun _ ht => K.card_of_mem_cells ht
  affineIndependent_triangle := fun t ht => K.affineIndependent t (K.mem_simplexes_of_mem_cells ht)
  triangle_inter := fun s hs t ht =>
    K.face_inter s (K.mem_simplexes_of_mem_cells hs) t (K.mem_simplexes_of_mem_cells ht)

@[simp] theorem toTriangleMesh_position : K.toTriangleMesh.position = K.position := rfl

@[simp] theorem toTriangleMesh_triangles : K.toTriangleMesh.triangles = K.cells := rfl

 
theorem toTriangleMesh_support (hpure : K.IsPure2) :
    K.toTriangleMesh.toPlaneComplex.support = K.support := by
  rw [TriangleMesh.toPlaneComplex_support]
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    exact K.cellCarrier_subset_support (K.mem_simplexes_of_mem_cells ht) hxt
  · intro x hx
    rw [PlaneComplex.support] at hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hst, htcard⟩ := hpure s hs
    have htcell : t ∈ K.cells := Finset.mem_filter.mpr ⟨ht, htcard⟩
    exact ⟨t, htcell, convexHull_mono (Set.image_mono hst) hxs⟩


theorem exists_common_subdivision {K L : PlaneComplex}
    (hKpure : K.IsPure2) (hLpure : L.IsPure2) (hsupport : K.support = L.support) :
    ∃ R : TriangleMesh,
      R.toPlaneComplex.Subdivides K ∧ R.toPlaneComplex.Subdivides L := by
  have hmeshSupport : K.toTriangleMesh.toPlaneComplex.support =
      L.toTriangleMesh.toPlaneComplex.support := by
    rw [K.toTriangleMesh_support hKpure, L.toTriangleMesh_support hLpure, hsupport]
  obtain ⟨R, hRK, hRL⟩ := K.toTriangleMesh.exists_common_subdivision
    L.toTriangleMesh hmeshSupport
  refine ⟨R, hRK.trans ?_, hRL.trans ?_⟩
  · constructor
    · exact K.toTriangleMesh_support hKpure
    · intro s hs
      obtain ⟨-, t, ht, hst⟩ := K.toTriangleMesh.mem_faces_iff.mp hs
      exact ⟨t, K.mem_simplexes_of_mem_cells ht,
        convexHull_mono (Set.image_mono hst)⟩
  · constructor
    · exact L.toTriangleMesh_support hLpure
    · intro s hs
      obtain ⟨-, t, ht, hst⟩ := L.toTriangleMesh.mem_faces_iff.mp hs
      exact ⟨t, L.mem_simplexes_of_mem_cells ht,
        convexHull_mono (Set.image_mono hst)⟩

end PlaneComplex



theorem affineMap_injective_of_injOn_of_interior_nonempty
    (g : Plane →ᵃ[ℝ] Plane) {A : Set Plane} (hA : (interior A).Nonempty)
    (hinj : Set.InjOn g A) : Function.Injective g := by
  intro p q hpq
  by_contra hpqne
  obtain ⟨x, hx⟩ := hA
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let d : Plane := q - p
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hpqne)
  have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let t : ℝ := r / (2 * ‖d‖)
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) hnorm)
  let y : Plane := t • d + x
  have hyball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [show y - x = t • d by simp [y]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    have hnormne : ‖d‖ ≠ 0 := hnorm.ne'
    field_simp [hnormne]
    nlinarith
  have hyA : y ∈ A := hball hyball
  have hxA : x ∈ A := interior_subset hx
  have hgy : g y = g x := by
    change g (t • d +ᵥ x) = g x
    rw [g.map_vadd, map_smul, show d = q -ᵥ p by rfl, g.linearMap_vsub, hpq,
      vsub_self, smul_zero, zero_vadd]
  have hyx : y = x := hinj hyA hxA hgy
  have htd : t • d = 0 := by
    change t • d + x = x at hyx
    exact add_right_cancel (hyx.trans (zero_add x).symm)
  exact hd ((smul_eq_zero.mp htd).resolve_left ht.ne')

namespace PlaneComplex

variable (K : PlaneComplex)


noncomputable def mapComplexOn (f : Plane → Plane)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ K.support)
    (hinj : Set.InjOn f K.support)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) : PlaneComplex where
  Vertex := K.Vertex
  position := f ∘ K.position
  position_injective := by
    intro v w hvw
    exact K.position_injective (hinj (hvertex v) (hvertex w) hvw)
  simplexes := K.simplexes
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := K.card_le_three
  down_closed := K.down_closed
  affineIndependent := by
    intro s hs
    by_cases hcard : s.card ≤ 2
    · let A : Finset Plane := s.image (f ∘ K.position)
      have hAcard : A.card ≤ 2 := Finset.card_image_le.trans hcard
      let e : s ↪ A :=
        { toFun := fun v =>
            ⟨f (K.position v), Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩
          inj' := by
            intro v w hvw
            apply Subtype.ext
            apply K.position_injective
            apply hinj (hvertex v) (hvertex w)
            exact congrArg Subtype.val hvw }
      exact (affineIndependent_finset_of_card_le_two A hAcard).comp_embedding e
    · have hcard3 : s.card = 3 := by
        have := K.card_le_three s hs
        omega
      obtain ⟨g, hfg⟩ := haffine s hs
      have hinterior : (interior (K.cellCarrier s)).Nonempty := by
        rw [PlaneComplex.cellCarrier]
        have hrange : Set.range (fun v : s => K.position v) =
            K.position '' (s : Set K.Vertex) := by
          ext x
          simp
        rw [← hrange]
        apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
        exact ((K.affineIndependent s hs).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
          (by simp [hcard3, Plane])
      have hgInjOn : Set.InjOn g (K.cellCarrier s) := by
        intro x hx y hy hxy
        apply hinj (K.cellCarrier_subset_support hs hx) (K.cellCarrier_subset_support hs hy)
        rw [hfg hx, hfg hy]
        exact hxy
      have hgInj : Function.Injective g :=
        affineMap_injective_of_injOn_of_interior_nonempty g hinterior hgInjOn
      have hmap := (K.affineIndependent s hs).map' g hgInj
      convert hmap using 1
      funext v
      simpa only [Function.comp_apply] using
        hfg (subset_convexHull ℝ _ ⟨v, v.2, rfl⟩)
  face_inter := by
    intro s hs t ht
    have hcarrier (u : Finset K.Vertex) (hu : u ∈ K.simplexes) :
        convexHull ℝ ((f ∘ K.position) '' (u : Set K.Vertex)) =
          f '' K.cellCarrier u := by
      rw [Set.image_comp]
      exact IsAffineOn.image_convexHull (haffine u hu)
    rw [hcarrier s hs, hcarrier t ht]
    rw [← hinj.image_inter (K.cellCarrier_subset_support hs)
      (K.cellCarrier_subset_support ht)]
    have hsource : K.cellCarrier s ∩ K.cellCarrier t = K.cellCarrier (s ∩ t) := by
      simpa [PlaneComplex.cellCarrier] using K.face_inter s hs t ht
    rw [hsource]
    by_cases hne : (s ∩ t).Nonempty
    · exact (hcarrier (s ∩ t) (K.down_closed s hs _ Finset.inter_subset_left hne)).symm
    · have hempty : s ∩ t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty, PlaneComplex.cellCarrier]

theorem mapComplexOn_cellCarrier (f : Plane → Plane)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ K.support)
    (hinj : Set.InjOn f K.support)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s))
    {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    (K.mapComplexOn f hvertex hinj haffine).cellCarrier s =
      f '' K.cellCarrier s := by
  change convexHull ℝ ((f ∘ K.position) '' (s : Set K.Vertex)) = _
  rw [Set.image_comp]
  exact IsAffineOn.image_convexHull (haffine s hs)

theorem mapComplexOn_support (f : Plane → Plane)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ K.support)
    (hinj : Set.InjOn f K.support)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    (K.mapComplexOn f hvertex hinj haffine).support = f '' K.support := by
  rw [PlaneComplex.support, PlaneComplex.support]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hxs⟩
    rw [K.mapComplexOn_cellCarrier f hvertex hinj haffine hs] at hxs
    obtain ⟨y, hys, rfl⟩ := hxs
    exact ⟨y, ⟨s, hs, hys⟩, rfl⟩
  · rintro ⟨y, ⟨s, hs, hys⟩, rfl⟩
    exact ⟨s, hs, by
      rw [K.mapComplexOn_cellCarrier f hvertex hinj haffine hs]
      exact ⟨y, hys, rfl⟩⟩

theorem IsPure2.mapComplexOn (hpure : K.IsPure2) (f : Plane → Plane)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ K.support)
    (hinj : Set.InjOn f K.support)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    (K.mapComplexOn f hvertex hinj haffine).IsPure2 := by
  intro s hs
  exact hpure s hs

 
noncomputable def mapComplex (f : Plane → Plane)
    (hinj : Function.Injective f)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) : PlaneComplex where
  Vertex := K.Vertex
  position := f ∘ K.position
  position_injective := by
    intro v w hvw
    exact K.position_injective (hinj hvw)
  simplexes := K.simplexes
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := K.card_le_three
  down_closed := K.down_closed
  affineIndependent := by
    intro s hs
    by_cases hcard : s.card ≤ 2
    · let A : Finset Plane := s.image (f ∘ K.position)
      have hAcard : A.card ≤ 2 := (Finset.card_image_le.trans hcard)
      have hAI := affineIndependent_finset_of_card_le_two A hAcard
      let e : s ↪ A :=
        { toFun := fun v => ⟨f (K.position v), Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩
          inj' := by
            intro v w hvw
            apply Subtype.ext
            apply K.position_injective
            apply hinj
            exact congrArg Subtype.val hvw }
      exact hAI.comp_embedding e
    · have hcard3 : s.card = 3 := by
        have := K.card_le_three s hs
        omega
      obtain ⟨g, hfg⟩ := haffine s hs
      have hinterior : (interior (K.cellCarrier s)).Nonempty := by
        rw [PlaneComplex.cellCarrier]
        have hrange : Set.range (fun v : s => K.position v) =
            K.position '' (s : Set K.Vertex) := by
          ext x
          simp
        rw [← hrange]
        apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
        exact ((K.affineIndependent s hs).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
          (by simp [hcard3, Plane])
      have hgInjOn : Set.InjOn g (K.cellCarrier s) := by
        intro x hx y hy hxy
        apply hinj
        rw [hfg hx, hfg hy]
        exact hxy
      have hgInj : Function.Injective g :=
        affineMap_injective_of_injOn_of_interior_nonempty g hinterior hgInjOn
      have hmap := (K.affineIndependent s hs).map' g hgInj
      convert hmap using 1
      funext v
      simpa only [Function.comp_apply] using
        hfg (subset_convexHull ℝ _ ⟨v, v.2, rfl⟩)
  face_inter := by
    intro s hs t ht
    have hcarrier (u : Finset K.Vertex) (hu : u ∈ K.simplexes) :
        convexHull ℝ ((f ∘ K.position) '' (u : Set K.Vertex)) =
          f '' K.cellCarrier u := by
      rw [Set.image_comp]
      exact IsAffineOn.image_convexHull (haffine u hu)
    rw [hcarrier s hs, hcarrier t ht]
    rw [← hinj.injOn.image_inter (K.cellCarrier_subset_support hs)
      (K.cellCarrier_subset_support ht)]
    have hsource : K.cellCarrier s ∩ K.cellCarrier t = K.cellCarrier (s ∩ t) := by
      simpa [PlaneComplex.cellCarrier] using K.face_inter s hs t ht
    rw [hsource]
    by_cases hne : (s ∩ t).Nonempty
    · exact (hcarrier (s ∩ t) (K.down_closed s hs _ Finset.inter_subset_left hne)).symm
    · have hempty : s ∩ t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty, PlaneComplex.cellCarrier]

theorem mapComplex_cellCarrier (f : Plane → Plane)
    (hinj : Function.Injective f)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s))
    {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    (K.mapComplex f hinj haffine).cellCarrier s = f '' K.cellCarrier s := by
  change convexHull ℝ ((f ∘ K.position) '' (s : Set K.Vertex)) = _
  rw [Set.image_comp]
  exact IsAffineOn.image_convexHull (haffine s hs)

theorem mapComplex_support (f : Plane → Plane)
    (hinj : Function.Injective f)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    (K.mapComplex f hinj haffine).support = f '' K.support := by
  rw [PlaneComplex.support, PlaneComplex.support]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hxs⟩
    rw [K.mapComplex_cellCarrier f hinj haffine hs] at hxs
    obtain ⟨y, hys, rfl⟩ := hxs
    exact ⟨y, ⟨s, hs, hys⟩, rfl⟩
  · rintro ⟨y, ⟨s, hs, hys⟩, rfl⟩
    exact ⟨s, hs, by
      rw [K.mapComplex_cellCarrier f hinj haffine hs]
      exact ⟨y, hys, rfl⟩⟩

theorem IsPure2.mapComplex (hpure : K.IsPure2) (f : Plane → Plane)
    (hinj : Function.Injective f)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    (K.mapComplex f hinj haffine).IsPure2 := by
  intro s hs
  exact hpure s hs



theorem inverse_affineOn_of_subdivides_mapComplex
    (hpure : K.IsPure2) (h : Plane ≃ₜ Plane)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn h (K.cellCarrier s))
    {R : PlaneComplex}
    (hR : R.Subdivides (K.mapComplex h h.injective haffine)) :
    ∀ s ∈ R.simplexes, IsAffineOn h.symm (R.cellCarrier s) := by
  intro s hs
  obtain ⟨u, hu, hsu⟩ := hR.2 s hs
  obtain ⟨t, ht, hut, htcard⟩ := hpure u hu
  have htcell : t ∈ K.simplexes := ht
  have hutCarrier :
      (K.mapComplex h h.injective haffine).cellCarrier u ⊆
        (K.mapComplex h h.injective haffine).cellCarrier t :=
    convexHull_mono (Set.image_mono hut)
  have hsTarget : R.cellCarrier s ⊆ h '' K.cellCarrier t := by
    exact hsu.trans (hutCarrier.trans_eq
      (K.mapComplex_cellCarrier h h.injective haffine htcell))
  obtain ⟨g, hgh⟩ := haffine t htcell
  have hinterior : (interior (K.cellCarrier t)).Nonempty := by
    rw [PlaneComplex.cellCarrier]
    have hrange : Set.range (fun v : t => K.position v) =
        K.position '' (t : Set K.Vertex) := by
      ext x
      simp
    rw [← hrange]
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    exact ((K.affineIndependent t htcell).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
      (by simp [htcard, Plane])
  have hgInjOn : Set.InjOn g (K.cellCarrier t) := by
    intro x hx y hy hxy
    apply h.injective
    rw [hgh hx, hgh hy]
    exact hxy
  have hgInj : Function.Injective g :=
    affineMap_injective_of_injOn_of_interior_nonempty g hinterior hgInjOn
  have hgLinearInj : Function.Injective g.linear := g.linear_injective_iff.mpr hgInj
  have hgLinearSurj : Function.Surjective g.linear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hgLinearInj
  have hgBij : Function.Bijective g := g.linear_bijective_iff.mp
    ⟨hgLinearInj, hgLinearSurj⟩
  let e : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.ofBijective hgBij
  refine ⟨e.symm.toAffineMap, fun y hy => ?_⟩
  obtain ⟨x, hxt, hxy⟩ := hsTarget hy
  subst y
  change h.symm (h x) = e.symm (h x)
  rw [h.symm_apply_apply, hgh hxt]
  exact (e.symm_apply_apply x).symm

end PlaneComplex

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.ThinKiteMove -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

 
def axisKitePosition (lo hi : ℝ) : Fin 4 → Plane :=
  ![planePoint (-1) 0, planePoint 1 0, planePoint 0 hi, planePoint 0 lo]

@[simp] theorem axisKitePosition_zero (lo hi : ℝ) :
    axisKitePosition lo hi 0 = planePoint (-1) 0 := rfl

@[simp] theorem axisKitePosition_one (lo hi : ℝ) :
    axisKitePosition lo hi 1 = planePoint 1 0 := rfl

@[simp] theorem axisKitePosition_two (lo hi : ℝ) :
    axisKitePosition lo hi 2 = planePoint 0 hi := rfl

@[simp] theorem axisKitePosition_three (lo hi : ℝ) :
    axisKitePosition lo hi 3 = planePoint 0 lo := rfl

 
def axisKiteTriangles : Finset (Finset (Fin 4)) :=
  {{0, 2, 3}, {1, 2, 3}}

 
def axisKitePatch (lo hi : ℝ) : Set Plane :=
  convexHull ℝ (axisKitePosition lo hi '' (({0, 2, 3} : Finset (Fin 4)) : Set _)) ∪
    convexHull ℝ (axisKitePosition lo hi '' (({1, 2, 3} : Finset (Fin 4)) : Set _))

private theorem affineIndependent_finset_of_range_kite {V : Type}
    (position : V → Plane) {t : Finset V} (p : Fin 3 → V)
    (hp : AffineIndependent ℝ (position ∘ p)) (hrange : Set.range p = (t : Set V)) :
    AffineIndependent ℝ fun v : t => position v := by
  classical
  let eFun : Fin 3 → t := fun i => ⟨p i, by
    change p i ∈ (t : Set V)
    rw [← hrange]
    exact Set.mem_range_self i⟩
  have heBijective : Function.Bijective eFun := by
    constructor
    · intro i j hij
      apply hp.injective
      exact congrArg (fun v : t => position v) hij
    · rintro ⟨v, hv⟩
      have : v ∈ Set.range p := by rwa [hrange]
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, rfl⟩
  let e : Fin 3 ≃ t := Equiv.ofBijective eFun heBijective
  apply (affineIndependent_equiv e).mp
  convert hp using 1
  funext i
  rfl

theorem axisKitePosition_injective {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi) :
    Function.Injective (axisKitePosition lo hi) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [axisKitePosition, planePoint] at hij ⊢
  all_goals linarith

theorem axisKite_affineIndependent {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi)
    {t : Finset (Fin 4)} (ht : t ∈ axisKiteTriangles) :
    AffineIndependent ℝ fun v : t => axisKitePosition lo hi v := by
  simp only [axisKiteTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · apply affineIndependent_finset_of_range_kite (axisKitePosition lo hi) ![0, 2, 3]
    · have h : AffineIndependent ℝ ![axisKitePosition lo hi 0,
          axisKitePosition lo hi 2, axisKitePosition lo hi 3] := by
        apply affineIndependent_plane_triple_of_det_ne_zero
        simp only [axisKitePosition_zero, axisKitePosition_two, axisKitePosition_three,
          planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
        linarith
      convert h using 1; funext i; fin_cases i <;> rfl
    · ext v
      fin_cases v <;> simp
  · apply affineIndependent_finset_of_range_kite (axisKitePosition lo hi) ![1, 2, 3]
    · have h : AffineIndependent ℝ ![axisKitePosition lo hi 1,
          axisKitePosition lo hi 2, axisKitePosition lo hi 3] := by
        apply affineIndependent_plane_triple_of_det_ne_zero
        simp only [axisKitePosition_one, axisKitePosition_two, axisKitePosition_three,
          planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
        linarith
      convert h using 1; funext i; fin_cases i <;> rfl
    · ext v
      fin_cases v <;> simp

theorem axisKite_inter {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi) :
    convexHull ℝ (axisKitePosition lo hi '' (({0, 2, 3} : Finset (Fin 4)) : Set _)) ∩
        convexHull ℝ (axisKitePosition lo hi '' (({1, 2, 3} : Finset (Fin 4)) : Set _)) =
      convexHull ℝ (axisKitePosition lo hi ''
        ((({0, 2, 3} : Finset (Fin 4)) ∩ {1, 2, 3} : Finset (Fin 4)) : Set _)) := by
  apply convexHull_image_inter_of_affine_separation (axisKitePosition lo hi)
    (axisKitePosition_injective hlo hhi) {0, 2, 3} {1, 2, 3} (-diamondVerticalAffine)
  all_goals
    intro v hv
    fin_cases v <;> simp [axisKitePosition] at hv ⊢

 
noncomputable def axisKiteMesh (lo hi : ℝ) (hlo : lo < 0) (hhi : 0 < hi) : TriangleMesh where
  Vertex := Fin 4
  position := axisKitePosition lo hi
  position_injective := axisKitePosition_injective hlo hhi
  triangles := axisKiteTriangles
  card_triangle := by
    intro t ht
    simp only [axisKiteTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  affineIndependent_triangle := fun t ht => axisKite_affineIndependent hlo hhi ht
  triangle_inter := by
    intro s hs t ht
    simp only [axisKiteTriangles, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · simp
    · exact axisKite_inter hlo hhi
    · simpa [Set.inter_comm, Finset.inter_comm] using axisKite_inter hlo hhi
    · simp

theorem axisKiteMesh_support (lo hi : ℝ) (hlo : lo < 0) (hhi : 0 < hi) :
    (axisKiteMesh lo hi hlo hhi).toPlaneComplex.support = axisKitePatch lo hi := by
  rw [TriangleMesh.toPlaneComplex_support]
  simp only [axisKiteMesh]
  change (⋃ t ∈ axisKiteTriangles,
    convexHull ℝ (axisKitePosition lo hi '' (t : Set (Fin 4)))) = _
  ext p
  simp [axisKiteTriangles, axisKitePatch]

theorem axisKitePatch_negTwo_two : axisKitePatch (-2) 2 = diamondPatch := by
  unfold axisKitePatch diamondPatch diamondLeftRegion diamondRightRegion
  congr 1 <;> apply congrArg (convexHull ℝ) <;> ext p <;>
    simp [axisKitePosition] <;> tauto

 
noncomputable def thinKiteScale (δ : ℝ) : ℝ := (1 + 2 * δ) / 4



noncomputable def thinKiteMap (δ : ℝ) (p : Plane) : Plane :=
  planePoint (p 0) (thinKiteScale δ * p 1 + (1 - |p 0|) / 2)

 
noncomputable def thinKiteInv (δ : ℝ) (p : Plane) : Plane :=
  planePoint (p 0) ((p 1 - (1 - |p 0|) / 2) / thinKiteScale δ)

theorem thinKiteScale_pos {δ : ℝ} (hδ : 0 < δ) : 0 < thinKiteScale δ := by
  unfold thinKiteScale
  positivity

 
noncomputable def thinKiteGlobalHomeomorph (δ : ℝ) (hδ : 0 < δ) : Plane ≃ₜ Plane := by
  have hs : thinKiteScale δ ≠ 0 := (thinKiteScale_pos hδ).ne'
  have hleft : Function.LeftInverse (thinKiteInv δ) (thinKiteMap δ) := by
    intro p
    ext i
    fin_cases i
    · simp [thinKiteMap, thinKiteInv]
    · simp [thinKiteMap, thinKiteInv]
      field_simp [hs]
  have hright : Function.RightInverse (thinKiteInv δ) (thinKiteMap δ) := by
    intro p
    ext i
    fin_cases i
    · simp [thinKiteMap, thinKiteInv]
    · simp [thinKiteMap, thinKiteInv]
      field_simp [hs]
      ring
  exact
    { toEquiv := Equiv.mk (thinKiteMap δ) (thinKiteInv δ) hleft hright
      continuous_toFun := by
        unfold thinKiteMap thinKiteScale planePoint
        fun_prop
      continuous_invFun := by
        unfold thinKiteInv thinKiteScale planePoint
        fun_prop }

 
noncomputable def thinKitePatch (δ : ℝ) : Set Plane := thinKiteMap δ '' diamondPatch

 
theorem thinKitePatch_subset_leftCone {δ : ℝ} (hδ : 0 ≤ δ) {p : Plane}
    (hp : p ∈ thinKitePatch δ) :
    0 ≤ p 0 + 1 ∧ -δ * (p 0 + 1) ≤ p 1 ∧ p 1 ≤ (1 + δ) * (p 0 + 1) := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [diamondPatch_eq_inDiamond] at hq
  rcases hq with ⟨hUR, hUL, hLR, hLL⟩
  rw [diamondSlackUR_eq] at hUR
  rw [diamondSlackUL_eq] at hUL
  rw [diamondSlackLR_eq] at hLR
  rw [diamondSlackLL_eq] at hLL
  have hs : thinKiteScale δ = (1 + 2 * δ) / 4 := rfl
  constructor
  · simp only [thinKiteMap, planePoint_apply_zero]
    linarith
  · constructor
    · simp only [thinKiteMap, planePoint_apply_zero, planePoint_apply_one]
      rw [hs]
      by_cases hx : q 0 ≤ 0
      · rw [abs_of_nonpos hx]
        nlinarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        rw [abs_of_nonneg hx']
        nlinarith
    · simp only [thinKiteMap, planePoint_apply_zero, planePoint_apply_one]
      rw [hs]
      by_cases hx : q 0 ≤ 0
      · rw [abs_of_nonpos hx]
        nlinarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        rw [abs_of_nonneg hx']
        nlinarith

 
theorem thinKitePatch_subset_rightCone {δ : ℝ} (hδ : 0 ≤ δ) {p : Plane}
    (hp : p ∈ thinKitePatch δ) :
    0 ≤ 1 - p 0 ∧ -δ * (1 - p 0) ≤ p 1 ∧ p 1 ≤ (1 + δ) * (1 - p 0) := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [diamondPatch_eq_inDiamond] at hq
  rcases hq with ⟨hUR, hUL, hLR, hLL⟩
  rw [diamondSlackUR_eq] at hUR
  rw [diamondSlackUL_eq] at hUL
  rw [diamondSlackLR_eq] at hLR
  rw [diamondSlackLL_eq] at hLL
  have hs : thinKiteScale δ = (1 + 2 * δ) / 4 := rfl
  constructor
  · simp only [thinKiteMap, planePoint_apply_zero]
    linarith
  · constructor
    · simp only [thinKiteMap, planePoint_apply_zero, planePoint_apply_one]
      rw [hs]
      by_cases hx : q 0 ≤ 0
      · rw [abs_of_nonpos hx]
        nlinarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        rw [abs_of_nonneg hx']
        nlinarith
    · simp only [thinKiteMap, planePoint_apply_zero, planePoint_apply_one]
      rw [hs]
      by_cases hx : q 0 ≤ 0
      · rw [abs_of_nonpos hx]
        nlinarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        rw [abs_of_nonneg hx']
        nlinarith

 
def kiteTrianglePosition : Fin 3 → Plane :=
  ![planePoint (-1) 0, planePoint 1 0, planePoint 0 1]

theorem kiteTrianglePosition_affineIndependent :
    AffineIndependent ℝ kiteTrianglePosition := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  norm_num [kiteTrianglePosition, planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]



theorem exists_leftBase_openSegment_mem_kiteTriangle {q : Plane}
    (hq : q ≠ planePoint (-1) 0) (hx : 0 < q 0 + 1)
    (hy0 : 0 ≤ q 1) (hyx : q 1 ≤ q 0 + 1) :
    ∃ p ∈ segment ℝ (planePoint (-1) 0) q \ {planePoint (-1) 0},
      p ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
  let dx := q 0 + 1
  let dy := q 1
  let t : ℝ := 1 / (1 + dx + dy)
  have hden : 0 < 1 + dx + dy := by dsimp [dx, dy]; linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one hden]
    dsimp [dx, dy]
    linarith
  let p := AffineMap.lineMap (planePoint (-1) 0) q t
  have hpSegment : p ∈ segment ℝ (planePoint (-1) 0) q := by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ⟨ht.le, ht1.le⟩, rfl⟩
  have hpNe : p ≠ planePoint (-1) 0 := by
    intro hp
    have hinj := AffineMap.lineMap_injective ℝ hq.symm
    apply ht.ne'
    apply hinj
    dsimp [p] at hp
    simpa using hp
  let w : Fin 3 → ℝ :=
    ![1 - t * (dx + dy) / 2, t * (dx - dy) / 2, t * dy]
  have hpTriangle : p ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
    apply mem_convexHull_range_fin3_of_weights kiteTrianglePosition p w
    · intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sub_nonneg, w,
                        Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
      · have htd : t * (dx + dy) < 1 := by
          dsimp [t]
          field_simp
          nlinarith
        linarith
      · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hyx)]
      · exact mul_nonneg ht.le hy0
    · simp [w]
      ring
    · ext i
      fin_cases i <;>
        simp [w, p, kiteTrianglePosition, AffineMap.lineMap_apply_module,
          planePoint, dx, dy]
      all_goals ring
  exact ⟨p, ⟨hpSegment, by simpa using hpNe⟩, hpTriangle⟩



theorem exists_rightBase_openSegment_mem_kiteTriangle {q : Plane}
    (hq : q ≠ planePoint 1 0) (hx : 0 < 1 - q 0)
    (hy0 : 0 ≤ q 1) (hyx : q 1 ≤ 1 - q 0) :
    ∃ p ∈ segment ℝ (planePoint 1 0) q \ {planePoint 1 0},
      p ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
  let dx := 1 - q 0
  let dy := q 1
  let t : ℝ := 1 / (1 + dx + dy)
  have hden : 0 < 1 + dx + dy := by dsimp [dx, dy]; linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one hden]
    dsimp [dx, dy]
    linarith
  let p := AffineMap.lineMap (planePoint 1 0) q t
  have hpSegment : p ∈ segment ℝ (planePoint 1 0) q := by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ⟨ht.le, ht1.le⟩, rfl⟩
  have hpNe : p ≠ planePoint 1 0 := by
    intro hp
    have hinj := AffineMap.lineMap_injective ℝ hq.symm
    apply ht.ne'
    apply hinj
    dsimp [p] at hp
    simpa using hp
  let w : Fin 3 → ℝ :=
    ![t * (dx - dy) / 2, 1 - t * (dx + dy) / 2, t * dy]
  have hpTriangle : p ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
    apply mem_convexHull_range_fin3_of_weights kiteTrianglePosition p w
    · intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, w, Fin.mk_one,
                        Matrix.cons_val_one, sub_nonneg, Fin.reduceFinMk, Matrix.cons_val]
      · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hyx)]
      · have htd : t * (dx + dy) < 1 := by
          dsimp [t]
          field_simp
          nlinarith
        linarith
      · exact mul_nonneg ht.le hy0
    · simp [w]
      ring
    · ext i
      fin_cases i <;>
        simp [w, p, kiteTrianglePosition, AffineMap.lineMap_apply_module,
          planePoint, dx, dy]
      all_goals ring
  exact ⟨p, ⟨hpSegment, by simpa using hpNe⟩, hpTriangle⟩



theorem leftBase_direction_outside_kiteTriangle {q : Plane}
    (hq : q ≠ planePoint (-1) 0)
    (havoid : segment ℝ (planePoint (-1) 0) q ∩
      convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint (-1) 0}) :
    q 0 + 1 ≤ 0 ∨
      (0 < q 0 + 1 ∧ (q 1 < 0 ∨ q 0 + 1 < q 1)) := by
  by_cases hx : q 0 + 1 ≤ 0
  · exact Or.inl hx
  right
  have hxpos : 0 < q 0 + 1 := lt_of_not_ge hx
  refine ⟨hxpos, ?_⟩
  by_contra hdir
  push Not at hdir
  obtain ⟨p, hpSegment, hpTriangle⟩ :=
    exists_leftBase_openSegment_mem_kiteTriangle hq hxpos hdir.1 hdir.2
  have hpLeft := havoid ⟨hpSegment.1, hpTriangle⟩
  exact hpSegment.2 (by simpa using hpLeft)

theorem rightBase_direction_outside_kiteTriangle {q : Plane}
    (hq : q ≠ planePoint 1 0)
    (havoid : segment ℝ (planePoint 1 0) q ∩
      convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint 1 0}) :
    1 - q 0 ≤ 0 ∨
      (0 < 1 - q 0 ∧ (q 1 < 0 ∨ 1 - q 0 < q 1)) := by
  by_cases hx : 1 - q 0 ≤ 0
  · exact Or.inl hx
  right
  have hxpos : 0 < 1 - q 0 := lt_of_not_ge hx
  refine ⟨hxpos, ?_⟩
  by_contra hdir
  push Not at hdir
  obtain ⟨p, hpSegment, hpTriangle⟩ :=
    exists_rightBase_openSegment_mem_kiteTriangle hq hxpos hdir.1 hdir.2
  have hpRight := havoid ⟨hpSegment.1, hpTriangle⟩
  exact hpSegment.2 (by simpa using hpRight)



theorem exists_thinKitePatch_inter_leftSegment_eq_singleton {q : Plane}
    (hq : q ≠ planePoint (-1) 0)
    (havoid : segment ℝ (planePoint (-1) 0) q ∩
      convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint (-1) 0}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      thinKitePatch δ ∩ segment ℝ (planePoint (-1) 0) q = {planePoint (-1) 0} := by
  rcases leftBase_direction_outside_kiteTriangle hq havoid with hx | ⟨hx, hy | hy⟩
  · refine ⟨1, by norm_num, fun δ hδ _ => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpLeft : p = planePoint (-1) 0
      · simp [hpLeft]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpLeft
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_leftCone hδ.le hpPatch
      have hcoord0 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 0 + 1 = t * (q 0 + 1) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hdx0 : q 0 + 1 = 0 := by
        rw [hcoord0] at hcone
        nlinarith
      have hcoord1 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hdx0, mul_zero] at hcone
      rw [hcoord1] at hcone
      have hdy0 : q 1 = 0 := by nlinarith
      exfalso
      apply hq
      apply plane_ext
      · simp only [planePoint_apply_zero]
        linarith
      · simpa [planePoint] using hdy0
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint (-1) 0, Or.inl <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩
  · let ε := -q 1 / (q 0 + 1)
    have hε : 0 < ε := by
      dsimp [ε]
      exact div_pos (neg_pos.mpr hy) hx
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpLeft : p = planePoint (-1) 0
      · simp [hpLeft]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpLeft
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_leftCone hδ.le hpPatch
      have hcoord0 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 0 + 1 = t * (q 0 + 1) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hcoord1 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hcoord1] at hcone
      have hmargin : δ * (q 0 + 1) < -q 1 := by
        dsimp [ε] at hδε
        exact (lt_div_iff₀ hx).mp hδε
      exfalso
      nlinarith
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint (-1) 0, Or.inl <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩
  · let ε := q 1 / (q 0 + 1) - 1
    have hε : 0 < ε := by
      dsimp [ε]
      rw [sub_pos, one_lt_div hx]
      exact hy
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpLeft : p = planePoint (-1) 0
      · simp [hpLeft]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpLeft
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_leftCone hδ.le hpPatch
      have hcoord0 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 0 + 1 = t * (q 0 + 1) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hcoord1 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hcoord1] at hcone
      have hmargin : (1 + δ) * (q 0 + 1) < q 1 := by
        dsimp [ε] at hδε
        rw [lt_sub_iff_add_lt] at hδε
        have := (lt_div_iff₀ hx).mp hδε
        nlinarith
      exfalso
      nlinarith
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint (-1) 0, Or.inl <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩



theorem exists_thinKitePatch_inter_rightSegment_eq_singleton {q : Plane}
    (hq : q ≠ planePoint 1 0)
    (havoid : segment ℝ (planePoint 1 0) q ∩
      convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint 1 0}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      thinKitePatch δ ∩ segment ℝ (planePoint 1 0) q = {planePoint 1 0} := by
  rcases rightBase_direction_outside_kiteTriangle hq havoid with hx | ⟨hx, hy | hy⟩
  · refine ⟨1, by norm_num, fun δ hδ _ => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpRight : p = planePoint 1 0
      · simp [hpRight]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpRight
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_rightCone hδ.le hpPatch
      have hcoord0 :
          1 - (AffineMap.lineMap (planePoint 1 0) q t) 0 = t * (1 - q 0) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hdx0 : 1 - q 0 = 0 := by
        rw [hcoord0] at hcone
        nlinarith
      have hcoord1 :
          (AffineMap.lineMap (planePoint 1 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hdx0, mul_zero] at hcone
      rw [hcoord1] at hcone
      have hdy0 : q 1 = 0 := by nlinarith
      exfalso
      apply hq
      apply plane_ext
      · simp only [planePoint_apply_zero]
        linarith
      · simpa [planePoint] using hdy0
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint 1 0, Or.inr <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩
  · let ε := -q 1 / (1 - q 0)
    have hε : 0 < ε := by
      dsimp [ε]
      exact div_pos (neg_pos.mpr hy) hx
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpRight : p = planePoint 1 0
      · simp [hpRight]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpRight
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_rightCone hδ.le hpPatch
      have hcoord0 :
          1 - (AffineMap.lineMap (planePoint 1 0) q t) 0 = t * (1 - q 0) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hcoord1 :
          (AffineMap.lineMap (planePoint 1 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hcoord1] at hcone
      have hmargin : δ * (1 - q 0) < -q 1 := by
        dsimp [ε] at hδε
        exact (lt_div_iff₀ hx).mp hδε
      exfalso
      nlinarith
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint 1 0, Or.inr <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩
  · let ε := q 1 / (1 - q 0) - 1
    have hε : 0 < ε := by
      dsimp [ε]
      rw [sub_pos, one_lt_div hx]
      exact hy
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpRight : p = planePoint 1 0
      · simp [hpRight]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpRight
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_rightCone hδ.le hpPatch
      have hcoord0 :
          1 - (AffineMap.lineMap (planePoint 1 0) q t) 0 = t * (1 - q 0) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hcoord1 :
          (AffineMap.lineMap (planePoint 1 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hcoord1] at hcone
      have hmargin : (1 + δ) * (1 - q 0) < q 1 := by
        dsimp [ε] at hδε
        rw [lt_sub_iff_add_lt] at hδε
        have := (lt_div_iff₀ hx).mp hδε
        nlinarith
      exfalso
      nlinarith
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint 1 0, Or.inr <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩

theorem thinKiteMap_zero_mem_triangle {q : Plane} (hq : q ∈ diamondPatch) :
    thinKiteMap 0 q ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
  rw [diamondPatch_eq_inDiamond] at hq
  rcases hq with ⟨hUR, hUL, hLR, hLL⟩
  rw [diamondSlackUR_eq] at hUR
  rw [diamondSlackUL_eq] at hUL
  rw [diamondSlackLR_eq] at hLR
  rw [diamondSlackLL_eq] at hLL
  let r := thinKiteMap 0 q
  let w : Fin 3 → ℝ := ![(1 - r 1 - r 0) / 2, (1 - r 1 + r 0) / 2, r 1]
  apply mem_convexHull_range_fin3_of_weights kiteTrianglePosition r w
  · intro i
    fin_cases i <;> simp [w]
    all_goals
      by_cases hx : q 0 ≤ 0
      · simp [r, thinKiteMap, thinKiteScale, planePoint, abs_of_nonpos hx]
        linarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        simp [r, thinKiteMap, thinKiteScale, planePoint, abs_of_nonneg hx']
        linarith
  · simp [w]
    ring
  · ext i
    fin_cases i <;> simp [w, r, kiteTrianglePosition, thinKiteMap, planePoint]
    all_goals ring



theorem exists_thinKitePatch_subset_open_normalized (U : Set Plane) (hU : IsOpen U)
    (htriangle : convexHull ℝ (Set.range kiteTrianglePosition) ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → thinKitePatch δ ⊆ U := by
  have hcompact : IsCompact diamondPatch := by
    rw [← diamondFanMesh_support 0 (by norm_num) (by norm_num)]
    exact (diamondFanMesh 0 (by norm_num) (by norm_num)).toPlaneComplex.isCompact_support
  have hcontinuous : Continuous fun z : ℝ × Plane => thinKiteMap z.1 z.2 := by
    unfold thinKiteMap thinKiteScale planePoint
    fun_prop
  have heventually : ∀ᶠ δ in nhds (0 : ℝ), ∀ q ∈ diamondPatch, thinKiteMap δ q ∈ U := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro q hq
    apply hcontinuous.continuousAt.eventually
    exact hU.mem_nhds (htriangle (thinKiteMap_zero_mem_triangle hq))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp heventually
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδball : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [δ]
    rw [abs_of_nonneg (by positivity)]
    linarith
  refine ⟨δ, hδ, fun η _ hη p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hp
  have hηball : η ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos]
    · dsimp [δ] at hη
      linarith
    · assumption
  exact hball hηball q hq



theorem exists_thinKitePatch_inter_segment_subset_baseEndpoints {a b : Plane}
    (hab : a ≠ b)
    (hinter : segment ℝ a b ∩ convexHull ℝ (Set.range kiteTrianglePosition) ⊆
      {planePoint (-1) 0, planePoint 1 0})
    (hleftEndpoint : planePoint (-1) 0 ∈ segment ℝ a b →
      a = planePoint (-1) 0 ∨ b = planePoint (-1) 0)
    (hrightEndpoint : planePoint 1 0 ∈ segment ℝ a b →
      a = planePoint 1 0 ∨ b = planePoint 1 0)
    (hnotBoth : ¬(planePoint (-1) 0 ∈ segment ℝ a b ∧
      planePoint 1 0 ∈ segment ℝ a b)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      thinKitePatch δ ∩ segment ℝ a b ⊆
        {planePoint (-1) 0, planePoint 1 0} := by
  by_cases hleft : planePoint (-1) 0 ∈ segment ℝ a b
  · have hright : planePoint 1 0 ∉ segment ℝ a b :=
      fun h => hnotBoth ⟨hleft, h⟩
    have havoid : segment ℝ a b ∩ convexHull ℝ (Set.range kiteTrianglePosition) ⊆
        {planePoint (-1) 0} := by
      intro p hp
      have hpSegment := hp.1
      rcases hinter hp with hp | hp
      · simpa using hp
      · exact False.elim (hright (hp ▸ hpSegment))
    rcases hleftEndpoint hleft with ha | hb
    · subst a
      obtain ⟨ε, hε, hεavoid⟩ :=
        exists_thinKitePatch_inter_leftSegment_eq_singleton hab.symm havoid
      refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
      rw [hεavoid δ hδ hδε]
      simp
    · subst b
      have havoid' : segment ℝ (planePoint (-1) 0) a ∩
          convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint (-1) 0} := by
        rwa [segment_symm ℝ (planePoint (-1) 0) a]
      obtain ⟨ε, hε, hεavoid⟩ :=
        exists_thinKitePatch_inter_leftSegment_eq_singleton hab havoid'
      refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
      rw [segment_symm ℝ a (planePoint (-1) 0), hεavoid δ hδ hδε]
      simp
  · by_cases hright : planePoint 1 0 ∈ segment ℝ a b
    · have havoid : segment ℝ a b ∩
          convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint 1 0} := by
        intro p hp
        have hpSegment := hp.1
        rcases hinter hp with hp | hp
        · exact False.elim (hleft (hp ▸ hpSegment))
        · simpa using hp
      rcases hrightEndpoint hright with ha | hb
      · subst a
        obtain ⟨ε, hε, hεavoid⟩ :=
          exists_thinKitePatch_inter_rightSegment_eq_singleton hab.symm havoid
        refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
        rw [hεavoid δ hδ hδε]
        simp
      · subst b
        have havoid' : segment ℝ (planePoint 1 0) a ∩
            convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint 1 0} := by
          rwa [segment_symm ℝ (planePoint 1 0) a]
        obtain ⟨ε, hε, hεavoid⟩ :=
          exists_thinKitePatch_inter_rightSegment_eq_singleton hab havoid'
        refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
        rw [segment_symm ℝ a (planePoint 1 0), hεavoid δ hδ hδε]
        simp
    · have hdisjoint : Disjoint (segment ℝ a b)
          (convexHull ℝ (Set.range kiteTrianglePosition)) := by
        rw [Set.disjoint_left]
        intro p hpSegment hpTriangle
        rcases hinter ⟨hpSegment, hpTriangle⟩ with hp | hp
        · exact hleft (hp ▸ hpSegment)
        · exact hright (hp ▸ hpSegment)
      have hclosed : IsClosed (segment ℝ a b) := by
        rw [← convexHull_pair]
        exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed
      obtain ⟨ε, hε, hpatch⟩ := exists_thinKitePatch_subset_open_normalized
        (segment ℝ a b)ᶜ
        hclosed.isOpen_compl (by
          intro p hpTriangle hpSegment
          exact Set.disjoint_left.mp hdisjoint hpSegment hpTriangle)
      refine ⟨ε, hε, fun δ hδ hδε p hp => ?_⟩
      have hpCompl : p ∈ (segment ℝ a b)ᶜ := by
        exact hpatch δ hδ hδε hp.1
      exact False.elim (hpCompl hp.2)


noncomputable def thinKiteSource (δ : ℝ) : ℝ := -2 / (1 + 2 * δ)

 
noncomputable def thinKiteTarget (δ : ℝ) : ℝ := 2 / (1 + 2 * δ)

theorem thinKiteSource_lower {δ : ℝ} (hδ : 0 < δ) : -2 < thinKiteSource δ := by
  have hd : 0 < 1 + 2 * δ := by positivity
  rw [thinKiteSource, lt_div_iff₀ hd]
  nlinarith

theorem thinKiteSource_upper {δ : ℝ} (hδ : 0 < δ) : thinKiteSource δ < 2 := by
  have hd : 0 < 1 + 2 * δ := by positivity
  rw [thinKiteSource, div_lt_iff₀ hd]
  nlinarith

theorem thinKiteTarget_lower {δ : ℝ} (hδ : 0 < δ) : -2 < thinKiteTarget δ := by
  have hd : 0 < 1 + 2 * δ := by positivity
  rw [thinKiteTarget, lt_div_iff₀ hd]
  nlinarith

theorem thinKiteTarget_upper {δ : ℝ} (hδ : 0 < δ) : thinKiteTarget δ < 2 := by
  have hd : 0 < 1 + 2 * δ := by positivity
  rw [thinKiteTarget, div_lt_iff₀ hd]
  nlinarith

private noncomputable def diamondFanSpokeWeights (i : Fin 5) (c : ℝ) : Fin 5 → ℝ :=
  fun v => if v = i then 1 - c else if v = 4 then c else 0

private noncomputable def diamondFanLeftSpokeRealization (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    GeometricRealization (Fin 5) (diamondFanMesh a ha0 ha1).toPlaneComplex.cells := by
  let x := diamondFanSpokeWeights 0 c
  refine ⟨x, ?_, {0, 4, 2}, ?_, ?_⟩
  · constructor
    · intro v
      fin_cases v <;> simp [x, diamondFanSpokeWeights] <;> linarith [hc.1, hc.2]
    · simp [x, diamondFanSpokeWeights, Fin.sum_univ_succ]
  · simp [PlaneComplex.cells, TriangleMesh.toPlaneComplex, TriangleMesh.faces,
      diamondFanMesh, diamondFanTriangles]
  · intro v hv
    fin_cases v <;> simp [x, diamondFanSpokeWeights] at hv ⊢

private theorem diamondFanLeftSpokeRealization_baryEval (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval
        (diamondFanLeftSpokeRealization a ha0 ha1 c hc).1 =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c := by
  change (∑ v : Fin 5, diamondFanSpokeWeights 0 c v • diamondFanPosition a v) = _
  ext i
  fin_cases i <;>
    simp [diamondFanSpokeWeights, diamondFanPosition, AffineMap.lineMap_apply_module,
      Fin.sum_univ_succ, planePoint]

private noncomputable def diamondFanLeftSpokePoint (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.support :=
  (diamondFanMesh a ha0 ha1).toPlaneComplex.realizationHomeomorph
    (diamondFanMesh a ha0 ha1).toPlaneComplex_isPure2
    (diamondFanLeftSpokeRealization a ha0 ha1 c hc)

private theorem diamondFanLeftSpokePoint_val (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanLeftSpokePoint a ha0 ha1 c hc : Plane) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c :=
  diamondFanLeftSpokeRealization_baryEval a ha0 ha1 c hc

private theorem diamondFanAmbientHomeomorph_leftSpoke (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    diamondFanAmbientHomeomorph a b ha0 ha1 hb0 hb1
        (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 b) c := by
  have hmem : AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c ∈
      (diamondFanMesh a ha0 ha1).toPlaneComplex.support := by
    rw [← diamondFanLeftSpokePoint_val a ha0 ha1 c hc]
    exact (diamondFanLeftSpokePoint a ha0 ha1 c hc).property
  erw [diamondFanAmbientHomeomorph, TriangleMesh.ambientRepositionHomeomorph,
    extendHomeomorphByIdentity_apply_mem _ _ _ hmem]
  change (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1
    ⟨AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c, hmem⟩ : Plane) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 b) c
  rw [diamondFanPatchHomeomorph_apply_val]
  have hz :
      (⟨AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c, hmem⟩ :
        (diamondFanMesh a ha0 ha1).toPlaneComplex.support) =
        diamondFanLeftSpokePoint a ha0 ha1 c hc := by
    apply Subtype.ext
    exact (diamondFanLeftSpokePoint_val a ha0 ha1 c hc).symm
  rw [hz]
  exact ((diamondFanMesh a ha0 ha1).coe_repositionHomeomorph_apply_realization
    (diamondFanPosition b) (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter
    (diamondFanLeftSpokeRealization a ha0 ha1 c hc)).trans
      (diamondFanLeftSpokeRealization_baryEval b hb0 hb1 c hc)

private noncomputable def diamondFanRightSpokeRealization (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    GeometricRealization (Fin 5) (diamondFanMesh a ha0 ha1).toPlaneComplex.cells := by
  let x := diamondFanSpokeWeights 1 c
  refine ⟨x, ?_, {1, 2, 4}, ?_, ?_⟩
  · constructor
    · intro v
      fin_cases v <;> simp [x, diamondFanSpokeWeights] <;> linarith [hc.1, hc.2]
    · simp [x, diamondFanSpokeWeights, Fin.sum_univ_succ]
  · simp [PlaneComplex.cells, TriangleMesh.toPlaneComplex, TriangleMesh.faces,
      diamondFanMesh, diamondFanTriangles]
  · intro v hv
    fin_cases v <;> simp [x, diamondFanSpokeWeights] at hv ⊢

private theorem diamondFanRightSpokeRealization_baryEval (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval
        (diamondFanRightSpokeRealization a ha0 ha1 c hc).1 =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c := by
  change (∑ v : Fin 5, diamondFanSpokeWeights 1 c v • diamondFanPosition a v) = _
  ext i
  fin_cases i <;>
    simp [diamondFanSpokeWeights, diamondFanPosition, AffineMap.lineMap_apply_module,
      Fin.sum_univ_succ, planePoint]

private noncomputable def diamondFanRightSpokePoint (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.support :=
  (diamondFanMesh a ha0 ha1).toPlaneComplex.realizationHomeomorph
    (diamondFanMesh a ha0 ha1).toPlaneComplex_isPure2
    (diamondFanRightSpokeRealization a ha0 ha1 c hc)

private theorem diamondFanRightSpokePoint_val (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanRightSpokePoint a ha0 ha1 c hc : Plane) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c :=
  diamondFanRightSpokeRealization_baryEval a ha0 ha1 c hc

private theorem diamondFanAmbientHomeomorph_rightSpoke (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    diamondFanAmbientHomeomorph a b ha0 ha1 hb0 hb1
        (AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 b) c := by
  have hmem : AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c ∈
      (diamondFanMesh a ha0 ha1).toPlaneComplex.support := by
    rw [← diamondFanRightSpokePoint_val a ha0 ha1 c hc]
    exact (diamondFanRightSpokePoint a ha0 ha1 c hc).property
  erw [diamondFanAmbientHomeomorph, TriangleMesh.ambientRepositionHomeomorph,
    extendHomeomorphByIdentity_apply_mem _ _ _ hmem]
  change (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1
    ⟨AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c, hmem⟩ : Plane) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 b) c
  rw [diamondFanPatchHomeomorph_apply_val]
  have hz :
      (⟨AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c, hmem⟩ :
        (diamondFanMesh a ha0 ha1).toPlaneComplex.support) =
        diamondFanRightSpokePoint a ha0 ha1 c hc := by
    apply Subtype.ext
    exact (diamondFanRightSpokePoint_val a ha0 ha1 c hc).symm
  rw [hz]
  exact ((diamondFanMesh a ha0 ha1).coe_repositionHomeomorph_apply_realization
    (diamondFanPosition b) (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter
    (diamondFanRightSpokeRealization a ha0 ha1 c hc)).trans
      (diamondFanRightSpokeRealization_baryEval b hb0 hb1 c hc)

@[simp] theorem thinKiteMap_source (δ : ℝ) (hδ : 0 < δ) :
    thinKiteMap δ (planePoint 0 (thinKiteSource δ)) = planePoint 0 0 := by
  ext i
  fin_cases i
  · simp [thinKiteMap]
  · simp only [thinKiteMap, thinKiteSource, Fin.isValue, planePoint_apply_zero, thinKiteScale,
      planePoint_apply_one, abs_zero, sub_zero, one_div, Fin.mk_one]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

@[simp] theorem thinKiteMap_target (δ : ℝ) (hδ : 0 < δ) :
    thinKiteMap δ (planePoint 0 (thinKiteTarget δ)) = planePoint 0 1 := by
  ext i
  fin_cases i
  · simp [thinKiteMap]
  · simp only [thinKiteMap, thinKiteTarget, Fin.isValue, planePoint_apply_zero, thinKiteScale,
      planePoint_apply_one, abs_zero, sub_zero, one_div, Fin.mk_one]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring


noncomputable def thinKiteAmbientHomeomorph (δ : ℝ) (hδ : 0 < δ) : Plane ≃ₜ Plane :=
  (thinKiteGlobalHomeomorph δ hδ).symm.trans
    ((diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
      (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
      (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)).trans
        (thinKiteGlobalHomeomorph δ hδ))

private theorem thinKiteInv_leftSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteInv δ (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 0) c) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 (thinKiteSource δ)) c := by
  have habs : |c - 1| = 1 - c := by
    rw [abs_of_nonpos]
    · ring
    · linarith [hc.2]
  ext i
  fin_cases i
  · simp [thinKiteInv, AffineMap.lineMap_apply_module, planePoint]
  · simp only [thinKiteInv, planePoint, AffineMap.lineMap_apply_module, Fin.isValue,
      PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_neg,
      mul_one, neg_sub, mul_zero, add_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, habs, sub_sub_cancel, zero_sub, thinKiteScale,
      Fin.mk_one, thinKiteSource, zero_add]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

private theorem thinKiteInv_rightSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteInv δ (AffineMap.lineMap (planePoint 1 0) (planePoint 0 0) c) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 (thinKiteSource δ)) c := by
  have habs : |1 - c| = 1 - c := abs_of_nonneg (by linarith [hc.2])
  ext i
  fin_cases i
  · simp [thinKiteInv, AffineMap.lineMap_apply_module, planePoint]
  · simp only [thinKiteInv, planePoint, AffineMap.lineMap_apply_module, Fin.isValue,
      PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
      mul_zero, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, habs,
      sub_sub_cancel, zero_sub, thinKiteScale, Fin.mk_one, thinKiteSource, zero_add]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

private theorem thinKiteMap_leftTargetSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteMap δ
        (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 (thinKiteTarget δ)) c) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 1) c := by
  have habs : |c - 1| = 1 - c := by
    rw [abs_of_nonpos]
    · ring
    · linarith [hc.2]
  ext i
  fin_cases i
  · simp [thinKiteMap, AffineMap.lineMap_apply_module, planePoint]
  · simp only [thinKiteMap, planePoint, thinKiteTarget,
      AffineMap.lineMap_apply_module, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_neg, mul_one, neg_sub, mul_zero,
      add_zero, thinKiteScale, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_add, habs, sub_sub_cancel, Fin.mk_one]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

private theorem thinKiteMap_rightTargetSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteMap δ
        (AffineMap.lineMap (planePoint 1 0) (planePoint 0 (thinKiteTarget δ)) c) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 1) c := by
  have habs : |1 - c| = 1 - c := abs_of_nonneg (by linarith [hc.2])
  ext i
  fin_cases i
  · simp [thinKiteMap, AffineMap.lineMap_apply_module, planePoint]
  · simp only [thinKiteMap, planePoint, thinKiteTarget,
      AffineMap.lineMap_apply_module, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one, mul_zero, add_zero, thinKiteScale,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, habs, sub_sub_cancel,
      Fin.mk_one]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

theorem thinKiteAmbientHomeomorph_leftSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteAmbientHomeomorph δ hδ
        (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 0) c) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 1) c := by
  rw [thinKiteAmbientHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply]
  change thinKiteMap δ
      (diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
        (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
        (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
        (thinKiteInv δ
          (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 0) c))) = _
  rw [thinKiteInv_leftSpoke δ hδ c hc,
    diamondFanAmbientHomeomorph_leftSpoke, thinKiteMap_leftTargetSpoke δ hδ c hc]
  exact hc

theorem thinKiteAmbientHomeomorph_rightSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteAmbientHomeomorph δ hδ
        (AffineMap.lineMap (planePoint 1 0) (planePoint 0 0) c) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 1) c := by
  rw [thinKiteAmbientHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply]
  change thinKiteMap δ
      (diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
        (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
        (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
        (thinKiteInv δ
          (AffineMap.lineMap (planePoint 1 0) (planePoint 0 0) c))) = _
  rw [thinKiteInv_rightSpoke δ hδ c hc,
    diamondFanAmbientHomeomorph_rightSpoke, thinKiteMap_rightTargetSpoke δ hδ c hc]
  exact hc

theorem thinKiteAmbientHomeomorph_image_leftSpoke (δ : ℝ) (hδ : 0 < δ) :
    thinKiteAmbientHomeomorph δ hδ ''
        segment ℝ (planePoint (-1) 0) (planePoint 0 0) =
      segment ℝ (planePoint (-1) 0) (planePoint 0 1) := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext p
  constructor
  · rintro ⟨-, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, (thinKiteAmbientHomeomorph_leftSpoke δ hδ c hc).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 0) c,
      ⟨c, hc, rfl⟩, thinKiteAmbientHomeomorph_leftSpoke δ hδ c hc⟩

theorem thinKiteAmbientHomeomorph_image_rightSpoke (δ : ℝ) (hδ : 0 < δ) :
    thinKiteAmbientHomeomorph δ hδ ''
        segment ℝ (planePoint 1 0) (planePoint 0 0) =
      segment ℝ (planePoint 1 0) (planePoint 0 1) := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext p
  constructor
  · rintro ⟨-, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, (thinKiteAmbientHomeomorph_rightSpoke δ hδ c hc).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨AffineMap.lineMap (planePoint 1 0) (planePoint 0 0) c,
      ⟨c, hc, rfl⟩, thinKiteAmbientHomeomorph_rightSpoke δ hδ c hc⟩

 
theorem thinKiteAmbientHomeomorph_image_segment_of_endpoints_mem_leftSpoke
    (δ : ℝ) (hδ : 0 < δ) {a b : Plane}
    (ha : a ∈ segment ℝ (planePoint (-1) 0) (planePoint 0 0))
    (hb : b ∈ segment ℝ (planePoint (-1) 0) (planePoint 0 0)) :
    thinKiteAmbientHomeomorph δ hδ '' segment ℝ a b =
      segment ℝ (thinKiteAmbientHomeomorph δ hδ a)
        (thinKiteAmbientHomeomorph δ hδ b) := by
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨r, hr, rfl⟩ := hb
  let L := planePoint (-1) 0
  let C := planePoint 0 0
  let A := planePoint 0 1
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      thinKiteAmbientHomeomorph δ hδ
          (AffineMap.lineMap (AffineMap.lineMap L C s)
            (AffineMap.lineMap L C r) t) =
        AffineMap.lineMap
          (thinKiteAmbientHomeomorph δ hδ (AffineMap.lineMap L C s))
          (thinKiteAmbientHomeomorph δ hδ (AffineMap.lineMap L C r)) t := by
    have hsr : (1 - t) * s + t * r ∈ Set.Icc (0 : ℝ) 1 := by
      have hmem := (convex_Icc (0 : ℝ) 1).segment_subset hs hr
        (lineMap_mem_segment ℝ s r ht)
      simpa [AffineMap.lineMap_apply_module] using hmem
    rw [show AffineMap.lineMap (AffineMap.lineMap L C s)
          (AffineMap.lineMap L C r) t =
        AffineMap.lineMap L C ((1 - t) * s + t * r) by
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> ring]
    rw [thinKiteAmbientHomeomorph_leftSpoke δ hδ _ hsr,
      thinKiteAmbientHomeomorph_leftSpoke δ hδ s hs,
      thinKiteAmbientHomeomorph_leftSpoke δ hδ r hr]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module] ; ring
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simpa [L, C] using (hline t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨AffineMap.lineMap (AffineMap.lineMap L C s)
      (AffineMap.lineMap L C r) t, ⟨t, ht, rfl⟩,
        by simpa [L, C] using hline t ht⟩

 
theorem thinKiteAmbientHomeomorph_image_segment_of_endpoints_mem_rightSpoke
    (δ : ℝ) (hδ : 0 < δ) {a b : Plane}
    (ha : a ∈ segment ℝ (planePoint 0 0) (planePoint 1 0))
    (hb : b ∈ segment ℝ (planePoint 0 0) (planePoint 1 0)) :
    thinKiteAmbientHomeomorph δ hδ '' segment ℝ a b =
      segment ℝ (thinKiteAmbientHomeomorph δ hδ a)
        (thinKiteAmbientHomeomorph δ hδ b) := by
  rw [segment_symm] at ha hb
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨r, hr, rfl⟩ := hb
  let R := planePoint 1 0
  let C := planePoint 0 0
  let A := planePoint 0 1
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      thinKiteAmbientHomeomorph δ hδ
          (AffineMap.lineMap (AffineMap.lineMap R C s)
            (AffineMap.lineMap R C r) t) =
        AffineMap.lineMap
          (thinKiteAmbientHomeomorph δ hδ (AffineMap.lineMap R C s))
          (thinKiteAmbientHomeomorph δ hδ (AffineMap.lineMap R C r)) t := by
    have hsr : (1 - t) * s + t * r ∈ Set.Icc (0 : ℝ) 1 := by
      have hmem := (convex_Icc (0 : ℝ) 1).segment_subset hs hr
        (lineMap_mem_segment ℝ s r ht)
      simpa [AffineMap.lineMap_apply_module] using hmem
    rw [show AffineMap.lineMap (AffineMap.lineMap R C s)
          (AffineMap.lineMap R C r) t =
        AffineMap.lineMap R C ((1 - t) * s + t * r) by
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> ring]
    rw [thinKiteAmbientHomeomorph_rightSpoke δ hδ _ hsr,
      thinKiteAmbientHomeomorph_rightSpoke δ hδ s hs,
      thinKiteAmbientHomeomorph_rightSpoke δ hδ r hr]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module] ; ring
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simpa [R, C] using (hline t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨AffineMap.lineMap (AffineMap.lineMap R C s)
      (AffineMap.lineMap R C r) t, ⟨t, ht, rfl⟩,
        by simpa [R, C] using hline t ht⟩

theorem baseSegment_eq_spokes :
    segment ℝ (planePoint (-1) 0) (planePoint 1 0) =
      segment ℝ (planePoint (-1) 0) (planePoint 0 0) ∪
        segment ℝ (planePoint 1 0) (planePoint 0 0) := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨c, hc, rfl⟩ := hp
    by_cases hhalf : c ≤ (1 : ℝ) / 2
    · left
      rw [segment_eq_image_lineMap]
      refine ⟨2 * c, ⟨by linarith [hc.1], by linarith⟩, ?_⟩
      ext i
      fin_cases i <;>
        simp [AffineMap.lineMap_apply_module, planePoint]; ring
    · right
      rw [segment_eq_image_lineMap]
      refine ⟨2 - 2 * c, ⟨by linarith [hc.2], by linarith⟩, ?_⟩
      ext i
      fin_cases i <;>
        simp [AffineMap.lineMap_apply_module, planePoint]; ring
  · have hcenter : planePoint 0 0 ∈
        segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
      rw [show planePoint 0 0 = AffineMap.lineMap
          (planePoint (-1) 0) (planePoint 1 0) ((1 : ℝ) / 2) by
        ext i
        fin_cases i <;>
          simp [AffineMap.lineMap_apply_module, planePoint]; ring]
      exact lineMap_mem_segment ℝ _ _ (by constructor <;> norm_num)
    apply Set.union_subset
    · exact (convex_segment (𝕜 := ℝ) (planePoint (-1) 0) (planePoint 1 0)).segment_subset
        (left_mem_segment ℝ _ _) hcenter
    · exact (convex_segment (𝕜 := ℝ) (planePoint (-1) 0) (planePoint 1 0)).segment_subset
        (right_mem_segment ℝ _ _) hcenter

theorem thinKiteAmbientHomeomorph_image_baseSegment (δ : ℝ) (hδ : 0 < δ) :
    thinKiteAmbientHomeomorph δ hδ ''
        segment ℝ (planePoint (-1) 0) (planePoint 1 0) =
      segment ℝ (planePoint (-1) 0) (planePoint 0 1) ∪
        segment ℝ (planePoint 1 0) (planePoint 0 1) := by
  rw [baseSegment_eq_spokes, Set.image_union,
    thinKiteAmbientHomeomorph_image_leftSpoke,
    thinKiteAmbientHomeomorph_image_rightSpoke]


theorem thinKiteAmbientHomeomorph_eqOn_compl (δ : ℝ) (hδ : 0 < δ) :
    Set.EqOn (thinKiteAmbientHomeomorph δ hδ) id (thinKitePatch δ)ᶜ := by
  intro p hp
  have hpre : (thinKiteGlobalHomeomorph δ hδ).symm p ∉ diamondPatch := by
    intro hmem
    apply hp
    rw [thinKitePatch]
    refine ⟨(thinKiteGlobalHomeomorph δ hδ).symm p, hmem, ?_⟩
    simpa [thinKiteGlobalHomeomorph] using
      (thinKiteGlobalHomeomorph δ hδ).apply_symm_apply p
  rw [thinKiteAmbientHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply]
  rw [diamondFanAmbientHomeomorph_eqOn_compl _ _ _ _ _ _ hpre]
  simp

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.FreeTriangleMove -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

 
noncomputable def affineEquivHomeomorph (e : Plane ≃ᵃ[ℝ] Plane) : Plane ≃ₜ Plane where
  toEquiv := e.toEquiv
  continuous_toFun := e.toAffineMap.continuous_of_finiteDimensional
  continuous_invFun := e.symm.toAffineMap.continuous_of_finiteDimensional

@[simp] theorem affineEquivHomeomorph_apply (e : Plane ≃ᵃ[ℝ] Plane) (p : Plane) :
    affineEquivHomeomorph e p = e p := rfl

@[simp] theorem affineEquivHomeomorph_symm_apply (e : Plane ≃ᵃ[ℝ] Plane) (p : Plane) :
    (affineEquivHomeomorph e).symm p = e.symm p := rfl

theorem affineEquivHomeomorph_image_segment (e : Plane ≃ᵃ[ℝ] Plane) (a b : Plane) :
    affineEquivHomeomorph e '' segment ℝ a b = segment ℝ (e a) (e b) := by
  exact image_segment ℝ e.toAffineMap a b

 
noncomputable def transportedThinKiteHomeomorph (e : Plane ≃ᵃ[ℝ] Plane)
    (δ : ℝ) (hδ : 0 < δ) : Plane ≃ₜ Plane :=
  (affineEquivHomeomorph e).symm.trans
    ((thinKiteAmbientHomeomorph δ hδ).trans (affineEquivHomeomorph e))

 
def transportedThinKitePatch (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) : Set Plane :=
  e '' thinKitePatch δ

theorem transportedThinKiteHomeomorph_eqOn_compl (e : Plane ≃ᵃ[ℝ] Plane)
    (δ : ℝ) (hδ : 0 < δ) :
    Set.EqOn (transportedThinKiteHomeomorph e δ hδ) id
      (transportedThinKitePatch e δ)ᶜ := by
  intro p hp
  have hpre : e.symm p ∉ thinKitePatch δ := by
    intro hmem
    apply hp
    exact ⟨e.symm p, hmem, by simp⟩
  rw [transportedThinKiteHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    affineEquivHomeomorph_symm_apply,
    thinKiteAmbientHomeomorph_eqOn_compl δ hδ hpre]
  simp

theorem transportedThinKiteHomeomorph_image_baseSegment (e : Plane ≃ᵃ[ℝ] Plane)
    (δ : ℝ) (hδ : 0 < δ) :
    transportedThinKiteHomeomorph e δ hδ ''
        segment ℝ (e (planePoint (-1) 0)) (e (planePoint 1 0)) =
      segment ℝ (e (planePoint (-1) 0)) (e (planePoint 0 1)) ∪
        segment ℝ (e (planePoint 1 0)) (e (planePoint 0 1)) := by
  have hsegment (a b : Plane) :
      segment ℝ (e a) (e b) = e '' segment ℝ a b := by
    exact (image_segment ℝ e.toAffineMap a b).symm
  rw [hsegment, hsegment, hsegment, ← Set.image_union,
    ← thinKiteAmbientHomeomorph_image_baseSegment δ hδ]
  ext p
  simp [transportedThinKiteHomeomorph, Set.mem_image]


theorem exists_eventually_transportedThinKitePatch_subset_open
    (e : Plane ≃ᵃ[ℝ] Plane) (U : Set Plane) (hU : IsOpen U)
    (htriangle : e '' convexHull ℝ (Set.range kiteTrianglePosition) ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      transportedThinKitePatch e δ ⊆ U := by
  have hopen : IsOpen (e ⁻¹' U) := hU.preimage e.toAffineMap.continuous_of_finiteDimensional
  have hpre : convexHull ℝ (Set.range kiteTrianglePosition) ⊆ e ⁻¹' U := by
    intro p hp
    exact htriangle ⟨p, hp, rfl⟩
  obtain ⟨ε, hε, hpatch⟩ :=
    exists_thinKitePatch_subset_open_normalized (e ⁻¹' U) hopen hpre
  refine ⟨ε, hε, fun δ hδ hδε p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hp
  exact hpatch δ hδ hδε hq

namespace TriangleMesh

variable (M : TriangleMesh)

 
noncomputable def freeTriangleOrder (T : M.Triangle) (k : Fin 3) : Fin 3 → Plane :=
  fun i => M.position (M.orderedVertex T ((Equiv.swap 2 k) i))

theorem freeTriangleOrder_affineIndependent (T : M.Triangle) (k : Fin 3) :
    AffineIndependent ℝ (M.freeTriangleOrder T k) := by
  exact (M.orderedVertex_affineIndependent T).comp_embedding (Equiv.swap 2 k).toEmbedding

theorem range_freeTriangleOrder (T : M.Triangle) (k : Fin 3) :
    Set.range (M.freeTriangleOrder T k) = M.position '' (T.1 : Set M.Vertex) := by
  change Set.range ((M.position ∘ M.orderedVertex T) ∘ Equiv.swap 2 k) = _
  rw [EquivLike.range_comp]
  rw [Set.range_comp, M.range_orderedVertex T]

theorem triangle_eq_orderedVertices (T : M.Triangle) :
    T.1 = {M.orderedVertex T 0, M.orderedVertex T 1, M.orderedVertex T 2} := by
  ext v
  constructor
  · intro hv
    have hvRange : v ∈ Set.range (M.orderedVertex T) := by
      rw [M.range_orderedVertex T]
      exact hv
    obtain ⟨i, rfl⟩ := hvRange
    fin_cases i <;> simp
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact M.orderedVertex_mem T 0
    · exact M.orderedVertex_mem T 1
    · exact M.orderedVertex_mem T 2

theorem triangleEdges_eq_orderedEdges (T : M.Triangle) :
    M.triangleEdges T.1 =
      {{M.orderedVertex T 0, M.orderedVertex T 1},
        {M.orderedVertex T 0, M.orderedVertex T 2},
        {M.orderedVertex T 1, M.orderedVertex T 2}} := by
  rw [triangleEdges, M.triangle_eq_orderedVertices T]
  have h01 : M.orderedVertex T 0 ≠ M.orderedVertex T 1 :=
    (M.orderedVertex_injective T).ne (by decide)
  have h02 : M.orderedVertex T 0 ≠ M.orderedVertex T 2 :=
    (M.orderedVertex_injective T).ne (by decide)
  have h12 : M.orderedVertex T 1 ≠ M.orderedVertex T 2 :=
    (M.orderedVertex_injective T).ne (by decide)
  ext e
  rw [Finset.mem_powersetCard]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hesub, hecard⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hecard
    have ha := hesub (by simp : a ∈ ({a, b} : Finset M.Vertex))
    have hb := hesub (by simp : b ∈ ({a, b} : Finset M.Vertex))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      subst a <;> subst b <;> simp_all [Finset.pair_comm]
  · intro he
    rcases he with rfl | rfl | rfl
    all_goals
      constructor
      · simp
      · simp_all

 
def IsOneEdgeFreeTriangle (T : M.Triangle) (k : Fin 3) : Prop :=
  frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 =
    segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1)



def IsTwoEdgeFreeTriangle (T : M.Triangle) (k : Fin 3) : Prop :=
  frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 =
    segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
      segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)

 
def IsGeometricallyFreeTriangle (T : M.Triangle) : Prop :=
  ∃ k : Fin 3, M.IsOneEdgeFreeTriangle T k ∨ M.IsTwoEdgeFreeTriangle T k

 
theorem freeTriangleBase_diff_endpoints_disjoint_apexEdges (T : M.Triangle) (k : Fin 3) :
    Disjoint
      (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) \
        {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1})
      (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
        segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) := by
  let a := M.freeTriangleOrder T k 0
  let b := M.freeTriangleOrder T k 1
  let c := M.freeTriangleOrder T k 2
  have habc : AffineIndependent ℝ ![a, b, c] := by
    convert M.freeTriangleOrder_affineIndependent T k using 1
    funext i
    fin_cases i <;> rfl
  have hbac : AffineIndependent ℝ ![b, a, c] := by
    convert habc.comp_embedding (Equiv.swap (0 : Fin 3) 1).toEmbedding using 1
    funext i
    fin_cases i <;> rfl
  have h0 : segment ℝ a b ∩ segment ℝ a c = {a} := by
    simpa only [segment_symm ℝ b a] using
      (segment_inter_segment_of_affineIndependent (x := b) (y := a) (z := c) hbac)
  have h1 : segment ℝ a b ∩ segment ℝ b c = {b} :=
    segment_inter_segment_of_affineIndependent (x := a) (y := b) (z := c) habc
  rw [Set.disjoint_left]
  change ∀ ⦃x⦄, x ∈ segment ℝ a b \ {a, b} →
    x ∈ segment ℝ a c ∪ segment ℝ b c → False
  rintro x ⟨hxBase, hxEnds⟩ (hxApex0 | hxApex1)
  · have hx : x ∈ ({a} : Set Plane) := by
      rw [← h0]
      exact ⟨hxBase, hxApex0⟩
    exact hxEnds (Or.inl (Set.mem_singleton_iff.mp hx))
  · have hx : x ∈ ({b} : Set Plane) := by
      rw [← h1]
      exact ⟨hxBase, hxApex1⟩
    exact hxEnds (Or.inr (Set.mem_singleton_iff.mp hx))

 
noncomputable def freeTriangleBaseEdge (T : M.Triangle) (k : Fin 3) : Finset M.Vertex :=
  (Finset.univ.erase k).image (M.orderedVertex T)

 
noncomputable def freeTriangleApexEdge0 (T : M.Triangle) (k : Fin 3) : Finset M.Vertex :=
  {M.orderedVertex T ((Equiv.swap 2 k) 0),
    M.orderedVertex T ((Equiv.swap 2 k) 2)}

 
noncomputable def freeTriangleApexEdge1 (T : M.Triangle) (k : Fin 3) : Finset M.Vertex :=
  {M.orderedVertex T ((Equiv.swap 2 k) 1),
    M.orderedVertex T ((Equiv.swap 2 k) 2)}

theorem freeTriangleBaseEdge_card (T : M.Triangle) (k : Fin 3) :
    (M.freeTriangleBaseEdge T k).card = 2 := by
  rw [freeTriangleBaseEdge, Finset.card_image_of_injective _ (M.orderedVertex_injective T),
    Finset.card_erase_of_mem (Finset.mem_univ k)]
  decide

theorem freeTriangleBaseEdge_subset (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleBaseEdge T k ⊆ T.1 := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  exact M.orderedVertex_mem T i

theorem freeTriangleBaseEdge_mem_edges (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleBaseEdge T k ∈ M.edges := by
  apply Finset.mem_biUnion.mpr
  exact ⟨T.1, T.2, Finset.mem_powersetCard.mpr
    ⟨M.freeTriangleBaseEdge_subset T k, M.freeTriangleBaseEdge_card T k⟩⟩

theorem freeTriangleApexEdge0_card (T : M.Triangle) (k : Fin 3) :
    (M.freeTriangleApexEdge0 T k).card = 2 := by
  rw [freeTriangleApexEdge0, Finset.card_pair]
  exact (M.orderedVertex_injective T).ne <| (Equiv.swap 2 k).injective.ne (by decide)

theorem freeTriangleApexEdge1_card (T : M.Triangle) (k : Fin 3) :
    (M.freeTriangleApexEdge1 T k).card = 2 := by
  rw [freeTriangleApexEdge1, Finset.card_pair]
  exact (M.orderedVertex_injective T).ne <| (Equiv.swap 2 k).injective.ne (by decide)

theorem freeTriangleApexEdge0_subset (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleApexEdge0 T k ⊆ T.1 := by
  intro v hv
  simp only [freeTriangleApexEdge0, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> exact M.orderedVertex_mem T _

theorem freeTriangleApexEdge1_subset (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleApexEdge1 T k ⊆ T.1 := by
  intro v hv
  simp only [freeTriangleApexEdge1, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> exact M.orderedVertex_mem T _


theorem image_freeTriangleBaseEdge (T : M.Triangle) (k : Fin 3) :
    M.position '' (M.freeTriangleBaseEdge T k : Set M.Vertex) =
      {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1} := by
  have hindices : (Finset.univ.erase k : Finset (Fin 3)) =
      {(Equiv.swap 2 k) 0, (Equiv.swap 2 k) 1} := by
    fin_cases k <;> decide
  rw [freeTriangleBaseEdge, hindices]
  rw [Finset.image_insert, Finset.image_singleton]
  ext p
  simp [freeTriangleOrder, eq_comm]

theorem freeTriangleBaseEdge_eq_orderedPair (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleBaseEdge T k =
      {M.orderedVertex T ((Equiv.swap 2 k) 0),
        M.orderedVertex T ((Equiv.swap 2 k) 1)} := by
  have hindices : (Finset.univ.erase k : Finset (Fin 3)) =
      {(Equiv.swap 2 k) 0, (Equiv.swap 2 k) 1} := by
    fin_cases k <;> decide
  rw [freeTriangleBaseEdge, hindices]
  rw [Finset.image_insert, Finset.image_singleton]

theorem freeTriangleBaseEdge_carrier (T : M.Triangle) (k : Fin 3) :
    convexHull ℝ (M.position '' (M.freeTriangleBaseEdge T k : Set M.Vertex)) =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
  rw [M.image_freeTriangleBaseEdge T k, convexHull_pair]

theorem freeTriangleApexEdge0_carrier (T : M.Triangle) (k : Fin 3) :
    convexHull ℝ (M.position '' (M.freeTriangleApexEdge0 T k : Set M.Vertex)) =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) := by
  rw [show M.position '' (M.freeTriangleApexEdge0 T k : Set M.Vertex) =
    {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 2} by
      ext p
      simp [freeTriangleApexEdge0, freeTriangleOrder, eq_comm]]
  exact convexHull_pair _ _

theorem freeTriangleApexEdge1_carrier (T : M.Triangle) (k : Fin 3) :
    convexHull ℝ (M.position '' (M.freeTriangleApexEdge1 T k : Set M.Vertex)) =
      segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) := by
  rw [show M.position '' (M.freeTriangleApexEdge1 T k : Set M.Vertex) =
    {M.freeTriangleOrder T k 1, M.freeTriangleOrder T k 2} by
      ext p
      simp [freeTriangleApexEdge1, freeTriangleOrder, eq_comm]]
  exact convexHull_pair _ _

theorem triangleEdges_eq_freeTriangleEdges (T : M.Triangle) (k : Fin 3) :
    M.triangleEdges T.1 =
      {M.freeTriangleBaseEdge T k, M.freeTriangleApexEdge0 T k,
        M.freeTriangleApexEdge1 T k} := by
  rw [M.triangleEdges_eq_orderedEdges T]
  have hindices : (Finset.univ.erase k : Finset (Fin 3)) =
      {(Equiv.swap 2 k) 0, (Equiv.swap 2 k) 1} := by
    fin_cases k <;> decide
  rw [freeTriangleBaseEdge, hindices]
  fin_cases k
  · ext e
    simp only [Fin.isValue, Finset.pair_comm, Finset.mem_insert,
      Finset.mem_singleton, Fin.zero_eta, Equiv.swap_apply_right,
      Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, one_ne_zero,
      Finset.image_insert, Finset.image_singleton, freeTriangleApexEdge0,
      freeTriangleApexEdge1]
    tauto
  · ext e
    simp only [Fin.isValue, Finset.pair_comm, Finset.mem_insert,
      Finset.mem_singleton, Fin.mk_one, Equiv.swap_apply_def, Fin.reduceEq,
      ↓reduceIte, zero_ne_one, Finset.image_insert, Finset.image_singleton,
      freeTriangleApexEdge0, freeTriangleApexEdge1]
    have h10 : ({M.orderedVertex T 1, M.orderedVertex T 0} : Finset M.Vertex) =
        {M.orderedVertex T 0, M.orderedVertex T 1} := Finset.pair_comm _ _
    rw [h10]
    tauto
  · ext e
    simp only [Fin.isValue, Finset.pair_comm, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceFinMk, Equiv.swap_self,
      Equiv.refl_apply, Finset.image_insert, Finset.image_singleton,
      freeTriangleApexEdge0, freeTriangleApexEdge1]

 
theorem triangleVertex_mem_freeTriangleApexEdges (T : M.Triangle) (k : Fin 3)
    {v : M.Vertex} (hv : v ∈ T.1) :
    M.position v ∈
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
        segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) := by
  have hvRange : v ∈ Set.range (M.orderedVertex T) := by
    rw [M.range_orderedVertex T]
    exact hv
  obtain ⟨i, rfl⟩ := hvRange
  fin_cases k <;> fin_cases i <;>
    simp [freeTriangleOrder, Equiv.swap_apply_def, left_mem_segment,
      right_mem_segment]


theorem frontier_triangleCarrier_subset_freeTriangleEdges (T : M.Triangle) (k : Fin 3) :
    frontier (M.triangleCarrier T.1) ⊆
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) ∪
        (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
          segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) := by
  intro p hp
  obtain ⟨e, hecard, heT, hpe⟩ := M.exists_edge_of_mem_frontier_triangle T.2 hp
  have he : e ∈ M.triangleEdges T.1 :=
    Finset.mem_powersetCard.mpr ⟨heT, hecard⟩
  have hcarrier (a b : M.Vertex) :
      convexHull ℝ (M.position '' (({a, b} : Finset M.Vertex) : Set M.Vertex)) =
        segment ℝ (M.position a) (M.position b) := by
    rw [show M.position '' (({a, b} : Finset M.Vertex) : Set M.Vertex) =
      {M.position a, M.position b} by ext q; simp [eq_comm]]
    exact convexHull_pair _ _
  rw [M.triangleEdges_eq_orderedEdges T] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  have hpEdges : p ∈
      segment ℝ (M.position (M.orderedVertex T 0)) (M.position (M.orderedVertex T 1)) ∪
        (segment ℝ (M.position (M.orderedVertex T 0)) (M.position (M.orderedVertex T 2)) ∪
          segment ℝ (M.position (M.orderedVertex T 1))
            (M.position (M.orderedVertex T 2))) := by
    rcases he with rfl | rfl | rfl
    · rw [hcarrier] at hpe
      exact Or.inl hpe
    · rw [hcarrier] at hpe
      exact Or.inr (Or.inl hpe)
    · rw [hcarrier] at hpe
      exact Or.inr (Or.inr hpe)
  have horder :
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) ∪
          (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
            segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) =
        segment ℝ (M.position (M.orderedVertex T 0)) (M.position (M.orderedVertex T 1)) ∪
          (segment ℝ (M.position (M.orderedVertex T 0)) (M.position (M.orderedVertex T 2)) ∪
            segment ℝ (M.position (M.orderedVertex T 1))
              (M.position (M.orderedVertex T 2))) := by
    ext x
    simp only [Set.mem_union]
    have hsymm (a b : Plane) : x ∈ segment ℝ a b ↔ x ∈ segment ℝ b a := by
      rw [segment_symm]
    have h01 := hsymm (M.position (M.orderedVertex T 0))
      (M.position (M.orderedVertex T 1))
    have h02 := hsymm (M.position (M.orderedVertex T 0))
      (M.position (M.orderedVertex T 2))
    have h12 := hsymm (M.position (M.orderedVertex T 1))
      (M.position (M.orderedVertex T 2))
    fin_cases k
    · simp only [freeTriangleOrder, Fin.isValue, Fin.zero_eta, Equiv.swap_apply_right,
        Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, one_ne_zero]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inr (h12.mpr h))
        · exact Or.inr (Or.inl (h02.mpr h))
        · exact Or.inl (h01.mpr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inr (h01.mp h))
        · exact Or.inr (Or.inl (h02.mp h))
        · exact Or.inl (h12.mp h)
    · simp only [freeTriangleOrder, Fin.isValue, Fin.mk_one, Equiv.swap_apply_def, Fin.reduceEq,
        ↓reduceIte, zero_ne_one]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (h12.mpr h))
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (h12.mp h))
    · simp [freeTriangleOrder]
  rwa [horder]

theorem freeTriangleBaseSegment_eq_oppositeEdgeCarrier (T : M.Triangle) (k : Fin 3) :
    segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) =
      convexHull ℝ ((M.oppositeEdgePoints T k : Finset Plane) : Set Plane) := by
  fin_cases k
  · unfold freeTriangleOrder oppositeEdgePoints
    change segment ℝ (M.position (M.orderedVertex T 2))
        (M.position (M.orderedVertex T 1)) =
      convexHull ℝ (((Finset.univ.erase (0 : Fin 3)).image
        (M.position ∘ M.orderedVertex T) : Finset Plane) : Set Plane)
    rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide]
    simp [convexHull_pair, segment_symm]
  · unfold freeTriangleOrder oppositeEdgePoints
    change segment ℝ (M.position (M.orderedVertex T 0))
        (M.position (M.orderedVertex T 2)) =
      convexHull ℝ (((Finset.univ.erase (1 : Fin 3)).image
        (M.position ∘ M.orderedVertex T) : Finset Plane) : Set Plane)
    rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide]
    simp [convexHull_pair]
  · unfold freeTriangleOrder oppositeEdgePoints
    change segment ℝ (M.position (M.orderedVertex T 0))
        (M.position (M.orderedVertex T 1)) =
      convexHull ℝ (((Finset.univ.erase (2 : Fin 3)).image
        (M.position ∘ M.orderedVertex T) : Finset Plane) : Set Plane)
    rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide]
    simp [convexHull_pair]

theorem isGeometricallyFreeTriangle_of_boundaryEdges_card_one (T : M.Triangle)
    (hvertices : M.HasNoIsolatedFrontierVertex T.1)
    (hcard : (M.boundaryEdges T.1).card = 1) :
    M.IsGeometricallyFreeTriangle T := by
  obtain ⟨e, hboundary⟩ := Finset.card_eq_one.mp hcard
  have heMem : e ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
  have heData := M.mem_boundaryEdges_iff.mp heMem
  obtain ⟨k, hedge⟩ := M.exists_oppositeEdgePoints_eq T heData.1 heData.2.1
  refine ⟨k, Or.inl ?_⟩
  rw [IsOneEdgeFreeTriangle, M.frontier_inter_triangleCarrier_eq_boundaryEdges T.2 hvertices,
    hboundary]
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  rw [M.freeTriangleBaseSegment_eq_oppositeEdgeCarrier T k, hedge, Finset.coe_image]



theorem isGeometricallyFreeTriangle_of_boundaryEdges_card_two (T : M.Triangle)
    (hvertices : M.HasNoIsolatedFrontierVertex T.1)
    (hcard : (M.boundaryEdges T.1).card = 2) :
    M.IsGeometricallyFreeTriangle T := by
  have hproper : M.boundaryEdges T.1 ⊂ M.triangleEdges T.1 := by
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨M.boundaryEdges_subset_triangleEdges T.1, ?_⟩
    intro heq
    have := congrArg Finset.card heq
    rw [hcard, M.card_triangleEdges T.2] at this
    omega
  obtain ⟨e, heTriangle, heBoundary⟩ := Finset.exists_of_ssubset hproper
  have heData := Finset.mem_powersetCard.mp heTriangle
  obtain ⟨k, hedge⟩ := M.exists_oppositeEdgePoints_eq T heData.1 heData.2
  have hboundary : M.boundaryEdges T.1 = (M.triangleEdges T.1).erase e := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      exact Finset.mem_erase.mpr
        ⟨fun hde => heBoundary (hde ▸ hd), M.boundaryEdges_subset_triangleEdges T.1 hd⟩
    · rw [hcard, Finset.card_erase_of_mem heTriangle, M.card_triangleEdges T.2]
  have h01 : M.orderedVertex T 0 ≠ M.orderedVertex T 1 :=
    (M.orderedVertex_injective T).ne (by decide)
  have h02 : M.orderedVertex T 0 ≠ M.orderedVertex T 2 :=
    (M.orderedVertex_injective T).ne (by decide)
  have h12 : M.orderedVertex T 1 ≠ M.orderedVertex T 2 :=
    (M.orderedVertex_injective T).ne (by decide)
  have hEdge01Edge12 :
      {M.orderedVertex T 0, M.orderedVertex T 1} ≠
        ({M.orderedVertex T 1, M.orderedVertex T 2} : Finset M.Vertex) := by
    intro h
    have hs : ({M.orderedVertex T 0, M.orderedVertex T 1} : Set M.Vertex) =
        {M.orderedVertex T 1, M.orderedVertex T 2} := by
      simpa using congrArg (fun d : Finset M.Vertex => (d : Set M.Vertex)) h
    rw [Set.pair_eq_pair_iff] at hs
    exact hs.elim (fun h' => h01 h'.1) (fun h' => h02 h'.1)
  have hEdge02Edge12 :
      {M.orderedVertex T 0, M.orderedVertex T 2} ≠
        ({M.orderedVertex T 1, M.orderedVertex T 2} : Finset M.Vertex) := by
    intro h
    have hs : ({M.orderedVertex T 0, M.orderedVertex T 2} : Set M.Vertex) =
        {M.orderedVertex T 1, M.orderedVertex T 2} := by
      simpa using congrArg (fun d : Finset M.Vertex => (d : Set M.Vertex)) h
    rw [Set.pair_eq_pair_iff] at hs
    exact hs.elim (fun h' => h01 h'.1) (fun h' => h02 h'.1)
  have hEdge01Edge02 :
      {M.orderedVertex T 0, M.orderedVertex T 1} ≠
        ({M.orderedVertex T 0, M.orderedVertex T 2} : Finset M.Vertex) := by
    intro h
    have hs : ({M.orderedVertex T 0, M.orderedVertex T 1} : Set M.Vertex) =
        {M.orderedVertex T 0, M.orderedVertex T 2} := by
      simpa using congrArg (fun d : Finset M.Vertex => (d : Set M.Vertex)) h
    rw [Set.pair_eq_pair_iff] at hs
    exact hs.elim (fun h' => h12 h'.2) (fun h' => h02 h'.1)
  have hcarrier (a b : M.Vertex) :
      convexHull ℝ (M.position '' (({a, b} : Finset M.Vertex) : Set M.Vertex)) =
        segment ℝ (M.position a) (M.position b) := by
    rw [show M.position '' (({a, b} : Finset M.Vertex) : Set M.Vertex) =
      {M.position a, M.position b} by ext p; simp [eq_comm]]
    exact convexHull_pair _ _
  have hUnion (a b : Finset M.Vertex) :
      (⋃ d ∈ ({a, b} : Finset (Finset M.Vertex)),
        convexHull ℝ (M.position '' (d : Set M.Vertex))) =
        convexHull ℝ (M.position '' (a : Set M.Vertex)) ∪
          convexHull ℝ (M.position '' (b : Set M.Vertex)) := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
    constructor
    · rintro ⟨d, rfl | rfl, hp⟩
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (hp | hp)
      · exact ⟨a, Or.inl rfl, hp⟩
      · exact ⟨b, Or.inr rfl, hp⟩
  refine ⟨k, Or.inr ?_⟩
  rw [IsTwoEdgeFreeTriangle,
    M.frontier_inter_triangleCarrier_eq_boundaryEdges T.2 hvertices, hboundary]
  fin_cases k
  · have he : e = {M.orderedVertex T 1, M.orderedVertex T 2} := by
      apply Finset.image_injective M.position_injective
      rw [← hedge]
      change Finset.image (M.position ∘ M.orderedVertex T)
          (Finset.univ.erase (0 : Fin 3)) = _
      rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]
      simp
    rw [he, M.triangleEdges_eq_orderedEdges T]
    have herase :
        ({{M.orderedVertex T 0, M.orderedVertex T 1},
          {M.orderedVertex T 0, M.orderedVertex T 2},
          {M.orderedVertex T 1, M.orderedVertex T 2}} : Finset (Finset M.Vertex)).erase
            {M.orderedVertex T 1, M.orderedVertex T 2} =
          {{M.orderedVertex T 0, M.orderedVertex T 1},
            {M.orderedVertex T 0, M.orderedVertex T 2}} := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hne rfl).elim
      · rintro (rfl | rfl)
        · exact ⟨hEdge01Edge12, Or.inl rfl⟩
        · exact ⟨hEdge02Edge12, Or.inr (Or.inl rfl)⟩
    rw [herase]
    rw [hUnion]
    rw [hcarrier, hcarrier]
    simp [freeTriangleOrder, segment_symm, Equiv.swap_apply_def, Set.union_comm]
  · have he : e = {M.orderedVertex T 0, M.orderedVertex T 2} := by
      apply Finset.image_injective M.position_injective
      rw [← hedge]
      change Finset.image (M.position ∘ M.orderedVertex T)
          (Finset.univ.erase (1 : Fin 3)) = _
      rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide]
      simp
    rw [he, M.triangleEdges_eq_orderedEdges T]
    have herase :
        ({{M.orderedVertex T 0, M.orderedVertex T 1},
          {M.orderedVertex T 0, M.orderedVertex T 2},
          {M.orderedVertex T 1, M.orderedVertex T 2}} : Finset (Finset M.Vertex)).erase
            {M.orderedVertex T 0, M.orderedVertex T 2} =
          {{M.orderedVertex T 0, M.orderedVertex T 1},
            {M.orderedVertex T 1, M.orderedVertex T 2}} := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact (hne rfl).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hEdge01Edge02, Or.inl rfl⟩
        · exact ⟨hEdge02Edge12.symm, Or.inr (Or.inr rfl)⟩
    rw [herase]
    rw [hUnion]
    rw [hcarrier, hcarrier]
    simp only [freeTriangleOrder]
    simp only [Equiv.swap_apply_def]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.mk_one, zero_ne_one]
    rw [segment_symm ℝ (M.position (M.orderedVertex T 0))
      (M.position (M.orderedVertex T 1))]
    rw [segment_symm ℝ (M.position (M.orderedVertex T 1))
      (M.position (M.orderedVertex T 2))]
  · have he : e = {M.orderedVertex T 0, M.orderedVertex T 1} := by
      apply Finset.image_injective M.position_injective
      rw [← hedge]
      change Finset.image (M.position ∘ M.orderedVertex T)
          (Finset.univ.erase (2 : Fin 3)) = _
      rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
      simp
    rw [he, M.triangleEdges_eq_orderedEdges T]
    have herase :
        ({{M.orderedVertex T 0, M.orderedVertex T 1},
          {M.orderedVertex T 0, M.orderedVertex T 2},
          {M.orderedVertex T 1, M.orderedVertex T 2}} : Finset (Finset M.Vertex)).erase
            {M.orderedVertex T 0, M.orderedVertex T 1} =
          {{M.orderedVertex T 0, M.orderedVertex T 2},
            {M.orderedVertex T 1, M.orderedVertex T 2}} := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact (hne rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hEdge01Edge02.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hEdge01Edge12.symm, Or.inr (Or.inr rfl)⟩
    rw [herase]
    rw [hUnion]
    rw [hcarrier, hcarrier]
    simp [freeTriangleOrder]


theorem isGeometricallyFreeTriangle_of_isFreeTriangle
    (T U : M.Triangle) (hfree : M.IsFreeTriangle T.1)
    (hne : T.1 ≠ U.1) (hneighbors : M.AreEdgeNeighbors T.1 U.1)
    (hvertices : M.HasNoIsolatedFrontierVertex T.1) :
    M.IsGeometricallyFreeTriangle T := by
  have hnonempty := M.boundaryEdges_nonempty_of_isFreeTriangle hfree
  have hle : (M.boundaryEdges T.1).card ≤ 2 :=
    M.card_boundaryEdges_le_two_of_neighbor T.2 U.2 hne hneighbors
  have hcases : (M.boundaryEdges T.1).card = 1 ∨
      (M.boundaryEdges T.1).card = 2 := by
    have hpos : 0 < (M.boundaryEdges T.1).card := Finset.card_pos.mpr hnonempty
    omega
  rcases hcases with hcard | hcard
  · exact M.isGeometricallyFreeTriangle_of_boundaryEdges_card_one T hvertices hcard
  · exact M.isGeometricallyFreeTriangle_of_boundaryEdges_card_two T hvertices hcard


theorem exists_cutting_diagonal_configuration
    (T U : M.Triangle) (hfree : M.IsFreeTriangle T.1)
    (hne : T.1 ≠ U.1) (hneighbors : M.AreEdgeNeighbors T.1 U.1)
    (hnot : ¬M.HasNoIsolatedFrontierVertex T.1) :
    ∃ a b v : M.Vertex,
      a ≠ b ∧ v ≠ a ∧ v ≠ b ∧
      T.1 = {a, b, v} ∧ M.boundaryEdges T.1 = {{a, b}} ∧
      M.position v ∈ frontier M.toPlaneComplex.support := by
  rw [HasNoIsolatedFrontierVertex] at hnot
  push Not at hnot
  obtain ⟨v, hvFrontier, hvTriangle, hvBoundary⟩ := hnot
  have hvT : v ∈ T.1 :=
    M.vertex_mem_triangle_of_frontier_not_mem_boundaryEdges T v hvFrontier hvTriangle hvBoundary
  have hnonempty := M.boundaryEdges_nonempty_of_isFreeTriangle hfree
  have hle : (M.boundaryEdges T.1).card ≤ 2 :=
    M.card_boundaryEdges_le_two_of_neighbor T.2 U.2 hne hneighbors
  have hcardCases : (M.boundaryEdges T.1).card = 1 ∨
      (M.boundaryEdges T.1).card = 2 := by
    have hpos : 0 < (M.boundaryEdges T.1).card := Finset.card_pos.mpr hnonempty
    omega
  have hcard : (M.boundaryEdges T.1).card = 1 := by
    rcases hcardCases with hcard | hcard
    · exact hcard
    · exfalso
      obtain ⟨e, f, hef, hboundary⟩ := Finset.card_eq_two.mp hcard
      have heMem : e ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
      have hfMem : f ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
      have heData := M.mem_boundaryEdges_iff.mp heMem
      have hfData := M.mem_boundaryEdges_iff.mp hfMem
      have hvNotE : v ∉ e := by
        intro hve
        exact hvBoundary e heMem (subset_convexHull ℝ _ ⟨v, hve, rfl⟩)
      have hvNotF : v ∉ f := by
        intro hvf
        exact hvBoundary f hfMem (subset_convexHull ℝ _ ⟨v, hvf, rfl⟩)
      have heraseCard : (T.1.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hvT, M.card_triangle T.1 T.2]
      have heErase : e = T.1.erase v :=
        Finset.eq_of_subset_of_card_le
          (fun w hw => Finset.mem_erase.mpr ⟨fun hwv => hvNotE (hwv ▸ hw), heData.1 hw⟩)
          (by rw [heData.2.1, heraseCard])
      have hfErase : f = T.1.erase v :=
        Finset.eq_of_subset_of_card_le
          (fun w hw => Finset.mem_erase.mpr ⟨fun hwv => hvNotF (hwv ▸ hw), hfData.1 hw⟩)
          (by rw [hfData.2.1, heraseCard])
      exact hef (heErase.trans hfErase.symm)
  obtain ⟨e, hboundary⟩ := Finset.card_eq_one.mp hcard
  have heMem : e ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
  have heData := M.mem_boundaryEdges_iff.mp heMem
  have hvNotE : v ∉ e := by
    intro hve
    exact hvBoundary e heMem (subset_convexHull ℝ _ ⟨v, hve, rfl⟩)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp heData.2.1
  have hva : v ≠ a := fun h => hvNotE (h ▸ by simp)
  have hvb : v ≠ b := fun h => hvNotE (h ▸ by simp)
  have htriangle : T.1 = {a, b, v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact heData.1 (by simp)
      · exact heData.1 (by simp)
      · exact hvT
    · rw [M.card_triangle T.1 T.2]
      have hcardTriple : ({a, b, v} : Finset M.Vertex).card = 3 := by
        simp [hab, Ne.symm hva, Ne.symm hvb]
      omega
  exact ⟨a, b, v, hab, hva, hvb, htriangle, hboundary, hvFrontier⟩

 
noncomputable def freeTriangleAffineEquiv (T : M.Triangle) (k : Fin 3) : Plane ≃ᵃ[ℝ] Plane :=
  triangleAffineEquiv kiteTrianglePosition (M.freeTriangleOrder T k)
    kiteTrianglePosition_affineIndependent (M.freeTriangleOrder_affineIndependent T k)

@[simp] theorem freeTriangleAffineEquiv_apply_vertex (T : M.Triangle) (k i : Fin 3) :
    M.freeTriangleAffineEquiv T k (kiteTrianglePosition i) = M.freeTriangleOrder T k i := by
  exact triangleAffineEquiv_apply kiteTrianglePosition (M.freeTriangleOrder T k)
    kiteTrianglePosition_affineIndependent (M.freeTriangleOrder_affineIndependent T k) i

theorem freeTriangleAffineEquiv_image_triangle (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleAffineEquiv T k '' convexHull ℝ (Set.range kiteTrianglePosition) =
      M.triangleCarrier T.1 := by
  rw [triangleCarrier, ← M.range_freeTriangleOrder T k]
  exact triangleAffineEquiv_image_convexHull kiteTrianglePosition (M.freeTriangleOrder T k)
    kiteTrianglePosition_affineIndependent (M.freeTriangleOrder_affineIndependent T k)



theorem exists_transportedThinKitePatch_inter_boundaryEdge_subset_baseEndpoints
    (T : M.Triangle) (k : Fin 3)
    (htrace : frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1))
    (e : Finset M.Vertex) (he : M.IsBoundaryEdge e)
    (hne : e ≠ M.freeTriangleBaseEdge T k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      transportedThinKitePatch (M.freeTriangleAffineEquiv T k) δ ∩
          convexHull ℝ (M.position '' (e : Set M.Vertex)) ⊆
        {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1} := by
  classical
  let E := M.freeTriangleAffineEquiv T k
  have hecard := M.card_of_mem_edges he.1
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hecard
  let a := E.symm (M.position v)
  let b := E.symm (M.position w)
  have hab : a ≠ b := by
    intro hab
    apply hvw
    apply M.position_injective
    simpa [a, b] using congrArg E hab
  have hcarrier :
      convexHull ℝ (M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex)) =
        segment ℝ (M.position v) (M.position w) := by
    rw [show M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex) =
      {M.position v, M.position w} by ext p; simp [eq_comm]]
    exact convexHull_pair _ _
  have hsegmentImage : E '' segment ℝ a b =
      segment ℝ (M.position v) (M.position w) := by
    calc
      E '' segment ℝ a b = segment ℝ (E a) (E b) :=
        image_segment ℝ E.toAffineMap a b
      _ = segment ℝ (M.position v) (M.position w) := by simp [a, b]
  have hbaseEdge := M.freeTriangleBaseEdge_mem_edges T k
  have hcommonCard :
      (({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k).card ≤ 1 := by
    by_contra hcard
    have hcardTwo :
        (({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k).card = 2 := by
      have hle := Finset.card_le_card
        (Finset.inter_subset_left : ({v, w} : Finset M.Vertex) ∩
          M.freeTriangleBaseEdge T k ⊆ {v, w})
      simp [hvw] at hle
      omega
    have heqLeft : ({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k = {v, w} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by simp [hvw, hcardTwo])
    have heqRight : ({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k =
        M.freeTriangleBaseEdge T k :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
        rw [hcardTwo, M.freeTriangleBaseEdge_card T k])
    exact hne (heqLeft.symm.trans heqRight)
  have hinter : segment ℝ a b ∩ convexHull ℝ (Set.range kiteTrianglePosition) ⊆
      {planePoint (-1) 0, planePoint 1 0} := by
    intro p hp
    have hpEdge : E p ∈
        convexHull ℝ (M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex)) := by
      rw [hcarrier, ← hsegmentImage]
      exact ⟨p, hp.1, rfl⟩
    have hpTriangle : E p ∈ M.triangleCarrier T.1 := by
      rw [← M.freeTriangleAffineEquiv_image_triangle T k]
      exact ⟨p, hp.2, rfl⟩
    have hpFrontier := M.boundaryEdgeCarrier_subset_frontier he hpEdge
    have hpBase : E p ∈ convexHull ℝ
        (M.position '' (M.freeTriangleBaseEdge T k : Set M.Vertex)) := by
      rw [M.freeTriangleBaseEdge_carrier T k, ← htrace]
      exact ⟨hpFrontier, hpTriangle⟩
    have hpCommon : E p ∈ convexHull ℝ
        (M.position '' ((({v, w} : Finset M.Vertex) ∩
          M.freeTriangleBaseEdge T k : Finset M.Vertex) : Set M.Vertex)) := by
      rw [← M.edgeCarrier_inter_edgeCarrier he.1 hbaseEdge]
      exact ⟨hpEdge, hpBase⟩
    obtain hempty | hnonempty :=
        (({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k).eq_empty_or_nonempty
    · rw [hempty] at hpCommon
      simp at hpCommon
    · obtain ⟨x, hx⟩ := hnonempty
      have hsingle : ({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k = {x} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hx, fun y hy => ?_⟩
        by_contra hyx
        have hpair : ({x, y} : Finset M.Vertex) ⊆
            ({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have := Finset.card_le_card hpair
        have hxy : x ≠ y := Ne.symm hyx
        have hcardPair : ({x, y} : Finset M.Vertex).card = 2 := by simp [hxy]
        rw [hcardPair] at this
        omega
      rw [hsingle] at hpCommon
      have hpEq : E p = M.position x := by simpa using hpCommon
      have hxBase : x ∈ M.freeTriangleBaseEdge T k := Finset.inter_subset_right hx
      have hxImage : M.position x ∈
          ({M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1} : Set Plane) := by
        rw [← M.image_freeTriangleBaseEdge T k]
        exact ⟨x, hxBase, rfl⟩
      rcases hxImage with hx0 | hx1
      · left
        apply E.injective
        rw [hpEq, hx0]
        simpa [E, kiteTrianglePosition] using
          (M.freeTriangleAffineEquiv_apply_vertex T k 0).symm
      · right
        apply E.injective
        rw [hpEq, hx1]
        simpa [E, kiteTrianglePosition] using
          (M.freeTriangleAffineEquiv_apply_vertex T k 1).symm
  let v0 := M.orderedVertex T ((Equiv.swap 2 k) 0)
  let v1 := M.orderedVertex T ((Equiv.swap 2 k) 1)
  have hE0 : E (planePoint (-1) 0) = M.position v0 := by
    calc
      E (planePoint (-1) 0) = M.freeTriangleOrder T k 0 := by
        simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 0
      _ = M.position v0 := rfl
  have hE1 : E (planePoint 1 0) = M.position v1 := by
    calc
      E (planePoint 1 0) = M.freeTriangleOrder T k 1 := by
        simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 1
      _ = M.position v1 := rfl
  have hleftEndpoint : planePoint (-1) 0 ∈ segment ℝ a b →
      a = planePoint (-1) 0 ∨ b = planePoint (-1) 0 := by
    intro hleft
    have hpEdge : M.position v0 ∈
        convexHull ℝ (M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex)) := by
      rw [hcarrier, ← hsegmentImage, ← hE0]
      exact ⟨planePoint (-1) 0, hleft, rfl⟩
    have hv0 : v0 ∈ ({v, w} : Finset M.Vertex) :=
      M.vertex_mem_edge_of_position_mem_edgeCarrier T.2 (M.orderedVertex_mem T _) he.1 hpEdge
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv0
    rcases hv0 with hv0 | hv0
    · left
      apply E.injective
      simp [a, hv0, hE0]
    · right
      apply E.injective
      simp [b, hv0, hE0]
  have hrightEndpoint : planePoint 1 0 ∈ segment ℝ a b →
      a = planePoint 1 0 ∨ b = planePoint 1 0 := by
    intro hright
    have hpEdge : M.position v1 ∈
        convexHull ℝ (M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex)) := by
      rw [hcarrier, ← hsegmentImage, ← hE1]
      exact ⟨planePoint 1 0, hright, rfl⟩
    have hv1 : v1 ∈ ({v, w} : Finset M.Vertex) :=
      M.vertex_mem_edge_of_position_mem_edgeCarrier T.2 (M.orderedVertex_mem T _) he.1 hpEdge
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with hv1 | hv1
    · left
      apply E.injective
      simp [a, hv1, hE1]
    · right
      apply E.injective
      simp [b, hv1, hE1]
  have hnotBoth : ¬(planePoint (-1) 0 ∈ segment ℝ a b ∧
      planePoint 1 0 ∈ segment ℝ a b) := by
    have hLR : planePoint (-1) 0 ≠ planePoint 1 0 := by
      intro h
      have := congrArg (fun p : Plane => p 0) h
      norm_num [planePoint] at this
    rintro ⟨hleft, hright⟩
    rcases hleftEndpoint hleft with ha0 | hb0
    · rcases hrightEndpoint hright with ha1 | hb1
      · exact hLR (ha0.symm.trans ha1)
      · have hv0 : v = v0 := by
          apply M.position_injective
          rw [← hE0, ← ha0]
          simp [a]
        have hw1 : w = v1 := by
          apply M.position_injective
          rw [← hE1, ← hb1]
          simp [b]
        apply hne
        rw [M.freeTriangleBaseEdge_eq_orderedPair T k, hv0, hw1]
    · rcases hrightEndpoint hright with ha1 | hb1
      · have hw0 : w = v0 := by
          apply M.position_injective
          rw [← hE0, ← hb0]
          simp [b]
        have hv1 : v = v1 := by
          apply M.position_injective
          rw [← hE1, ← ha1]
          simp [a]
        apply hne
        rw [M.freeTriangleBaseEdge_eq_orderedPair T k, hw0, hv1, Finset.pair_comm]
      · exact hLR (hb0.symm.trans hb1)
  obtain ⟨ε, hε, havoid⟩ := exists_thinKitePatch_inter_segment_subset_baseEndpoints
    hab hinter hleftEndpoint hrightEndpoint hnotBoth
  refine ⟨ε, hε, fun δ hδ hδε p hp => ?_⟩
  have hpEdge := hp.2
  obtain ⟨q, hqPatch, rfl⟩ := hp.1
  have hqSegment : q ∈ segment ℝ a b := by
    have : E q ∈ segment ℝ (M.position v) (M.position w) := by
      rwa [← hcarrier]
    rw [← hsegmentImage] at this
    obtain ⟨r, hr, hEq⟩ := this
    exact E.injective hEq ▸ hr
  rcases havoid δ hδ hδε ⟨hqPatch, hqSegment⟩ with hq | hq
  · left
    rw [hq]
    exact hE0
  · right
    rw [hq]
    exact hE1

private theorem exists_pos_uniform_finset {α : Type*}
    (s : Finset α) (P : α → ℝ → Prop)
    (hP : ∀ x ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → P x δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ∀ δ : ℝ, 0 < δ → δ < ε → P x δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, by norm_num, by simp⟩
  | @insert x s hxs ih =>
      obtain ⟨εx, hεx, hx⟩ := hP x (Finset.mem_insert_self x s)
      obtain ⟨εs, hεs, hs⟩ := ih fun y hy => hP y (Finset.mem_insert_of_mem hy)
      refine ⟨min εx εs, lt_min hεx hεs, ?_⟩
      intro y hy δ hδ hδε
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hx δ hδ (hδε.trans_le (min_le_left _ _))
      · exact hs y hy δ hδ (hδε.trans_le (min_le_right _ _))



theorem exists_supported_triangle_push_fixing_boundaryCarrier
    (T : M.Triangle) (k : Fin 3)
    (htrace : frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1))
    (U : Set Plane) (hU : IsOpen U) (hTU : M.triangleCarrier T.1 ⊆ U) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      Set.EqOn (transportedThinKiteHomeomorph (M.freeTriangleAffineEquiv T k) δ hδ)
          id Uᶜ ∧
        Set.EqOn (transportedThinKiteHomeomorph (M.freeTriangleAffineEquiv T k) δ hδ)
          id (M.boundaryCarrier \ M.triangleCarrier T.1) ∧
        transportedThinKiteHomeomorph (M.freeTriangleAffineEquiv T k) δ hδ ''
          segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) =
          segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
            segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) := by
  classical
  let E := M.freeTriangleAffineEquiv T k
  obtain ⟨εU, hεU, hpatchU⟩ :=
      exists_eventually_transportedThinKitePatch_subset_open E U hU (by
    rw [M.freeTriangleAffineEquiv_image_triangle T k]
    exact hTU)
  let movingEdges := M.allBoundaryEdges.erase (M.freeTriangleBaseEdge T k)
  let P : Finset M.Vertex → ℝ → Prop := fun e δ =>
    transportedThinKitePatch E δ ∩
        convexHull ℝ (M.position '' (e : Set M.Vertex)) ⊆
      {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1}
  have hlocal : ∀ e ∈ movingEdges, ∃ ε : ℝ, 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → δ < ε → P e δ := by
    intro e he
    have heData := Finset.mem_erase.mp he
    exact M.exists_transportedThinKitePatch_inter_boundaryEdge_subset_baseEndpoints
      T k htrace e (M.mem_allBoundaryEdges_iff.mp heData.2) heData.1
  obtain ⟨εB, hεB, hpatchB⟩ := exists_pos_uniform_finset movingEdges P hlocal
  let δ := min εU εB / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδU : δ < εU := by
    dsimp [δ]
    have hmin := min_le_left εU εB
    nlinarith [lt_min hεU hεB]
  have hδB : δ < εB := by
    dsimp [δ]
    have hmin := min_le_right εU εB
    nlinarith [lt_min hεU hεB]
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · intro p hp
    apply transportedThinKiteHomeomorph_eqOn_compl E δ hδ
    intro hmem
    exact hp (hpatchU δ hδ hδU hmem)
  · intro p hp
    apply transportedThinKiteHomeomorph_eqOn_compl E δ hδ
    intro hpPatch
    have hpBoundary := hp.1
    change p ∈ ⋃ e ∈ M.allBoundaryEdges,
      convexHull ℝ (M.position '' (e : Set M.Vertex)) at hpBoundary
    obtain ⟨e, hpBoundary⟩ := Set.mem_iUnion.mp hpBoundary
    obtain ⟨heBoundary, hpEdge⟩ := Set.mem_iUnion.mp hpBoundary
    by_cases heBase : e = M.freeTriangleBaseEdge T k
    · subst e
      apply hp.2
      exact convexHull_mono (Set.image_mono (M.freeTriangleBaseEdge_subset T k)) hpEdge
    · have heMoving : e ∈ movingEdges :=
        Finset.mem_erase.mpr ⟨heBase, heBoundary⟩
      have hpEndpoint := hpatchB e heMoving δ hδ hδB ⟨hpPatch, hpEdge⟩
      apply hp.2
      rcases hpEndpoint with rfl | rfl
      · exact subset_convexHull ℝ _ ⟨M.orderedVertex T ((Equiv.swap 2 k) 0),
          M.orderedVertex_mem T _, rfl⟩
      · exact subset_convexHull ℝ _ ⟨M.orderedVertex T ((Equiv.swap 2 k) 1),
          M.orderedVertex_mem T _, rfl⟩
  · have hmove := transportedThinKiteHomeomorph_image_baseSegment E δ hδ
    have h0 : E (planePoint (-1) 0) = M.freeTriangleOrder T k 0 := by
      simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 0
    have h1 : E (planePoint 1 0) = M.freeTriangleOrder T k 1 := by
      simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 1
    have h2 : E (planePoint 0 1) = M.freeTriangleOrder T k 2 := by
      simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 2
    simpa only [E, h0, h1, h2] using hmove


end TriangleMesh

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.ConeExtension -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

open Filter
open scoped Pointwise _root_.Topology


theorem IsTriangle.isCompact {C : Set Plane} (hC : IsTriangle C) : IsCompact C := by
  obtain ⟨p, -, rfl⟩ := hC
  exact (Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)


namespace PlaneComplex

variable (K : PlaneComplex)



abbrev ActiveVertex := {v : K.Vertex // K.position v ∈ K.support}

noncomputable instance activeVertexFintype : Fintype K.ActiveVertex := Fintype.ofFinite _

 
def activeEmbedding : K.ActiveVertex ↪ K.Vertex := Function.Embedding.subtype _

 
noncomputable def activeSimplexes : Finset (Finset K.ActiveVertex) :=
  Finset.univ.filter fun s => s.map K.activeEmbedding ∈ K.simplexes

@[simp] theorem mem_activeSimplexes {s : Finset K.ActiveVertex} :
    s ∈ K.activeSimplexes ↔ s.map K.activeEmbedding ∈ K.simplexes := by
  simp [activeSimplexes]

theorem active_position_image (s : Finset K.ActiveVertex) :
    (fun v : K.ActiveVertex => K.position v.1) '' (s : Set K.ActiveVertex) =
      K.position '' ((s.map K.activeEmbedding : Finset K.Vertex) : Set K.Vertex) := by
  ext x
  simp [activeEmbedding]

 
noncomputable def active : PlaneComplex where
  Vertex := K.ActiveVertex
  position := fun v => K.position v.1
  position_injective := fun v w h => Subtype.ext (K.position_injective h)
  simplexes := K.activeSimplexes
  nonempty_of_mem := by
    intro s hs
    have hne := K.nonempty_of_mem _ (K.mem_activeSimplexes.mp hs)
    simpa using hne
  card_le_three := by
    intro s hs
    rw [← Finset.card_map K.activeEmbedding]
    exact K.card_le_three _ (K.mem_activeSimplexes.mp hs)
  down_closed := by
    intro s hs t hts htne
    apply K.mem_activeSimplexes.mpr
    apply K.down_closed _ (K.mem_activeSimplexes.mp hs)
    · exact Finset.map_subset_map.mpr hts
    · simpa using htne
  affineIndependent := by
    intro s hs
    have h := K.affineIndependent (s.map K.activeEmbedding) (K.mem_activeSimplexes.mp hs)
    let e : s ↪ (s.map K.activeEmbedding) :=
      { toFun := fun v => ⟨v.1.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
        inj' := by
          intro v w hvw
          have hval : v.1.1 = w.1.1 :=
            congrArg (fun q : (s.map K.activeEmbedding) => q.1) hvw
          exact Subtype.ext (Subtype.ext hval) }
    exact h.comp_embedding e
  face_inter := by
    intro s hs t ht
    have h := K.face_inter (s.map K.activeEmbedding) (K.mem_activeSimplexes.mp hs)
      (t.map K.activeEmbedding) (K.mem_activeSimplexes.mp ht)
    rw [← Finset.map_inter] at h
    simpa only [K.active_position_image] using h


theorem IsPure2.active (hpure : K.IsPure2) : (active K).IsPure2 := by
  intro s hs
  obtain ⟨t, ht, hst, htcard⟩ := hpure (s.map K.activeEmbedding)
    (K.mem_activeSimplexes.mp hs)
  let t' := (Finset.univ : Finset K.ActiveVertex).filter fun v => v.1 ∈ t
  have hmap : t'.map K.activeEmbedding = t := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hw).2
    · intro v hv
      have hvCarrier : K.position v ∈ K.cellCarrier t :=
        subset_convexHull ℝ _ ⟨v, hv, rfl⟩
      let w : K.ActiveVertex := ⟨v, K.cellCarrier_subset_support ht hvCarrier⟩
      exact Finset.mem_map.mpr
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  refine ⟨t', K.mem_activeSimplexes.mpr (hmap ▸ ht), ?_, ?_⟩
  · intro v hv
    have hvmap : K.activeEmbedding v ∈ t :=
      hst (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvmap⟩
  · have hcardmap : (t'.map K.activeEmbedding).card = t'.card :=
      Finset.card_map K.activeEmbedding
    rw [hmap, htcard] at hcardmap
    exact hcardmap.symm


abbrev UsedVertex := {v : K.Vertex // ∃ s ∈ K.simplexes, v ∈ s}

noncomputable instance usedVertexFintype : Fintype K.UsedVertex := Fintype.ofFinite _

 
def usedEmbedding : K.UsedVertex ↪ K.Vertex := Function.Embedding.subtype _

 
noncomputable def usedSimplexes : Finset (Finset K.UsedVertex) :=
  Finset.univ.filter fun s => s.map K.usedEmbedding ∈ K.simplexes

@[simp] theorem mem_usedSimplexes {s : Finset K.UsedVertex} :
    s ∈ K.usedSimplexes ↔ s.map K.usedEmbedding ∈ K.simplexes := by
  simp [usedSimplexes]


theorem exists_affineMap_eqOn_affineIndependent {ι : Type*} [Nonempty ι]
    (p q : ι → Plane) (hp : AffineIndependent ℝ p) :
    ∃ g : Plane →ᵃ[ℝ] Plane, ∀ i, g (p i) = q i := by
  classical
  let e : ι ≃ Set.range p := Equiv.ofBijective
    (fun i => ⟨p i, Set.mem_range_self i⟩)
    ⟨fun i j h => hp.injective (congrArg Subtype.val h), by
      rintro ⟨x, i, rfl⟩
      exact ⟨i, rfl⟩⟩
  have hRange : AffineIndependent ℝ ((↑) : Set.range p → Plane) := by
    apply (affineIndependent_equiv e).mp
    exact hp
  obtain ⟨T, hsub, hTI, hspan⟩ :=
    exists_subset_affineIndependent_affineSpan_eq_top hRange
  let b : AffineBasis T ℝ Plane :=
    ⟨((↑) : T → Plane), hTI, by
      have hrange : Set.range ((↑) : T → Plane) = T := by ext x; simp
      rw [hrange]
      exact hspan⟩
  let embed : ι → T := fun i => ⟨p i, hsub (Set.mem_range_self i)⟩
  let Q : T → Plane := fun z =>
    if hz : (z : Plane) ∈ Set.range p then q (e.symm ⟨z, hz⟩) else 0
  let i0 : T := embed (Classical.choice inferInstance)
  let l : Plane →ₗ[ℝ] Plane :=
    (b.basisOf i0).constr ℝ (fun j => Q j - Q i0)
  let g : Plane →ᵃ[ℝ] Plane :=
    { toFun := fun x => l (x - b i0) + Q i0
      linear := l
      map_vadd' := by
        intro x v
        simp only [vadd_eq_add, map_add, map_sub]
        module }
  have hgBasis (i : T) : g (b i) = Q i := by
    by_cases hi : i = i0
    · subst i
      simp [g]
    · let j : {j : T // j ≠ i0} := ⟨i, hi⟩
      change l (b i - b i0) + Q i0 = Q i
      have hl : l (b i - b i0) = Q i - Q i0 := by
        have hbasis : (b.basisOf i0) j = b i - b i0 := by
          exact b.basisOf_apply i0 j
        rw [← hbasis]
        rw [Module.Basis.constr_basis]
      rw [hl]
      abel
  refine ⟨g, fun i => ?_⟩
  have hb : b (embed i) = p i := rfl
  rw [← hb, hgBasis]
  simp only [Q, embed, dif_pos (Set.mem_range_self i)]
  exact congrArg q (e.symm_apply_apply i)


noncomputable def realizationHomeomorphAll :
    GeometricRealization K.Vertex K.simplexes ≃ₜ K.support := by
  classical
  have hmem : ∀ x : GeometricRealization K.Vertex K.simplexes,
      K.baryEval x.1 ∈ K.support := by
    rintro ⟨x, ⟨h0, h1⟩, t, ht, hsupp⟩
    exact Set.mem_biUnion ht (K.baryEval_mem_cellCarrier hsupp h0 h1)
  let phi : GeometricRealization K.Vertex K.simplexes → K.support :=
    fun x => ⟨K.baryEval x.1, hmem x⟩
  have hcont : Continuous phi :=
    Continuous.subtype_mk (K.continuous_baryEval.comp continuous_subtype_val) _
  have hinj : Function.Injective phi := by
    rintro ⟨x, ⟨hx0, hx1⟩, t, ht, hxsupp⟩ ⟨y, ⟨hy0, hy1⟩, u, hu, hysupp⟩ heq
    have heval : K.baryEval x = K.baryEval y := congrArg Subtype.val heq
    have hpx := K.baryEval_mem_cellCarrier hxsupp hx0 hx1
    have hpy := K.baryEval_mem_cellCarrier hysupp hy0 hy1
    have hpint : K.baryEval x ∈ K.cellCarrier (t ∩ u) := by
      have hfi := K.face_inter t ht u hu
      have hp : K.baryEval x ∈ K.cellCarrier t ∩ K.cellCarrier u :=
        ⟨hpx, by rw [heval]; exact hpy⟩
      change K.baryEval x ∈ convexHull ℝ (K.position '' (t : Set K.Vertex)) ∩
        convexHull ℝ (K.position '' (u : Set K.Vertex)) at hp
      rw [hfi] at hp
      exact hp
    obtain ⟨z, hzsupp, hz0, hz1, hzeval⟩ := K.exists_weights_of_mem_cellCarrier hpint
    have hzt : ∀ v ∉ t, z v = 0 := fun v hv =>
      hzsupp v fun hmem => hv (Finset.mem_of_mem_inter_left hmem)
    have hzu : ∀ v ∉ u, z v = 0 := fun v hv =>
      hzsupp v fun hmem => hv (Finset.mem_of_mem_inter_right hmem)
    have hxz : x = z := K.baryEval_injOn_face ht hxsupp hzt hx1 hz1 (by rw [hzeval])
    have hyz : y = z := K.baryEval_injOn_face hu hysupp hzu hy1 hz1
      (by rw [hzeval, ← heval])
    exact Subtype.ext (hxz.trans hyz.symm)
  have hsurj : Function.Surjective phi := by
    rintro ⟨p, hp⟩
    rw [PlaneComplex.support, Set.mem_iUnion₂] at hp
    obtain ⟨t, ht, hpt⟩ := hp
    obtain ⟨x, hxsupp, hx0, hx1, hxeval⟩ := K.exists_weights_of_mem_cellCarrier hpt
    exact ⟨⟨x, ⟨hx0, hx1⟩, t, ht, hxsupp⟩, Subtype.ext hxeval⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective phi ⟨hinj, hsurj⟩) hcont

@[simp] theorem realizationHomeomorphAll_apply
    (x : GeometricRealization K.Vertex K.simplexes) :
    (K.realizationHomeomorphAll x).1 = K.baryEval x.1 := rfl

 
noncomputable def reposition (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex))) :
    PlaneComplex where
  Vertex := K.Vertex
  position := position'
  position_injective := hinj
  simplexes := K.simplexes
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := K.card_le_three
  down_closed := K.down_closed
  affineIndependent := haff
  face_inter := hface

 
noncomputable def repositionHomeomorphAll (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex))) :
    K.support ≃ₜ (K.reposition position' hinj haff hface).support :=
  K.realizationHomeomorphAll.symm.trans
    (K.reposition position' hinj haff hface).realizationHomeomorphAll



noncomputable def repositionMap (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex))) :
    Plane → Plane := by
  classical
  exact fun x =>
    if hx : x ∈ K.support then
      (K.repositionHomeomorphAll position' hinj haff hface ⟨x, hx⟩).1
    else 0

theorem repositionMap_apply_realization (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex)))
    (x : GeometricRealization K.Vertex K.simplexes) :
    K.repositionMap position' hinj haff hface (K.baryEval x.1) =
      (K.reposition position' hinj haff hface).baryEval x.1 := by
  have hxmem : K.baryEval x.1 ∈ K.support :=
    (K.realizationHomeomorphAll x).2
  simp only [repositionMap, dif_pos hxmem, repositionHomeomorphAll]
  change ((K.reposition position' hinj haff hface).realizationHomeomorphAll
    (K.realizationHomeomorphAll.symm ⟨K.baryEval x.1, hxmem⟩)).1 = _
  have heq : K.realizationHomeomorphAll.symm ⟨K.baryEval x.1, hxmem⟩ = x := by
    apply K.realizationHomeomorphAll.injective
    apply Subtype.ext
    simp
  rw [heq]
  rfl


theorem repositionMap_affineOn_face (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex)))
    {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    IsAffineOn (K.repositionMap position' hinj haff hface) (K.cellCarrier s) := by
  classical
  have hsne := K.nonempty_of_mem s hs
  let : Nonempty s := ⟨⟨hsne.choose, hsne.choose_spec⟩⟩
  let p : s → Plane := fun v => K.position v
  let q : s → Plane := fun v => position' v
  obtain ⟨g, hg⟩ := exists_affineMap_eqOn_affineIndependent p q (K.affineIndependent s hs)
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨z, hzsupp, hz0, hz1, hzeval⟩ := K.exists_weights_of_mem_cellCarrier hx
  let xr : GeometricRealization K.Vertex K.simplexes :=
    ⟨z, ⟨hz0, hz1⟩, s, hs, hzsupp⟩
  have hmap : K.repositionMap position' hinj haff hface x =
      (K.reposition position' hinj haff hface).baryEval z := by
    rw [← hzeval]
    exact K.repositionMap_apply_realization position' hinj haff hface xr
  rw [hmap]
  have hsum : ∑ v ∈ s, z v = 1 := by
    rw [← K.sum_eq_sum_of_support hzsupp]
    exact hz1
  have hxcomb : s.affineCombination ℝ K.position z = x := by
    rw [s.affineCombination_eq_linear_combination K.position z hsum]
    exact (K.baryEval_eq_sum_of_support hzsupp).symm.trans hzeval
  rw [← hxcomb, s.map_affineCombination K.position z hsum g]
  have htarget : (K.reposition position' hinj haff hface).baryEval z =
      s.affineCombination ℝ position' z := by
    rw [s.affineCombination_eq_linear_combination position' z hsum]
    change (∑ v, z v • position' v) = ∑ v ∈ s, z v • position' v
    exact (Finset.sum_subset (Finset.subset_univ s)
      (fun v _ hv => by rw [hzsupp v hv, zero_smul])).symm
  rw [htarget]
  change s.affineCombination ℝ position' z =
    s.affineCombination ℝ (g ∘ K.position) z
  apply Finset.affineCombination_congr s (fun _ _ => rfl)
  intro v hv
  exact (hg ⟨v, hv⟩).symm


def coneWeights (z : K.Vertex → ℝ) : Option K.Vertex → ℝ
  | none => 0
  | some v => z v

@[simp] theorem coneWeights_none (z : K.Vertex → ℝ) : K.coneWeights z none = 0 := rfl

@[simp] theorem coneWeights_some (z : K.Vertex → ℝ) (v : K.Vertex) :
    K.coneWeights z (some v) = z v := rfl


def liftFace (s : Finset K.Vertex) : Finset (Option K.Vertex) :=
  s.map Function.Embedding.some

 
def baseFace (t : Finset (Option K.Vertex)) : Finset K.Vertex :=
  t.filterMap id (by
    intro a a' b ha ha'
    simpa only [id_eq, Option.mem_def] using ha.trans ha'.symm)

@[simp] theorem mem_baseFace {t : Finset (Option K.Vertex)} {v : K.Vertex} :
    v ∈ K.baseFace t ↔ some v ∈ t := by
  simp [baseFace]

@[simp] theorem baseFace_liftFace (s : Finset K.Vertex) :
    K.baseFace (K.liftFace s) = s := by
  ext v
  simp [liftFace]

@[simp] theorem baseFace_inter (t u : Finset (Option K.Vertex)) :
    K.baseFace (t ∩ u) = K.baseFace t ∩ K.baseFace u := by
  ext v
  simp


end PlaneComplex

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.FinitePLHomeomorph -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

 
structure FinitePLHomeomorphOn (h : Plane ≃ₜ Plane) (A : Set Plane) where
   
  complex : PlaneComplex
  support_eq : complex.support = A
  pure : complex.IsPure2
  affineOn : ∀ s ∈ complex.simplexes, IsAffineOn h (complex.cellCarrier s)


structure FinitePLHomeomorphBetween (f : Plane → Plane) (A B : Set Plane) where
   
  complex : PlaneComplex
  support_eq : complex.support = A
  pure : complex.IsPure2
  vertex_mem_support : ∀ v : complex.Vertex, complex.position v ∈ complex.support
  affineOn : ∀ s ∈ complex.simplexes, IsAffineOn f (complex.cellCarrier s)
  injOn : Set.InjOn f A
  image_eq : f '' A = B

namespace FinitePLHomeomorphBetween

variable {f g : Plane → Plane} {A B C : Set Plane}


theorem continuousOn (F : FinitePLHomeomorphBetween f A B) : ContinuousOn f A := by
  rw [← F.support_eq]
  exact (show IsPLOn F.complex f from
    ⟨F.complex, PlaneComplex.Subdivides.refl F.complex, F.affineOn⟩).continuousOn


noncomputable def targetComplex (F : FinitePLHomeomorphBetween f A B) : PlaneComplex :=
  F.complex.mapComplexOn f F.vertex_mem_support
    (by simpa only [F.support_eq] using F.injOn) F.affineOn

theorem targetComplex_support (F : FinitePLHomeomorphBetween f A B) :
    F.targetComplex.support = B := by
  rw [targetComplex, F.complex.mapComplexOn_support f F.vertex_mem_support
    (by simpa only [F.support_eq] using F.injOn) F.affineOn, F.support_eq, F.image_eq]

theorem targetComplex_pure (F : FinitePLHomeomorphBetween f A B) :
    F.targetComplex.IsPure2 :=
  PlaneComplex.IsPure2.mapComplexOn F.complex F.pure f F.vertex_mem_support
    (by simpa only [F.support_eq] using F.injOn) F.affineOn


noncomputable def inverseOn (F : FinitePLHomeomorphBetween f A B) : Plane → Plane :=
  by
    classical
    exact fun y => if hy : y ∈ B then
      Classical.choose (show ∃ x ∈ A, f x = y by
        rw [← F.image_eq] at hy
        exact hy)
    else 0


theorem apply_inverseOn (F : FinitePLHomeomorphBetween f A B) {y : Plane} (hy : y ∈ B) :
    f (F.inverseOn y) = y := by
  simp only [inverseOn, dif_pos hy]
  exact (Classical.choose_spec (show ∃ x ∈ A, f x = y by
    rw [← F.image_eq] at hy
    exact hy)).2


theorem inverseOn_injOn (F : FinitePLHomeomorphBetween f A B) :
    Set.InjOn F.inverseOn B := by
  intro x hx y hy hxy
  calc
    x = f (F.inverseOn x) := (F.apply_inverseOn hx).symm
    _ = f (F.inverseOn y) := congrArg f hxy
    _ = y := F.apply_inverseOn hy


structure PullbackSubdivision (F : FinitePLHomeomorphBetween f A B)
    (R : PlaneComplex) where
   
  target : PlaneComplex
  target_support : target.support = B
  target_pure : target.IsPure2
  target_subdivides_certificate : target.Subdivides F.targetComplex
  target_subdivides_given : target.Subdivides R
  target_vertex_mem_support : ∀ v : target.Vertex,
    target.position v ∈ target.support
  inverseAffine : ∀ s ∈ target.simplexes,
    IsAffineOn F.inverseOn (target.cellCarrier s)


namespace PullbackSubdivision

variable {f : Plane → Plane} {A B : Set Plane}
  {F : FinitePLHomeomorphBetween f A B} {R : PlaneComplex}
  (P : PullbackSubdivision F R)

theorem inverseOn_injOn_target : Set.InjOn F.inverseOn P.target.support := by
  rw [P.target_support]
  exact F.inverseOn_injOn



noncomputable def source : PlaneComplex :=
  P.target.mapComplexOn F.inverseOn P.target_vertex_mem_support
    P.inverseOn_injOn_target P.inverseAffine

@[simp] theorem source_simplexes : P.source.simplexes = P.target.simplexes := rfl


end PullbackSubdivision


end FinitePLHomeomorphBetween

namespace FinitePLHomeomorphOn

variable {h g : Plane ≃ₜ Plane} {A : Set Plane}

 
def congrSet (F : FinitePLHomeomorphOn h A) {B : Set Plane} (hAB : A = B) :
    FinitePLHomeomorphOn h B where
  complex := F.complex
  support_eq := F.support_eq.trans hAB
  pure := F.pure
  affineOn := F.affineOn

 
def congrHomeomorph (F : FinitePLHomeomorphOn h A) {g : Plane ≃ₜ Plane} (hg : h = g) :
    FinitePLHomeomorphOn g A := hg ▸ F


noncomputable def targetComplex (F : FinitePLHomeomorphOn h A) : PlaneComplex :=
  F.complex.mapComplex h h.injective F.affineOn

theorem targetComplex_support (F : FinitePLHomeomorphOn h A) :
    F.targetComplex.support = h '' A := by
  rw [targetComplex, F.complex.mapComplex_support h h.injective F.affineOn, F.support_eq]

theorem targetComplex_pure (F : FinitePLHomeomorphOn h A) :
    F.targetComplex.IsPure2 :=
  PlaneComplex.IsPure2.mapComplex F.complex F.pure h h.injective F.affineOn

 
noncomputable def symm (F : FinitePLHomeomorphOn h A) :
    FinitePLHomeomorphOn h.symm (h '' A) where
  complex := F.targetComplex
  support_eq := F.targetComplex_support
  pure := F.targetComplex_pure
  affineOn := F.complex.inverse_affineOn_of_subdivides_mapComplex F.pure h F.affineOn
    (PlaneComplex.Subdivides.refl F.targetComplex)

 
def refl (K : PlaneComplex) (hpure : K.IsPure2) :
    FinitePLHomeomorphOn (Homeomorph.refl Plane) K.support where
  complex := K
  support_eq := rfl
  pure := hpure
  affineOn := by
    intro s hs
    exact ⟨AffineMap.id ℝ Plane, fun _ _ => rfl⟩



noncomputable def trans (F : FinitePLHomeomorphOn h A)
    (G : FinitePLHomeomorphOn g (h '' A)) :
    FinitePLHomeomorphOn (h.trans g) A := by
  let P := F.targetComplex
  have hPG : P.support = G.complex.support :=
    F.targetComplex_support.trans G.support_eq.symm
  let common := PlaneComplex.exists_common_subdivision F.targetComplex_pure G.pure hPG
  let Rmesh := common.choose
  have hRP := common.choose_spec.1
  have hRG := common.choose_spec.2
  let R := Rmesh.toPlaneComplex
  have hRpure : R.IsPure2 := Rmesh.toPlaneComplex_isPure2
  have hinvAffine : ∀ s ∈ R.simplexes, IsAffineOn h.symm (R.cellCarrier s) :=
    F.complex.inverse_affineOn_of_subdivides_mapComplex F.pure h F.affineOn hRP
  let Q : PlaneComplex := R.mapComplex h.symm h.symm.injective hinvAffine
  have hQsupport : Q.support = A := by
    change (R.mapComplex h.symm h.symm.injective hinvAffine).support = A
    rw [R.mapComplex_support h.symm h.symm.injective hinvAffine,
      hRP.1, F.targetComplex_support]
    ext x
    simp
  have hQpure : Q.IsPure2 :=
    PlaneComplex.IsPure2.mapComplex R hRpure h.symm h.symm.injective hinvAffine
  have hhAffine : ∀ s ∈ Q.simplexes, IsAffineOn h (Q.cellCarrier s) := by
    exact R.inverse_affineOn_of_subdivides_mapComplex hRpure h.symm hinvAffine
      (PlaneComplex.Subdivides.refl Q)
  refine {
    complex := Q
    support_eq := hQsupport
    pure := hQpure
    affineOn := ?_ }
  intro s hs
  obtain ⟨u, hu, hsu⟩ := hRG.2 s hs
  have hgAffine : IsAffineOn g (R.cellCarrier s) := (G.affineOn u hu).mono hsu
  have hmaps : Set.MapsTo h (Q.cellCarrier s) (R.cellCarrier s) := by
    intro x hx
    change x ∈ (R.mapComplex h.symm h.symm.injective hinvAffine).cellCarrier s at hx
    rw [R.mapComplex_cellCarrier h.symm h.symm.injective hinvAffine hs] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  exact hgAffine.comp (hhAffine s hs) hmaps


noncomputable def extendByIdentity (F : FinitePLHomeomorphOn h A)
    (hfix : Set.EqOn h id Aᶜ) (K : PlaneComplex) (hKpure : K.IsPure2) :
    FinitePLHomeomorphOn h K.support := by
  let source := K.toTriangleMesh
  let target := F.complex.toTriangleMesh
  let R := source.refineTo target
  have htargetSupport : target.toPlaneComplex.support = A := by
    exact (F.complex.toTriangleMesh_support F.pure).trans F.support_eq
  refine {
    complex := R.toPlaneComplex
    support_eq := (source.refineTo_support target).trans (K.toTriangleMesh_support hKpure)
    pure := R.toPlaneComplex_isPure2
    affineOn := ?_ }
  intro s hs
  obtain ⟨-, t, ht, hst⟩ := R.mem_faces_iff.mp hs
  let T : R.Triangle := ⟨t, ht⟩
  by_cases hhit : (interior (R.triangleCarrier T.1) ∩
      target.toPlaneComplex.support).Nonempty
  · obtain ⟨U, hTU⟩ :=
      source.exists_target_triangle_of_refineTo_of_interior_inter_support target T hhit
    have hUcell : U.1 ∈ F.complex.cells := U.2
    have hUsimplex : U.1 ∈ F.complex.simplexes :=
      F.complex.mem_simplexes_of_mem_cells hUcell
    apply (F.affineOn U.1 hUsimplex).mono
    exact (convexHull_mono (Set.image_mono hst)).trans hTU
  · have heqInterior : Set.EqOn h id (interior (R.triangleCarrier T.1)) := by
      intro x hx
      apply hfix
      rw [Set.mem_compl_iff]
      intro hxA
      apply hhit
      exact ⟨x, hx, htargetSupport.symm ▸ hxA⟩
    have heqTriangle : Set.EqOn h id (R.triangleCarrier T.1) := by
      rw [← R.closure_interior_triangleCarrier T]
      exact heqInterior.closure h.continuous continuous_id
    exact ⟨AffineMap.id ℝ Plane,
      heqTriangle.mono (convexHull_mono (Set.image_mono hst))⟩

end FinitePLHomeomorphOn

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.PLMoves -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise



theorem extendHomeomorphByIdentity_image {P : Set Plane} (hP : IsClosed P)
    (e : P ≃ₜ P)
    (hfrontier : ∀ x (hx : x ∈ frontier P), (e ⟨x, hP.frontier_subset hx⟩).1 = x) :
    extendHomeomorphByIdentity hP e hfrontier '' P = P := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [extendHomeomorphByIdentity_apply_mem hP e hfrontier hx]
    exact (e ⟨x, hx⟩).property
  · intro y hy
    let x : P := e.symm ⟨y, hy⟩
    refine ⟨x, x.property, ?_⟩
    rw [extendHomeomorphByIdentity_apply_mem hP e hfrontier x.property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

 
def affineEquivHomeomorphFinitePL (e : Plane ≃ᵃ[ℝ] Plane)
    (K : PlaneComplex) (hpure : K.IsPure2) :
    FinitePLHomeomorphOn (affineEquivHomeomorph e) K.support where
  complex := K
  support_eq := rfl
  pure := hpure
  affineOn := by
    intro s hs
    exact ⟨e.toAffineMap, fun _ _ => rfl⟩

namespace TriangleMesh

variable (M : TriangleMesh)


theorem ambientRepositionHomeomorph_eq_repositionMap_on_support
    (position' : M.Vertex → Plane)
    (hinj : Function.Injective position')
    (haffTriangle : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (hinterTriangle : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' (s : Set M.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set M.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (hsupport :
      (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.support =
        M.toPlaneComplex.support)
    (hfrontier : ∀ x (hx : x ∈ frontier M.toPlaneComplex.support),
      (((M.repositionHomeomorph position' hinj haffTriangle hinterTriangle).trans
        (Homeomorph.setCongr hsupport))
          ⟨x, M.toPlaneComplex.isCompact_support.isClosed.frontier_subset hx⟩).1 = x) :
    Set.EqOn
      (M.ambientRepositionHomeomorph position' hinj haffTriangle hinterTriangle
        hsupport hfrontier)
      (M.toPlaneComplex.repositionMap position' hinj
        (fun s hs =>
          (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.affineIndependent
            s hs)
        (fun s hs t ht =>
          (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.face_inter
            s hs t ht))
      M.toPlaneComplex.support := by
  classical
  let K := M.toPlaneComplex
  let N := M.reposition position' hinj haffTriangle hinterTriangle
  have hKpure : K.IsPure2 := by
    simpa only [K] using M.toPlaneComplex_isPure2
  let haff : ∀ s : Finset M.Vertex, s ∈ K.simplexes →
      AffineIndependent ℝ fun v : s => position' v := by
    intro s hs
    exact N.toPlaneComplex.affineIndependent s hs
  let hface : ∀ s : Finset M.Vertex, s ∈ K.simplexes →
      ∀ t : Finset M.Vertex, t ∈ K.simplexes →
      convexHull ℝ (position' '' (s : Set M.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set M.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)) :=
    fun s hs t ht => N.toPlaneComplex.face_inter s hs t ht
  intro x hx
  have hxK : x ∈ K.support := by simpa only [K] using hx
  rw [PlaneComplex.support] at hxK
  simp only [Set.mem_iUnion] at hxK
  obtain ⟨s, hs, hxs⟩ := hxK
  obtain ⟨z, hzsupp, hz0, hz1, hzeval⟩ := K.exists_weights_of_mem_cellCarrier hxs
  obtain ⟨u, hu, hsu, hucard⟩ := hKpure s hs
  have hucell : u ∈ K.cells := Finset.mem_filter.mpr ⟨hu, hucard⟩
  have hzu : ∀ v ∉ u, z v = 0 := fun v hv => hzsupp v (fun hvs => hv (hsu hvs))
  let xa : GeometricRealization K.Vertex K.simplexes :=
    ⟨z, ⟨hz0, hz1⟩, s, hs, hzsupp⟩
  let xc : GeometricRealization K.Vertex K.cells :=
    ⟨z, ⟨hz0, hz1⟩, u, hucell, hzu⟩
  have hrmap : K.repositionMap position' hinj haff hface x =
      (K.reposition position' hinj haff hface).baryEval z := by
    rw [← hzeval]
    exact K.repositionMap_apply_realization position' hinj haff hface xa
  have hambient :
      M.ambientRepositionHomeomorph position' hinj haffTriangle hinterTriangle
          hsupport hfrontier x = N.toPlaneComplex.baryEval z := by
    rw [ambientRepositionHomeomorph,
      extendHomeomorphByIdentity_apply_mem _ _ _ (by simpa only [K] using hx)]
    have hxc :
        (K.realizationHomeomorph hKpure).symm
          ⟨x, by simpa only [K] using hx⟩ = xc := by
      apply (K.realizationHomeomorph hKpure).injective
      apply Subtype.ext
      simpa [xc] using hzeval.symm
    rw [TriangleMesh.coe_repositionHomeomorph_trans_setCongr_apply, hxc]
  rw [hrmap, hambient]
  rfl

 
theorem ambientRepositionHomeomorph_affineOn
    (position' : M.Vertex → Plane)
    (hinj : Function.Injective position')
    (haffTriangle : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (hinterTriangle : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' (s : Set M.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set M.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (hsupport :
      (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.support =
        M.toPlaneComplex.support)
    (hfrontier : ∀ x (hx : x ∈ frontier M.toPlaneComplex.support),
      (((M.repositionHomeomorph position' hinj haffTriangle hinterTriangle).trans
        (Homeomorph.setCongr hsupport))
          ⟨x, M.toPlaneComplex.isCompact_support.isClosed.frontier_subset hx⟩).1 = x)
    {s : Finset M.Vertex} (hs : s ∈ M.toPlaneComplex.simplexes) :
    IsAffineOn
      (M.ambientRepositionHomeomorph position' hinj haffTriangle hinterTriangle
        hsupport hfrontier)
      (M.toPlaneComplex.cellCarrier s) := by
  let haff : ∀ u : Finset M.Vertex, u ∈ M.toPlaneComplex.simplexes →
      AffineIndependent ℝ fun v : u => position' v :=
    fun u hu =>
      (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.affineIndependent
        u hu
  let hface : ∀ u : Finset M.Vertex, u ∈ M.toPlaneComplex.simplexes →
      ∀ v : Finset M.Vertex, v ∈ M.toPlaneComplex.simplexes →
      convexHull ℝ (position' '' (u : Set M.Vertex)) ∩
          convexHull ℝ (position' '' (v : Set M.Vertex)) =
        convexHull ℝ (position' '' ((u ∩ v : Finset M.Vertex) : Set M.Vertex)) :=
    fun u hu v hv =>
      (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.face_inter
        u hu v hv
  obtain ⟨g, hg⟩ := M.toPlaneComplex.repositionMap_affineOn_face
    position' hinj haff hface hs
  refine ⟨g, fun x hx => ?_⟩
  exact (M.ambientRepositionHomeomorph_eq_repositionMap_on_support position' hinj
    haffTriangle hinterTriangle hsupport hfrontier
      (M.toPlaneComplex.cellCarrier_subset_support hs hx)).trans (hg hx)


end TriangleMesh

 
noncomputable def diamondFanAmbientHomeomorphFinitePL (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) :
    FinitePLHomeomorphOn (diamondFanAmbientHomeomorph a b ha0 ha1 hb0 hb1)
      diamondPatch := by
  refine {
    complex := (diamondFanMesh a ha0 ha1).toPlaneComplex
    support_eq := diamondFanMesh_support a ha0 ha1
    pure := (diamondFanMesh a ha0 ha1).toPlaneComplex_isPure2
    affineOn := ?_ }
  intro s hs
  exact (diamondFanMesh a ha0 ha1).ambientRepositionHomeomorph_affineOn
    (diamondFanPosition b) (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter
    (diamondFanReposition_support_eq_source a b ha0 ha1 hb0 hb1)
    (diamondFanPatchHomeomorph_fixed_frontier a b ha0 ha1 hb0 hb1) hs

theorem diamondFanAmbientHomeomorph_image (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) :
    diamondFanAmbientHomeomorph a b ha0 ha1 hb0 hb1 '' diamondPatch = diamondPatch := by
  rw [← diamondFanMesh_support a ha0 ha1]
  exact extendHomeomorphByIdentity_image
    (diamondFanMesh a ha0 ha1).toPlaneComplex.isCompact_support.isClosed
    (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1)
    (diamondFanPatchHomeomorph_fixed_frontier a b ha0 ha1 hb0 hb1)


noncomputable def thinKiteLeftAffine (δ : ℝ) : Plane →ᵃ[ℝ] Plane :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toAffineMap.comp
    (AffineMap.pi ![cartesianX,
      thinKiteScale δ • cartesianY + (2 : ℝ)⁻¹ • cartesianX +
        AffineMap.const ℝ Plane (2 : ℝ)⁻¹])

 
noncomputable def thinKiteRightAffine (δ : ℝ) : Plane →ᵃ[ℝ] Plane :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toAffineMap.comp
    (AffineMap.pi ![cartesianX,
      thinKiteScale δ • cartesianY - (2 : ℝ)⁻¹ • cartesianX +
        AffineMap.const ℝ Plane (2 : ℝ)⁻¹])

theorem thinKiteMap_eq_leftAffine (δ : ℝ) {p : Plane} (hp : p 0 ≤ 0) :
    thinKiteMap δ p = thinKiteLeftAffine δ p := by
  apply plane_ext
  · simp [thinKiteMap, thinKiteLeftAffine]
  · simp only [thinKiteMap, planePoint_apply_one]
    rw [show |p 0| = -p 0 from abs_of_nonpos hp]
    simp [thinKiteLeftAffine]
    ring

theorem thinKiteMap_eq_rightAffine (δ : ℝ) {p : Plane} (hp : 0 ≤ p 0) :
    thinKiteMap δ p = thinKiteRightAffine δ p := by
  apply plane_ext
  · simp [thinKiteMap, thinKiteRightAffine]
  · simp only [thinKiteMap, planePoint_apply_one]
    rw [show |p 0| = p 0 from abs_of_nonneg hp]
    simp [thinKiteRightAffine]
    ring

theorem nonpos_zero_of_mem_axisKite_left {lo hi : ℝ} {p : Plane}
    (hp : p ∈ convexHull ℝ
      (axisKitePosition lo hi '' (({0, 2, 3} : Finset (Fin 4)) : Set _))) :
    p 0 ≤ 0 := by
  have hp' : p ∈ {q : Plane | cartesianX q ∈ Set.Iic (0 : ℝ)} := by
    apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage cartesianX) hp
    rintro q ⟨v, hv, rfl⟩
    fin_cases v <;> simp [axisKitePosition] at hv ⊢
  exact hp'

theorem nonneg_zero_of_mem_axisKite_right {lo hi : ℝ} {p : Plane}
    (hp : p ∈ convexHull ℝ
      (axisKitePosition lo hi '' (({1, 2, 3} : Finset (Fin 4)) : Set _))) :
    0 ≤ p 0 := by
  have hp' : p ∈ {q : Plane | cartesianX q ∈ Set.Ici (0 : ℝ)} := by
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage cartesianX) hp
    rintro q ⟨v, hv, rfl⟩
    fin_cases v <;> simp [axisKitePosition] at hv ⊢
  exact hp'



noncomputable def thinKiteGlobalHomeomorphFinitePL (δ : ℝ) (hδ : 0 < δ) :
    FinitePLHomeomorphOn (thinKiteGlobalHomeomorph δ hδ) diamondPatch := by
  refine {
    complex := (axisKiteMesh (-2) 2 (by norm_num) (by norm_num)).toPlaneComplex
    support_eq := (axisKiteMesh_support (-2) 2 (by norm_num) (by norm_num)).trans
      axisKitePatch_negTwo_two
    pure := (axisKiteMesh (-2) 2 (by norm_num) (by norm_num)).toPlaneComplex_isPure2
    affineOn := ?_ }
  intro s hs
  obtain ⟨-, t, ht, hst⟩ :=
    (axisKiteMesh (-2) 2 (by norm_num) (by norm_num)).mem_faces_iff.mp hs
  change Finset (Fin 4) at t
  change t ∈ axisKiteTriangles at ht
  have ht' : t = {0, 2, 3} ∨ t = {1, 2, 3} := by
    simpa [axisKiteTriangles] using ht
  rcases ht' with ht' | ht'
  · subst t
    refine ⟨thinKiteLeftAffine δ, fun p hp => ?_⟩
    change thinKiteMap δ p = thinKiteLeftAffine δ p
    apply thinKiteMap_eq_leftAffine
    apply nonpos_zero_of_mem_axisKite_left
    exact convexHull_mono (Set.image_mono hst) hp
  · subst t
    refine ⟨thinKiteRightAffine δ, fun p hp => ?_⟩
    change thinKiteMap δ p = thinKiteRightAffine δ p
    apply thinKiteMap_eq_rightAffine
    apply nonneg_zero_of_mem_axisKite_right
    exact convexHull_mono (Set.image_mono hst) hp

theorem thinKiteGlobalHomeomorph_image (δ : ℝ) (hδ : 0 < δ) :
    thinKiteGlobalHomeomorph δ hδ '' diamondPatch = thinKitePatch δ := by
  rfl

 
noncomputable def thinKiteAmbientHomeomorphFinitePL (δ : ℝ) (hδ : 0 < δ) :
    FinitePLHomeomorphOn (thinKiteAmbientHomeomorph δ hδ) (thinKitePatch δ) := by
  let outer := thinKiteGlobalHomeomorph δ hδ
  let move := diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
    (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
    (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  let Fouter := thinKiteGlobalHomeomorphFinitePL δ hδ
  let Fmove := diamondFanAmbientHomeomorphFinitePL
    (thinKiteSource δ) (thinKiteTarget δ)
    (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
    (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  have houter : outer '' diamondPatch = thinKitePatch δ :=
    thinKiteGlobalHomeomorph_image δ hδ
  have hpull : outer.symm '' thinKitePatch δ = diamondPatch := by
    rw [← houter]
    ext p
    simp
  have hmove : move '' diamondPatch = diamondPatch :=
    diamondFanAmbientHomeomorph_image
      (thinKiteSource δ) (thinKiteTarget δ)
      (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
      (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  let Fpull := Fouter.symm |>.congrSet houter
  let Fmove' := Fmove.congrSet hpull.symm
  let Ffirst := Fpull.trans Fmove'
  have hfirst : (outer.symm.trans move) '' thinKitePatch δ = diamondPatch := by
    change (fun p => move (outer.symm p)) '' thinKitePatch δ = diamondPatch
    rw [← Set.image_image, hpull, hmove]
  let Fouter' := Fouter.congrSet hfirst.symm
  let Ftotal := Ffirst.trans Fouter'
  apply Ftotal.congrHomeomorph
  apply Homeomorph.ext
  intro p
  rfl

theorem thinKiteAmbientHomeomorph_image (δ : ℝ) (hδ : 0 < δ) :
    thinKiteAmbientHomeomorph δ hδ '' thinKitePatch δ = thinKitePatch δ := by
  let outer := thinKiteGlobalHomeomorph δ hδ
  let move := diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
    (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
    (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  have houter : outer '' diamondPatch = thinKitePatch δ :=
    thinKiteGlobalHomeomorph_image δ hδ
  have hpull : outer.symm '' thinKitePatch δ = diamondPatch := by
    rw [← houter]
    ext p
    simp
  have hmove : move '' diamondPatch = diamondPatch :=
    diamondFanAmbientHomeomorph_image
      (thinKiteSource δ) (thinKiteTarget δ)
      (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
      (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  change (fun p => outer (move (outer.symm p))) '' thinKitePatch δ =
    thinKitePatch δ
  rw [← Set.image_image outer (fun p => move (outer.symm p)),
    ← Set.image_image move outer.symm, hpull, hmove, houter]

 
noncomputable def transportedThinKiteHomeomorphFinitePL
    (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) (hδ : 0 < δ) :
    FinitePLHomeomorphOn (transportedThinKiteHomeomorph e δ hδ)
      (transportedThinKitePatch e δ) := by
  let affine := affineEquivHomeomorph e
  let thin := thinKiteAmbientHomeomorph δ hδ
  let Fthin := thinKiteAmbientHomeomorphFinitePL δ hδ
  let Faff := (affineEquivHomeomorphFinitePL e Fthin.complex Fthin.pure).congrSet
    Fthin.support_eq
  have hpull : affine.symm '' (affine '' thinKitePatch δ) = thinKitePatch δ := by
    ext p
    simp [affine]
  have hthin : thin '' thinKitePatch δ = thinKitePatch δ :=
    thinKiteAmbientHomeomorph_image δ hδ
  let Fpull := Faff.symm
  let Fthin' := Fthin.congrSet hpull.symm
  let Ffirst := Fpull.trans Fthin'
  have hfirst : (affine.symm.trans thin) '' (affine '' thinKitePatch δ) =
      thinKitePatch δ := by
    change (fun p => thin (affine.symm p)) '' (affine '' thinKitePatch δ) =
      thinKitePatch δ
    rw [← Set.image_image, hpull, hthin]
  let Faff' := Faff.congrSet hfirst.symm
  let Ftotal := Ffirst.trans Faff'
  have hhome : (affine.symm.trans thin).trans affine =
      transportedThinKiteHomeomorph e δ hδ := by
    apply Homeomorph.ext
    intro p
    rfl
  exact (Ftotal.congrHomeomorph hhome).congrSet rfl

theorem transportedThinKiteHomeomorph_image
    (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) (hδ : 0 < δ) :
    transportedThinKiteHomeomorph e δ hδ '' transportedThinKitePatch e δ =
      transportedThinKitePatch e δ := by
  let affine := affineEquivHomeomorph e
  let thin := thinKiteAmbientHomeomorph δ hδ
  have hpull : affine.symm '' (affine '' thinKitePatch δ) = thinKitePatch δ := by
    ext p
    simp [affine]
  change (fun p => affine (thin (affine.symm p))) '' (affine '' thinKitePatch δ) =
    affine '' thinKitePatch δ
  rw [← Set.image_image affine (fun p => thin (affine.symm p)),
    ← Set.image_image thin affine.symm, hpull,
    thinKiteAmbientHomeomorph_image δ hδ]

 
noncomputable def transportedThinKiteHomeomorphFinitePLOn
    (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) (hδ : 0 < δ)
    (K : PlaneComplex) (hKpure : K.IsPure2) :
    FinitePLHomeomorphOn (transportedThinKiteHomeomorph e δ hδ) K.support :=
  (transportedThinKiteHomeomorphFinitePL e δ hδ).extendByIdentity
    (transportedThinKiteHomeomorph_eqOn_compl e δ hδ) K hKpure

 
noncomputable def transportedThinKiteHomeomorphSymmFinitePLOn
    (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) (hδ : 0 < δ)
    (K : PlaneComplex) (hKpure : K.IsPure2) :
    FinitePLHomeomorphOn (transportedThinKiteHomeomorph e δ hδ).symm K.support := by
  let g := transportedThinKiteHomeomorph e δ hδ
  let P := transportedThinKitePatch e δ
  let F := transportedThinKiteHomeomorphFinitePL e δ hδ
  have himage : g '' P = P := transportedThinKiteHomeomorph_image e δ hδ
  let Finv := F.symm |>.congrSet himage
  have hfixInv : Set.EqOn g.symm id Pᶜ := by
    intro p hp
    apply g.symm_apply_eq.mpr
    exact (transportedThinKiteHomeomorph_eqOn_compl e δ hδ hp).symm
  exact Finv.extendByIdentity hfixInv K hKpure

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.PolygonalJordan -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise


structure PolygonalCircle where
   
  n : ℕ
   
  three_le : 3 ≤ n
   
  vertex : ZMod n → Plane
   
  adjacent_ne : ∀ i, vertex i ≠ vertex (i + 1)
   
  consecutive_inter : ∀ i,
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex (i + 1)) (vertex (i + 2)) =
      {vertex (i + 1)}
   
  nonadjacent_disjoint : ∀ i j, i ≠ j → i ≠ j + 1 → j ≠ i + 1 →
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex j) (vertex (j + 1)) = ∅

namespace PolygonalCircle

variable (J : PolygonalCircle)

instance : NeZero J.n :=
  ⟨by have := J.three_le; omega⟩

 
def edgeSegment (i : ZMod J.n) : Set Plane :=
  segment ℝ (J.vertex i) (J.vertex (i + 1))

 
def NonAdjacentEdges (i j : ZMod J.n) : Prop :=
  i ≠ j ∧ i ≠ j + 1 ∧ j ≠ i + 1

 
def carrier : Set Plane :=
  ⋃ i, J.edgeSegment i

theorem vertex_mem_carrier (i : ZMod J.n) : J.vertex i ∈ J.carrier :=
  Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩


theorem isCompact_edgeSegment (i : ZMod J.n) : IsCompact (J.edgeSegment i) := by
  rw [edgeSegment, ← convexHull_pair]
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)

 
theorem isCompact_carrier : IsCompact J.carrier :=
  isCompact_iUnion J.isCompact_edgeSegment

theorem isClosed_carrier : IsClosed J.carrier :=
  J.isCompact_carrier.isClosed

theorem isClosed_edgeSegment (i : ZMod J.n) : IsClosed (J.edgeSegment i) :=
  (J.isCompact_edgeSegment i).isClosed



noncomputable def mapEmbedding (f : Plane → Plane)
    (hinj : Set.InjOn f J.carrier)
    (hedge : ∀ i : ZMod J.n,
      f '' J.edgeSegment i = segment ℝ (f (J.vertex i)) (f (J.vertex (i + 1)))) :
    PolygonalCircle where
  n := J.n
  three_le := J.three_le
  vertex i := f (J.vertex i)
  adjacent_ne i := by
    intro heq
    exact J.adjacent_ne i
      (hinj (J.vertex_mem_carrier i) (J.vertex_mem_carrier (i + 1)) heq)
  consecutive_inter i := by
    have hedgeNext : f '' J.edgeSegment (i + 1) =
        segment ℝ (f (J.vertex (i + 1))) (f (J.vertex (i + 2))) := by
      simpa only [add_assoc, one_add_one_eq_two] using hedge (i + 1)
    have hsub (k : ZMod J.n) : J.edgeSegment k ⊆ J.carrier := fun x hx =>
      Set.mem_iUnion.mpr ⟨k, hx⟩
    rw [← hedge i, ← hedgeNext, ← hinj.image_inter (hsub i) (hsub (i + 1))]
    have hJ : J.edgeSegment i ∩ J.edgeSegment (i + 1) = {J.vertex (i + 1)} := by
      simpa only [edgeSegment, add_assoc, one_add_one_eq_two] using J.consecutive_inter i
    rw [hJ]
    simp
  nonadjacent_disjoint i j hij hprev hnext := by
    have hsub (k : ZMod J.n) : J.edgeSegment k ⊆ J.carrier := fun x hx =>
      Set.mem_iUnion.mpr ⟨k, hx⟩
    rw [← hedge i, ← hedge j, ← hinj.image_inter (hsub i) (hsub j)]
    have hdis : J.edgeSegment i ∩ J.edgeSegment j = ∅ :=
      J.nonadjacent_disjoint i j hij hprev hnext
    rw [hdis]
    simp

@[simp] theorem mapEmbedding_n (f : Plane → Plane) (hinj : Set.InjOn f J.carrier)
    (hedge : ∀ i : ZMod J.n,
      f '' J.edgeSegment i = segment ℝ (f (J.vertex i)) (f (J.vertex (i + 1)))) :
    (J.mapEmbedding f hinj hedge).n = J.n := rfl

@[simp] theorem mapEmbedding_vertex (f : Plane → Plane) (hinj : Set.InjOn f J.carrier)
    (hedge : ∀ i : ZMod J.n,
      f '' J.edgeSegment i = segment ℝ (f (J.vertex i)) (f (J.vertex (i + 1))))
    (i : ZMod J.n) :
    (J.mapEmbedding f hinj hedge).vertex i = f (J.vertex i) := rfl


noncomputable def mapHomeomorph (h : Plane ≃ₜ Plane)
    (hedge : ∀ i : ZMod J.n,
      h '' J.edgeSegment i = segment ℝ (h (J.vertex i)) (h (J.vertex (i + 1)))) :
    PolygonalCircle where
  n := J.n
  three_le := J.three_le
  vertex i := h (J.vertex i)
  adjacent_ne i := h.injective.ne (J.adjacent_ne i)
  consecutive_inter i := by
    have hedgeNext : h '' J.edgeSegment (i + 1) =
        segment ℝ (h (J.vertex (i + 1))) (h (J.vertex (i + 2))) := by
      simpa only [add_assoc, one_add_one_eq_two] using hedge (i + 1)
    rw [← hedge i, ← hedgeNext, ← Set.image_inter h.injective]
    have hJ : J.edgeSegment i ∩ J.edgeSegment (i + 1) = {J.vertex (i + 1)} := by
      simpa only [edgeSegment, add_assoc, one_add_one_eq_two] using J.consecutive_inter i
    rw [hJ]
    simp
  nonadjacent_disjoint i j hij hprev hnext := by
    rw [← hedge i, ← hedge j, ← Set.image_inter h.injective]
    have hdisjoint : J.edgeSegment i ∩ J.edgeSegment j = ∅ := by
      exact J.nonadjacent_disjoint i j hij hprev hnext
    rw [hdisjoint]
    simp

@[simp] theorem mapHomeomorph_n (h : Plane ≃ₜ Plane)
    (hedge : ∀ i : ZMod J.n,
      h '' J.edgeSegment i = segment ℝ (h (J.vertex i)) (h (J.vertex (i + 1)))) :
    (J.mapHomeomorph h hedge).n = J.n := rfl

@[simp] theorem mapHomeomorph_vertex (h : Plane ≃ₜ Plane)
    (hedge : ∀ i : ZMod J.n,
      h '' J.edgeSegment i = segment ℝ (h (J.vertex i)) (h (J.vertex (i + 1))))
    (i : ZMod J.n) :
    (J.mapHomeomorph h hedge).vertex i = h (J.vertex i) := rfl

theorem mapHomeomorph_edgeSegment (h : Plane ≃ₜ Plane)
    (hedge : ∀ i : ZMod J.n,
      h '' J.edgeSegment i = segment ℝ (h (J.vertex i)) (h (J.vertex (i + 1))))
    (i : ZMod J.n) :
    (J.mapHomeomorph h hedge).edgeSegment i = h '' J.edgeSegment i := by
  exact (hedge i).symm

theorem mapHomeomorph_carrier (h : Plane ≃ₜ Plane)
    (hedge : ∀ i : ZMod J.n,
      h '' J.edgeSegment i = segment ℝ (h (J.vertex i)) (h (J.vertex (i + 1)))) :
    (J.mapHomeomorph h hedge).carrier = h '' J.carrier := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
    rw [J.mapHomeomorph_edgeSegment h hedge i] at hpi
    obtain ⟨q, hqi, rfl⟩ := hpi
    exact ⟨q, Set.mem_iUnion.mpr ⟨i, hqi⟩, rfl⟩
  · rintro p ⟨q, hq, rfl⟩
    obtain ⟨i, hqi⟩ := Set.mem_iUnion.mp hq
    exact Set.mem_iUnion.mpr ⟨i, by
      rw [J.mapHomeomorph_edgeSegment h hedge i]
      exact ⟨q, hqi, rfl⟩⟩

theorem disjoint_edgeSegment_of_nonAdjacent {i j : ZMod J.n}
    (hij : J.NonAdjacentEdges i j) : Disjoint (J.edgeSegment i) (J.edgeSegment j) := by
  rw [Set.disjoint_iff_inter_eq_empty, edgeSegment, edgeSegment]
  exact J.nonadjacent_disjoint i j hij.1 hij.2.1 hij.2.2

private theorem exists_pos_three_mul_lt_of_finite {ι : Type*} [Finite ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 3 * ε < r i := by
  classical
  let := Fintype.ofFinite ι
  set values : Finset ℝ := insert 1 (Finset.univ.image r) with hvalues
  have hvalues_ne : values.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  set rmin : ℝ := values.min' hvalues_ne with hrmin
  have hrmin_pos : 0 < rmin := by
    have hall : ∀ x ∈ values, 0 < x := by
      intro x hx
      simp only [hvalues, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨i, rfl⟩
      · norm_num
      · exact hr i
    exact hall rmin (by rw [hrmin]; exact values.min'_mem hvalues_ne)
  refine ⟨rmin / 4, by positivity, fun i => ?_⟩
  have hmem : r i ∈ values := by
    rw [hvalues]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hle : rmin ≤ r i := by
    rw [hrmin]
    exact Finset.min'_le values _ hmem
  linarith

 
theorem exists_uniform_nonAdjacent_separation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j : ZMod J.n, J.NonAdjacentEdges i j →
      ∀ x ∈ J.edgeSegment i, ∀ y ∈ J.edgeSegment j, 3 * ε < dist x y := by
  classical
  let Pair := {p : ZMod J.n × ZMod J.n // J.NonAdjacentEdges p.1 p.2}
  have hsep : ∀ p : Pair, ∃ r : NNReal, 0 < r ∧
      ∀ x ∈ J.edgeSegment p.val.1, ∀ y ∈ J.edgeSegment p.val.2,
        (r : ENNReal) < edist x y := by
    intro p
    exact Metric.exists_pos_forall_lt_edist (J.isCompact_edgeSegment p.val.1)
      (J.isClosed_edgeSegment p.val.2) (J.disjoint_edgeSegment_of_nonAdjacent p.property)
  let radiusNN : Pair → NNReal := fun p =>
    (hsep p).choose
  have hradius_pos : ∀ p : Pair, 0 < radiusNN p := fun p =>
    (hsep p).choose_spec.1
  have hradius_dist : ∀ p : Pair, ∀ x ∈ J.edgeSegment p.val.1,
      ∀ y ∈ J.edgeSegment p.val.2,
      (radiusNN p : ℝ) < dist x y := by
    intro p x hx y hy
    have h := (hsep p).choose_spec.2 x hx y hy
    simpa [radiusNN, edist_dist] using h
  set radii : Finset ℝ := insert 1 (Finset.univ.image fun p : Pair => (radiusNN p : ℝ))
    with hradii
  have hradii_ne : radii.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  set rmin : ℝ := radii.min' hradii_ne with hrmin
  have hrmin_pos : 0 < rmin := by
    have hall : ∀ r ∈ radii, 0 < r := by
      intro r hr
      simp only [hradii, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr
      rcases hr with rfl | ⟨p, rfl⟩
      · norm_num
      · exact_mod_cast hradius_pos p
    exact hall rmin (by rw [hrmin]; exact radii.min'_mem hradii_ne)
  refine ⟨rmin / 4, by positivity, ?_⟩
  intro i j hij x hx y hy
  let p : Pair := ⟨(i, j), hij⟩
  have hrmem : (radiusNN p : ℝ) ∈ radii := by
    rw [hradii]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
  have hminle : rmin ≤ (radiusNN p : ℝ) := by
    rw [hrmin]
    exact Finset.min'_le radii _ hrmem
  exact lt_of_lt_of_le (by linarith) (hradius_dist p x hx y hy).le


theorem vertex_mem_edgeSegment_iff (i j : ZMod J.n) :
    J.vertex i ∈ J.edgeSegment j ↔ i = j ∨ i = j + 1 := by
  constructor
  · intro hmem
    by_cases hij : i = j
    · exact Or.inl hij
    by_cases hprev : i = j + 1
    · exact Or.inr hprev
    by_cases hnext : j = i + 1
    · have hinter : J.edgeSegment i ∩ J.edgeSegment (i + 1) = {J.vertex (i + 1)} := by
        simpa only [edgeSegment, add_assoc, one_add_one_eq_two] using J.consecutive_inter i
      have hi : J.vertex i ∈ J.edgeSegment i ∩ J.edgeSegment (i + 1) := by
        refine ⟨left_mem_segment ℝ _ _, ?_⟩
        simpa [hnext] using hmem
      rw [hinter] at hi
      exact (J.adjacent_ne i hi).elim
    · have hdisj := J.disjoint_edgeSegment_of_nonAdjacent
          (i := i) (j := j) ⟨hij, hprev, hnext⟩
      exact (Set.disjoint_left.1 hdisj (left_mem_segment ℝ _ _) hmem).elim
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

 
theorem vertex_injective : Function.Injective J.vertex := by
  intro i j hij
  have hmem : J.vertex i ∈ J.edgeSegment j := by
    rw [hij]
    exact left_mem_segment ℝ _ _
  rcases (J.vertex_mem_edgeSegment_iff i j).mp hmem with h | h
  · exact h
  · exfalso
    apply J.adjacent_ne j
    rw [← h]
    exact hij.symm



theorem exists_uniform_nonincident_vertex_edge_separation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j : ZMod J.n, i ≠ j → i ≠ j + 1 →
      ∀ y ∈ J.edgeSegment j, 3 * ε < dist (J.vertex i) y := by
  classical
  let Pair := {p : ZMod J.n × ZMod J.n // p.1 ≠ p.2 ∧ p.1 ≠ p.2 + 1}
  have hdisj : ∀ p : Pair,
      Disjoint ({J.vertex p.val.1} : Set Plane) (J.edgeSegment p.val.2) := by
    intro p
    rw [Set.disjoint_left]
    intro x hx hy
    rw [Set.mem_singleton_iff] at hx
    subst x
    rcases (J.vertex_mem_edgeSegment_iff p.val.1 p.val.2).mp hy with h | h
    · exact p.property.1 h
    · exact p.property.2 h
  have hsep : ∀ p : Pair, ∃ r : NNReal, 0 < r ∧
      ∀ x ∈ ({J.vertex p.val.1} : Set Plane), ∀ y ∈ J.edgeSegment p.val.2,
        (r : ENNReal) < edist x y := fun p =>
    Metric.exists_pos_forall_lt_edist (isCompact_singleton)
      (J.isClosed_edgeSegment p.val.2) (hdisj p)
  let radiusNN : Pair → NNReal := fun p => (hsep p).choose
  have hradius_pos : ∀ p : Pair, 0 < (radiusNN p : ℝ) := by
    intro p
    exact_mod_cast (hsep p).choose_spec.1
  obtain ⟨ε, hε, hεradius⟩ :=
    exists_pos_three_mul_lt_of_finite (fun p : Pair => (radiusNN p : ℝ)) hradius_pos
  refine ⟨ε, hε, ?_⟩
  intro i j hij hprev y hy
  let p : Pair := ⟨(i, j), hij, hprev⟩
  have hdist := (hsep p).choose_spec.2 (J.vertex i) (Set.mem_singleton _) y hy
  have hdist' : (radiusNN p : ℝ) < dist (J.vertex i) y := by
    simpa [radiusNN, edist_dist] using hdist
  exact (hεradius p).trans hdist'

 
theorem exists_uniform_edge_length :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : ZMod J.n, 3 * ε < dist (J.vertex i) (J.vertex (i + 1)) := by
  apply exists_pos_three_mul_lt_of_finite
  intro i
  exact dist_pos.mpr (J.adjacent_ne i)



theorem exists_featureRadius :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ i : ZMod J.n, 12 * ε < dist (J.vertex i) (J.vertex (i + 1))) ∧
      (∀ i j : ZMod J.n, J.NonAdjacentEdges i j →
        ∀ x ∈ J.edgeSegment i, ∀ y ∈ J.edgeSegment j, 12 * ε < dist x y) ∧
      (∀ i j : ZMod J.n, i ≠ j → i ≠ j + 1 →
        ∀ y ∈ J.edgeSegment j, 12 * ε < dist (J.vertex i) y) := by
  obtain ⟨a, ha, haLen⟩ := J.exists_uniform_edge_length
  obtain ⟨b, hb, hbEdge⟩ := J.exists_uniform_nonAdjacent_separation
  obtain ⟨c, hc, hcVertex⟩ := J.exists_uniform_nonincident_vertex_edge_separation
  set ε : ℝ := min a (min b c) / 4 with hε
  have hεpos : 0 < ε := by
    rw [hε]
    positivity
  refine ⟨ε, hεpos, ?_, ?_, ?_⟩
  · intro i
    have hmin : min a (min b c) ≤ a := min_le_left _ _
    have := haLen i
    rw [hε]
    linarith
  · intro i j hij x hx y hy
    have hmin : min a (min b c) ≤ b :=
      (min_le_right a (min b c)).trans (min_le_left b c)
    have := hbEdge i j hij x hx y hy
    rw [hε]
    linarith
  · intro i j hij hprev y hy
    have hmin : min a (min b c) ≤ c :=
      (min_le_right a (min b c)).trans (min_le_right b c)
    have := hcVertex i j hij hprev y hy
    rw [hε]
    linarith



theorem mem_incident_edge_of_mem_carrier_of_dist_lt {r : ℝ}
    (hsep : ∀ i j : ZMod J.n, i ≠ j → i ≠ j + 1 →
      ∀ y ∈ J.edgeSegment j, r < dist (J.vertex i) y)
    {i : ZMod J.n} {x : Plane} (hx : x ∈ J.carrier)
    (hdist : dist (J.vertex i) x < r) :
    x ∈ J.edgeSegment i ∪ J.edgeSegment (i - 1) := by
  rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
  rcases eq_or_ne i j with rfl | hij
  · exact Or.inl hxj
  rcases eq_or_ne i (j + 1) with hprev | hprev
  · right
    have hindex : i - 1 = j := by
      rw [hprev]
      abel
    simpa [hindex] using hxj
  · exact (not_lt_of_ge (hsep i j hij hprev x hxj).le hdist).elim



theorem ball_inter_carrier_eq_incident_edges {r : ℝ}
    (hsep : ∀ i j : ZMod J.n, i ≠ j → i ≠ j + 1 →
      ∀ y ∈ J.edgeSegment j, r < dist (J.vertex i) y)
    (i : ZMod J.n) :
    Metric.ball (J.vertex i) r ∩ J.carrier =
      Metric.ball (J.vertex i) r ∩ (J.edgeSegment i ∪ J.edgeSegment (i - 1)) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxball, hxcarrier⟩
    refine ⟨hxball, J.mem_incident_edge_of_mem_carrier_of_dist_lt hsep hxcarrier ?_⟩
    simpa only [Metric.mem_ball, dist_comm] using hxball
  · rintro x ⟨hxball, hxedge | hxedge⟩
    · exact ⟨hxball, Set.mem_iUnion.mpr ⟨i, hxedge⟩⟩
    · exact ⟨hxball, Set.mem_iUnion.mpr ⟨i - 1, hxedge⟩⟩


noncomputable def openAngularSector (a b : Circle) (r : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ =>
    (p.1 : ℂ) * (Circle.exp (a.val.arg + p.2 * a.angleDiff b) : ℂ)) ''
      (Set.Ioo 0 r ×ˢ Set.Ioo 0 1)

 
theorem isPathConnected_openAngularSector (a b : Circle) {r : ℝ}
    (hr : 0 < r) : IsPathConnected (openAngularSector a b r) := by
  have hdomain : IsPathConnected (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (0 : ℝ) 1) := by
    apply ((convex_Ioo (0 : ℝ) r).prod (convex_Ioo (0 : ℝ) 1)).isPathConnected
    exact ⟨(r / 2, 1 / 2), by constructor <;> constructor <;> linarith⟩
  apply hdomain.image
  fun_prop

 
theorem norm_openAngularSector_param (a b : Circle) {r : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo 0 r ×ˢ Set.Ioo 0 1) :
    ‖(p.1 : ℂ) * (Circle.exp (a.val.arg + p.2 * a.angleDiff b) : ℂ)‖ = p.1 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp.1.1]

 
theorem openAngularSector_subset_puncturedBall (a b : Circle) {r : ℝ} :
    openAngularSector a b r ⊆ Metric.ball (0 : ℂ) r \ {0} := by
  rintro z ⟨p, hp, rfl⟩
  have hnorm := norm_openAngularSector_param a b hp
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact hp.1.2
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    have hzero : ‖((p.1 : ℂ) *
        (Circle.exp (a.val.arg + p.2 * a.angleDiff b) : ℂ))‖ = 0 := by
      simpa only [norm_zero] using congrArg norm hz
    rw [hnorm] at hzero
    linarith [hp.1.1]

 
theorem angularSector_param_mem_closure (a b : Circle) {r : ℝ} (hr : 0 < r)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc 0 r ×ˢ Set.Icc 0 1) :
    (p.1 : ℂ) * (Circle.exp (a.val.arg + p.2 * a.angleDiff b) : ℂ) ∈
      closure (openAngularSector a b r) := by
  let f : ℝ × ℝ → ℂ := fun q =>
    (q.1 : ℂ) * (Circle.exp (a.val.arg + q.2 * a.angleDiff b) : ℂ)
  have hf : Continuous f := by unfold f; fun_prop
  have hpclosure : p ∈ closure (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioo (a := (0 : ℝ)) (b := r) hr.ne,
      closure_Ioo (a := (0 : ℝ)) (b := 1) zero_ne_one]
    exact hp
  exact image_closure_subset_closure_image hf ⟨p, hpclosure, rfl⟩

 
theorem sourceRadialRay_mem_closure_openAngularSector (a b : Circle) {r radius : ℝ}
    (hr : 0 < r) (hradius : radius ∈ Set.Icc 0 r) :
    (radius : ℂ) * (a : ℂ) ∈ closure (openAngularSector a b r) := by
  have h := angularSector_param_mem_closure a b hr
    (p := (radius, 0)) ⟨hradius, le_rfl, zero_le_one⟩
  simpa only [Prod.fst, Prod.snd, zero_mul, add_zero, Circle.exp_arg] using h

 
theorem targetRadialRay_mem_closure_openAngularSector (a b : Circle) {r radius : ℝ}
    (hr : 0 < r) (hradius : radius ∈ Set.Icc 0 r) :
    (radius : ℂ) * (b : ℂ) ∈ closure (openAngularSector a b r) := by
  have h := angularSector_param_mem_closure a b hr
    (p := (radius, 1)) ⟨hradius, zero_le_one, le_rfl⟩
  have hab : Circle.exp (a.val.arg + 1 * a.angleDiff b) = b := by
    rw [one_mul, Circle.exp_add, Circle.exp_arg, mul_comm, Circle.exp_angleDiff_mul]
  simpa only [Prod.fst, Prod.snd, hab] using h

 
noncomputable def complexDirection (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, by
    apply mem_sphere_zero_iff_norm.2
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hz), div_self (norm_ne_zero_iff.mpr hz)]⟩

@[simp] theorem coe_complexDirection (z : ℂ) (hz : z ≠ 0) :
    (complexDirection z hz : ℂ) = z / ‖z‖ := rfl

 
theorem norm_mul_complexDirection (z : ℂ) (hz : z ≠ 0) :
    (‖z‖ : ℂ) * (complexDirection z hz : ℂ) = z := by
  rw [coe_complexDirection]
  field_simp [norm_ne_zero_iff.mpr hz]

 
def openRadialRay (a : Circle) (r : ℝ) : Set ℂ :=
  (fun ρ : ℝ => (ρ : ℂ) * (a : ℂ)) '' Set.Ioo 0 r

theorem mem_openAngularSector_of_direction_eq_path {a b : Circle} {r : ℝ} {z : ℂ}
    (hz : z ≠ 0) (hzr : ‖z‖ < r) {t : unitInterval} (ht0 : 0 < t) (ht1 : t < 1)
    (hdir : complexDirection z hz = Circle.path a b t) :
    z ∈ openAngularSector a b r := by
  refine ⟨(‖z‖, (t : ℝ)), ?_, ?_⟩
  · refine ⟨⟨norm_pos_iff.mpr hz, hzr⟩, ?_⟩
    constructor
    · exact_mod_cast ht0
    · exact_mod_cast ht1
  have hpath : Circle.exp (a.val.arg + (t : ℝ) * a.angleDiff b) = Circle.path a b t := by
    rw [Circle.path_apply]
    congr 1
    simp only [Path.segment_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      smul_eq_mul]
    ring
  change (‖z‖ : ℂ) * (Circle.exp (a.val.arg + (t : ℝ) * a.angleDiff b) : ℂ) = z
  rw [congrArg (fun q : Circle => (q : ℂ)) hpath,
    ← congrArg (fun q : Circle => (q : ℂ)) hdir]
  exact norm_mul_complexDirection z hz

theorem mem_openRadialRay_of_direction_eq {a : Circle} {r : ℝ} {z : ℂ}
    (hz : z ≠ 0) (hzr : ‖z‖ < r) (hdir : complexDirection z hz = a) :
    z ∈ openRadialRay a r := by
  refine ⟨‖z‖, ⟨norm_pos_iff.mpr hz, hzr⟩, ?_⟩
  calc
    (‖z‖ : ℂ) * (a : ℂ) =
        (‖z‖ : ℂ) * (complexDirection z hz : ℂ) := by rw [hdir]
    _ = z := norm_mul_complexDirection z hz

 
theorem puncturedBall_subset_twoSectors_union_rays {a b : Circle} (hab : a ≠ b) {r : ℝ} :
    Metric.ball (0 : ℂ) r \ {0} ⊆
      openAngularSector a b r ∪ openAngularSector b a r ∪
        openRadialRay a r ∪ openRadialRay b r := by
  rintro z ⟨hzball, hz0⟩
  rw [Set.mem_singleton_iff] at hz0
  have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hzball
  let d : Circle := complexDirection z hz0
  have hd : d ∈ Set.range (Circle.path a b) ∪ Set.range (Circle.path b a) := by
    rw [Circle.range_path_union_range_path hab]
    trivial
  rcases hd with ⟨t, ht⟩ | ⟨t, ht⟩
  · by_cases ht0 : t = 0
    · apply Or.inl; apply Or.inr
      apply mem_openRadialRay_of_direction_eq hz0 hzr
      dsimp [d] at ht
      rw [ht0, (Circle.path a b).source] at ht
      exact ht.symm
    by_cases ht1 : t = 1
    · apply Or.inr
      apply mem_openRadialRay_of_direction_eq hz0 hzr
      dsimp [d] at ht
      rw [ht1, (Circle.path a b).target] at ht
      exact ht.symm
    · apply Or.inl; apply Or.inl; apply Or.inl
      apply mem_openAngularSector_of_direction_eq_path hz0 hzr
      · exact lt_of_le_of_ne t.property.1 (Ne.symm ht0)
      · exact lt_of_le_of_ne t.property.2 ht1
      · exact ht.symm
  · by_cases ht0 : t = 0
    · apply Or.inr
      apply mem_openRadialRay_of_direction_eq hz0 hzr
      dsimp [d] at ht
      rw [ht0, (Circle.path b a).source] at ht
      exact ht.symm
    by_cases ht1 : t = 1
    · apply Or.inl; apply Or.inr
      apply mem_openRadialRay_of_direction_eq hz0 hzr
      dsimp [d] at ht
      rw [ht1, (Circle.path b a).target] at ht
      exact ht.symm
    · apply Or.inl; apply Or.inl; apply Or.inr
      apply mem_openAngularSector_of_direction_eq_path hz0 hzr
      · exact lt_of_le_of_ne t.property.1 (Ne.symm ht0)
      · exact lt_of_le_of_ne t.property.2 ht1
      · exact ht.symm

 
noncomputable def planeComplexEquiv : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

theorem norm_planeComplexEquiv (x : Plane) : ‖planeComplexEquiv x‖ = ‖x‖ :=
  planeComplexEquiv.norm_map x

 
theorem normalized_eq_of_complexDirection_eq {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0)
    (hdir : complexDirection (planeComplexEquiv u)
        (by simpa using planeComplexEquiv.injective.ne hu) =
      complexDirection (planeComplexEquiv v)
        (by simpa using planeComplexEquiv.injective.ne hv)) :
    ‖u‖⁻¹ • u = ‖v‖⁻¹ • v := by
  apply (planeComplexEquiv : Plane ≃ₗᵢ[ℝ] ℂ).injective
  have hcoe := congrArg (fun q : Circle => (q : ℂ)) hdir
  simpa [coe_complexDirection, map_smul, norm_planeComplexEquiv, div_eq_inv_mul,
    Complex.real_smul] using hcoe



theorem exists_nonzero_mem_segments_of_normalized_eq {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0)
    (hdir : ‖u‖⁻¹ • u = ‖v‖⁻¹ • v) :
    ∃ q : Plane, q ≠ 0 ∧ q ∈ segment ℝ 0 u ∧ q ∈ segment ℝ 0 v := by
  set ρ : ℝ := min ‖u‖ ‖v‖ / 2 with hρ
  have huNorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvNorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hρu : ρ / ‖u‖ ≤ 1 := by
    rw [div_le_one huNorm]
    rw [hρ]
    linarith [min_le_left ‖u‖ ‖v‖]
  have hρv : ρ / ‖v‖ ≤ 1 := by
    rw [div_le_one hvNorm]
    rw [hρ]
    linarith [min_le_right ‖u‖ ‖v‖]
  set q : Plane := ρ • (‖u‖⁻¹ • u) with hq
  have hqne : q ≠ 0 := by
    rw [hq, smul_smul]
    exact smul_ne_zero (mul_ne_zero hρpos.ne' (inv_ne_zero huNorm.ne')) hu
  refine ⟨q, hqne, ?_, ?_⟩
  · rw [segment_eq_image]
    refine ⟨ρ / ‖u‖, ⟨div_nonneg hρpos.le huNorm.le, hρu⟩, ?_⟩
    simp only [smul_zero, zero_add]
    rw [hq, smul_smul]
    congr 1
  · rw [segment_eq_image]
    refine ⟨ρ / ‖v‖, ⟨div_nonneg hρpos.le hvNorm.le, hρv⟩, ?_⟩
    simp only [smul_zero, zero_add]
    rw [hq, hdir, smul_smul]
    congr 1

 
theorem add_mem_segment_of_mem_segment_zero {p u q : Plane} (hq : q ∈ segment ℝ 0 u) :
    p + q ∈ segment ℝ p (p + u) := by
  rcases hq with ⟨a, b, ha, hb, hab, hq⟩
  refine ⟨a, b, ha, hb, hab, ?_⟩
  have hq' : b • u = q := by simpa using hq
  rw [← hq']
  rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]

 
def outgoingVector (i : ZMod J.n) : Plane :=
  J.vertex (i + 1) - J.vertex i

 
def incomingRayVector (i : ZMod J.n) : Plane :=
  J.vertex (i - 1) - J.vertex i

theorem outgoingVector_ne_zero (i : ZMod J.n) : J.outgoingVector i ≠ 0 := by
  rw [outgoingVector, sub_ne_zero]
  exact (J.adjacent_ne i).symm

theorem incomingRayVector_ne_zero (i : ZMod J.n) : J.incomingRayVector i ≠ 0 := by
  rw [incomingRayVector, sub_ne_zero]
  have h := J.adjacent_ne (i - 1)
  simpa only [sub_add_cancel] using h

 
theorem incident_complexDirections_ne (i : ZMod J.n) :
    complexDirection (planeComplexEquiv (J.outgoingVector i))
        (by simpa using planeComplexEquiv.injective.ne (J.outgoingVector_ne_zero i)) ≠
      complexDirection (planeComplexEquiv (J.incomingRayVector i))
        (by simpa using planeComplexEquiv.injective.ne (J.incomingRayVector_ne_zero i)) := by
  intro hdir
  have hnormalized := normalized_eq_of_complexDirection_eq
    (J.outgoingVector_ne_zero i) (J.incomingRayVector_ne_zero i) hdir
  obtain ⟨q, hqne, hqout, hqin⟩ := exists_nonzero_mem_segments_of_normalized_eq
    (J.outgoingVector_ne_zero i) (J.incomingRayVector_ne_zero i) hnormalized
  set x : Plane := J.vertex i + q with hx
  have hxout : x ∈ J.edgeSegment i := by
    have := add_mem_segment_of_mem_segment_zero (p := J.vertex i) hqout
    rw [hx, edgeSegment]
    simpa [outgoingVector] using this
  have hxin : x ∈ J.edgeSegment (i - 1) := by
    have := add_mem_segment_of_mem_segment_zero (p := J.vertex i) hqin
    rw [edgeSegment, segment_symm]
    rw [hx]
    simpa [incomingRayVector] using this
  have hinter : J.edgeSegment (i - 1) ∩ J.edgeSegment i = {J.vertex i} := by
    have hidx : i - 1 + 2 = i + 1 := by ring
    simpa only [edgeSegment, sub_add_cancel, hidx] using J.consecutive_inter (i - 1)
  have hxvertex : x = J.vertex i := by
    have hxinter : x ∈ J.edgeSegment (i - 1) ∩ J.edgeSegment i := ⟨hxin, hxout⟩
    rw [hinter] at hxinter
    exact hxinter
  apply hqne
  apply add_left_cancel (a := J.vertex i)
  simpa only [add_zero] using hx.symm.trans hxvertex

@[simp] theorem complexDirection_pos_mul_circle (ρ : ℝ) (hρ : 0 < ρ) (a : Circle) :
    complexDirection ((ρ : ℂ) * (a : ℂ))
        (mul_ne_zero (by exact_mod_cast hρ.ne') a.coe_ne_zero) = a := by
  apply Circle.ext
  rw [coe_complexDirection, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hρ]
  field_simp [hρ.ne']

 
theorem direction_ne_boundary_of_mem_openAngularSector {a b : Circle} (hab : a ≠ b) {r : ℝ}
    {z : ℂ} (hz : z ∈ openAngularSector a b r) :
    complexDirection z
        ((openAngularSector_subset_puncturedBall a b hz).2 ∘ Set.mem_singleton_iff.mpr) ≠ a ∧
      complexDirection z
        ((openAngularSector_subset_puncturedBall a b hz).2 ∘ Set.mem_singleton_iff.mpr) ≠ b := by
  rcases hz with ⟨p, hp, rfl⟩
  let t : unitInterval := ⟨p.2, hp.2.1.le, hp.2.2.le⟩
  have ht0 : t ≠ 0 := by
    intro ht
    have := congrArg Subtype.val ht
    change p.2 = 0 at this
    linarith [hp.2.1]
  have ht1 : t ≠ 1 := by
    intro ht
    have := congrArg Subtype.val ht
    change p.2 = 1 at this
    linarith [hp.2.2]
  have hpath : Circle.exp (a.val.arg + p.2 * a.angleDiff b) = Circle.path a b t := by
    rw [Circle.path_apply]
    congr 1
    simp only [Path.segment_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      smul_eq_mul, t]
    ring
  have hdir : complexDirection
      ((p.1 : ℂ) * (Circle.exp (a.val.arg + p.2 * a.angleDiff b) : ℂ))
      (mul_ne_zero (by exact_mod_cast hp.1.1.ne') (Circle.exp _).coe_ne_zero) =
      Circle.path a b t := by
    rw [complexDirection_pos_mul_circle p.1 hp.1.1, hpath]
  constructor
  · intro ha
    rw [hdir] at ha
    have := (Circle.path_injective_of_ne hab) (ha.trans (Circle.path a b).source.symm)
    exact ht0 this
  · intro hb
    rw [hdir] at hb
    have := (Circle.path_injective_of_ne hab) (hb.trans (Circle.path a b).target.symm)
    exact ht1 this

 
theorem pos_rotation_mem_openAngularSector {a b : Circle} {radius bound θ : ℝ}
    (hθ : 0 < θ) (hδ : θ < a.angleDiff b) (hradius : 0 < radius)
    (hrbound : radius < bound) :
    (radius : ℂ) * ((Circle.exp θ : Circle) : ℂ) * (a : ℂ) ∈
      openAngularSector a b bound := by
  set t : ℝ := θ / a.angleDiff b with ht
  have hδpos : 0 < a.angleDiff b := lt_of_lt_of_le hθ hδ.le
  have ht0 : 0 < t := div_pos hθ hδpos
  have ht1 : t < 1 := (div_lt_one hδpos).mpr hδ
  refine ⟨(radius, t), ⟨⟨hradius, hrbound⟩, ⟨ht0, ht1⟩⟩, ?_⟩
  change (radius : ℂ) * (Circle.exp (a.val.arg + t * a.angleDiff b) : ℂ) =
    (radius : ℂ) * (Circle.exp θ : ℂ) * (a : ℂ)
  have hangle : a.val.arg + t * a.angleDiff b = θ + a.val.arg := by
    rw [ht]
    field_simp [hδpos.ne']
    ring
  have hcircle : Circle.exp (a.val.arg + t * a.angleDiff b) = Circle.exp θ * a := by
    rw [hangle, Circle.exp_add, Circle.exp_arg]
  rw [congrArg (fun q : Circle => (q : ℂ)) hcircle, Circle.coe_mul]
  ring

 
theorem neg_rotation_mem_openAngularSector {a b : Circle} {radius bound θ : ℝ}
    (hθ : 0 < θ) (hδ : θ < a.angleDiff b) (hradius : 0 < radius)
    (hrbound : radius < bound) :
    (radius : ℂ) * ((Circle.exp (-θ) : Circle) : ℂ) * (b : ℂ) ∈
      openAngularSector a b bound := by
  set t : ℝ := 1 - θ / a.angleDiff b with ht
  have hab : a ≠ b := by
    intro heq
    subst b
    have : θ < 0 := by simpa [Circle.angleDiff] using hδ
    linarith
  have hδab : 0 < a.angleDiff b := Circle.angleDiff_pos hab
  have ht0 : 0 < t := by rw [ht]; exact sub_pos.mpr ((div_lt_one hδab).mpr hδ)
  have ht1 : t < 1 := by rw [ht]; exact sub_lt_self _ (div_pos hθ hδab)
  refine ⟨(radius, t), ⟨⟨hradius, hrbound⟩, ⟨ht0, ht1⟩⟩, ?_⟩
  change (radius : ℂ) * (Circle.exp (a.val.arg + t * a.angleDiff b) : ℂ) =
    (radius : ℂ) * (Circle.exp (-θ) : ℂ) * (b : ℂ)
  have hangle : a.val.arg + t * a.angleDiff b =
      -θ + (a.angleDiff b + a.val.arg) := by
    rw [ht]
    field_simp [hδab.ne']
    ring
  have hcircle : Circle.exp (a.val.arg + t * a.angleDiff b) = Circle.exp (-θ) * b := by
    rw [hangle, Circle.exp_add, Circle.exp_add, Circle.exp_arg,
      Circle.exp_angleDiff_mul]
  rw [congrArg (fun q : Circle => (q : ℂ)) hcircle, Circle.coe_mul]
  ring

theorem ofReal_mul_circle_exp_re (radius θ : ℝ) :
    ((radius : ℂ) * (Circle.exp θ : ℂ)).re = radius * Real.cos θ := by
  simp only [Circle.coe_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

theorem ofReal_mul_circle_exp_im (radius θ : ℝ) :
    ((radius : ℂ) * (Circle.exp θ : ℂ)).im = radius * Real.sin θ := by
  simp only [Circle.coe_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]

 
theorem complexDirection_sub_eq_of_mem_segment {p q x : Plane} (hpq : p ≠ q)
    (hx : x ∈ segment ℝ p q) (hxp : x ≠ p) :
    complexDirection (planeComplexEquiv (x - p))
        (by
          intro h
          apply hxp
          rw [← sub_eq_zero]
          apply planeComplexEquiv.injective
          simpa using h) =
      complexDirection (planeComplexEquiv (q - p))
        (by
          intro h
          apply hpq.symm
          rw [← sub_eq_zero]
          apply planeComplexEquiv.injective
          simpa using h) := by
  rcases hx with ⟨a, b, ha, hb, hab, hx⟩
  have hbpos : 0 < b := by
    have hbne : b ≠ 0 := by
      intro hb0
      have ha1 : a = 1 := by linarith
      apply hxp
      rw [← hx, hb0, ha1, one_smul, zero_smul, add_zero]
    exact lt_of_le_of_ne hb hbne.symm
  have hsub : x - p = b • (q - p) := by
    rw [← hx]
    have haeq : a = 1 - b := by linarith
    rw [haeq]
    module
  have hmap : planeComplexEquiv (x - p) =
      (b : ℂ) * planeComplexEquiv (q - p) := by
    rw [hsub, map_smul, Complex.real_smul]
  apply Circle.ext
  rw [coe_complexDirection, coe_complexDirection, hmap, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hbpos]
  field_simp [hbpos.ne', norm_ne_zero_iff.mpr (by
    intro hzero
    apply hpq.symm
    rw [← sub_eq_zero]
    exact planeComplexEquiv.injective (by simpa using hzero))]
  rw [Complex.ofReal_mul]
  ring

 
noncomputable def outgoingDirection (i : ZMod J.n) : Circle :=
  complexDirection (planeComplexEquiv (J.outgoingVector i))
    (by simpa using planeComplexEquiv.injective.ne (J.outgoingVector_ne_zero i))

 
noncomputable def incomingRayDirection (i : ZMod J.n) : Circle :=
  complexDirection (planeComplexEquiv (J.incomingRayVector i))
    (by simpa using planeComplexEquiv.injective.ne (J.incomingRayVector_ne_zero i))

theorem outgoingDirection_ne_incomingRayDirection (i : ZMod J.n) :
    J.outgoingDirection i ≠ J.incomingRayDirection i :=
  J.incident_complexDirections_ne i



theorem coe_incomingRayDirection_add_one (i : ZMod J.n) :
    (J.incomingRayDirection (i + 1) : ℂ) = -(J.outgoingDirection i : ℂ) := by
  rw [incomingRayDirection, outgoingDirection, coe_complexDirection,
    coe_complexDirection]
  have hv : J.incomingRayVector (i + 1) = -J.outgoingVector i := by
    simp only [incomingRayVector, outgoingVector, add_sub_cancel_right]
    abel
  rw [hv, map_neg, norm_neg]
  ring

 
noncomputable def vertexForwardSector (i : ZMod J.n) (r : ℝ) : Set Plane :=
  (fun z : ℂ => J.vertex i + planeComplexEquiv.symm z) ''
    openAngularSector (J.outgoingDirection i) (J.incomingRayDirection i) r

 
noncomputable def vertexBackwardSector (i : ZMod J.n) (r : ℝ) : Set Plane :=
  (fun z : ℂ => J.vertex i + planeComplexEquiv.symm z) ''
    openAngularSector (J.incomingRayDirection i) (J.outgoingDirection i) r

theorem isPathConnected_vertexForwardSector (i : ZMod J.n) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (J.vertexForwardSector i r) := by
  apply (isPathConnected_openAngularSector _ _ hr).image
  fun_prop

theorem isPathConnected_vertexBackwardSector (i : ZMod J.n) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (J.vertexBackwardSector i r) := by
  apply (isPathConnected_openAngularSector _ _ hr).image
  fun_prop

 
theorem outgoingRay_mem_closure_vertexSectors (i : ZMod J.n) {r radius : ℝ}
    (hr : 0 < r) (hradius : radius ∈ Set.Icc 0 r) :
    J.vertex i + planeComplexEquiv.symm
        ((radius : ℂ) * (J.outgoingDirection i : ℂ)) ∈
          closure (J.vertexForwardSector i r) ∩ closure (J.vertexBackwardSector i r) := by
  constructor
  · apply image_closure_subset_closure_image (by fun_prop)
    exact ⟨_, sourceRadialRay_mem_closure_openAngularSector _ _ hr hradius, rfl⟩
  · apply image_closure_subset_closure_image (by fun_prop)
    exact ⟨_, targetRadialRay_mem_closure_openAngularSector _ _ hr hradius, rfl⟩

 
theorem incomingRay_mem_closure_vertexSectors (i : ZMod J.n) {r radius : ℝ}
    (hr : 0 < r) (hradius : radius ∈ Set.Icc 0 r) :
    J.vertex i + planeComplexEquiv.symm
        ((radius : ℂ) * (J.incomingRayDirection i : ℂ)) ∈
          closure (J.vertexForwardSector i r) ∩ closure (J.vertexBackwardSector i r) := by
  constructor
  · apply image_closure_subset_closure_image (by fun_prop)
    exact ⟨_, targetRadialRay_mem_closure_openAngularSector _ _ hr hradius, rfl⟩
  · apply image_closure_subset_closure_image (by fun_prop)
    exact ⟨_, sourceRadialRay_mem_closure_openAngularSector _ _ hr hradius, rfl⟩



theorem vertexForwardSector_subset_ball_diff_carrier {r : ℝ}
    (hsep : ∀ i j : ZMod J.n, i ≠ j → i ≠ j + 1 →
      ∀ y ∈ J.edgeSegment j, r < dist (J.vertex i) y)
    (i : ZMod J.n) :
    J.vertexForwardSector i r ⊆ Metric.ball (J.vertex i) r \ J.carrier := by
  rintro x ⟨z, hzsector, rfl⟩
  have hzpunctured := openAngularSector_subset_puncturedBall
    (J.outgoingDirection i) (J.incomingRayDirection i) hzsector
  have hz0 : z ≠ 0 := by
    intro hz
    apply hzpunctured.2
    simp [hz]
  have hball : J.vertex i + planeComplexEquiv.symm z ∈ Metric.ball (J.vertex i) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using hzpunctured.1
  refine ⟨hball, ?_⟩
  intro hcarrier
  have hincident := J.mem_incident_edge_of_mem_carrier_of_dist_lt hsep hcarrier
    (by simpa only [Metric.mem_ball, dist_comm] using hball)
  have hneVertex : J.vertex i + planeComplexEquiv.symm z ≠ J.vertex i := by
    intro heq
    apply hz0
    have hzero : planeComplexEquiv.symm z = 0 := by
      apply add_left_cancel (a := J.vertex i)
      simpa using heq
    apply planeComplexEquiv.symm.injective
    simpa using hzero
  have hboundary := direction_ne_boundary_of_mem_openAngularSector
    (J.outgoingDirection_ne_incomingRayDirection i) hzsector
  rcases hincident with hout | hin
  · apply hboundary.1
    have hdir := complexDirection_sub_eq_of_mem_segment (J.adjacent_ne i) hout hneVertex
    simpa only [outgoingDirection, outgoingVector, add_sub_cancel_left,
      planeComplexEquiv.apply_symm_apply] using hdir
  · apply hboundary.2
    rw [edgeSegment, segment_symm] at hin
    have hin' : J.vertex i + planeComplexEquiv.symm z ∈
        segment ℝ (J.vertex i) (J.vertex (i - 1)) := by
      simpa only [sub_add_cancel] using hin
    have hpq : J.vertex i ≠ J.vertex (i - 1) := by
      have h := J.adjacent_ne (i - 1)
      simpa only [sub_add_cancel] using h.symm
    have hdir := complexDirection_sub_eq_of_mem_segment hpq hin' hneVertex
    simpa only [incomingRayDirection, incomingRayVector, add_sub_cancel_left,
      planeComplexEquiv.apply_symm_apply] using hdir

theorem vertexBackwardSector_subset_ball_diff_carrier {r : ℝ}
    (hsep : ∀ i j : ZMod J.n, i ≠ j → i ≠ j + 1 →
      ∀ y ∈ J.edgeSegment j, r < dist (J.vertex i) y)
    (i : ZMod J.n) :
    J.vertexBackwardSector i r ⊆ Metric.ball (J.vertex i) r \ J.carrier := by
  rintro x ⟨z, hzsector, rfl⟩
  have hzpunctured := openAngularSector_subset_puncturedBall
    (J.incomingRayDirection i) (J.outgoingDirection i) hzsector
  have hz0 : z ≠ 0 := by
    intro hz
    apply hzpunctured.2
    simp [hz]
  have hball : J.vertex i + planeComplexEquiv.symm z ∈ Metric.ball (J.vertex i) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using hzpunctured.1
  refine ⟨hball, ?_⟩
  intro hcarrier
  have hincident := J.mem_incident_edge_of_mem_carrier_of_dist_lt hsep hcarrier
    (by simpa only [Metric.mem_ball, dist_comm] using hball)
  have hneVertex : J.vertex i + planeComplexEquiv.symm z ≠ J.vertex i := by
    intro heq
    apply hz0
    have hzero : planeComplexEquiv.symm z = 0 := by
      apply add_left_cancel (a := J.vertex i)
      simpa using heq
    apply planeComplexEquiv.symm.injective
    simpa using hzero
  have hboundary := direction_ne_boundary_of_mem_openAngularSector
    (J.outgoingDirection_ne_incomingRayDirection i).symm hzsector
  rcases hincident with hout | hin
  · apply hboundary.2
    have hdir := complexDirection_sub_eq_of_mem_segment (J.adjacent_ne i) hout hneVertex
    simpa only [outgoingDirection, outgoingVector, add_sub_cancel_left,
      planeComplexEquiv.apply_symm_apply] using hdir
  · apply hboundary.1
    rw [edgeSegment, segment_symm] at hin
    have hin' : J.vertex i + planeComplexEquiv.symm z ∈
        segment ℝ (J.vertex i) (J.vertex (i - 1)) := by
      simpa only [sub_add_cancel] using hin
    have hpq : J.vertex i ≠ J.vertex (i - 1) := by
      have h := J.adjacent_ne (i - 1)
      simpa only [sub_add_cancel] using h.symm
    have hdir := complexDirection_sub_eq_of_mem_segment hpq hin' hneVertex
    simpa only [incomingRayDirection, incomingRayVector, add_sub_cancel_left,
      planeComplexEquiv.apply_symm_apply] using hdir



theorem vertex_add_symm_mem_segment_of_mem_openRadialRay {p u : Plane} (hu : u ≠ 0)
    {r : ℝ} (hr : r ≤ ‖u‖) {z : ℂ}
    (hz : z ∈ openRadialRay
      (complexDirection (planeComplexEquiv u)
        (by simpa using planeComplexEquiv.injective.ne hu)) r) :
    p + planeComplexEquiv.symm z ∈ segment ℝ p (p + u) := by
  rcases hz with ⟨ρ, hρ, rfl⟩
  have huNorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hcoef : ρ / ‖u‖ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hρ.1.le huNorm.le, (div_le_one huNorm).mpr ?_⟩
    exact hρ.2.le.trans hr
  have hsymm : planeComplexEquiv.symm
      ((ρ : ℂ) * (complexDirection (planeComplexEquiv u)
        (by simpa using planeComplexEquiv.injective.ne hu) : ℂ)) = (ρ / ‖u‖) • u := by
    apply planeComplexEquiv.injective
    rw [planeComplexEquiv.apply_symm_apply, map_smul, Complex.real_smul,
      coe_complexDirection, norm_planeComplexEquiv, Complex.ofReal_div]
    field_simp [huNorm.ne']
  apply add_mem_segment_of_mem_segment_zero
  rw [segment_eq_image]
  refine ⟨ρ / ‖u‖, hcoef, ?_⟩
  simp only [smul_zero, zero_add, hsymm]

 
theorem ball_diff_carrier_eq_vertexSectors {r : ℝ}
    (hsep : ∀ i j : ZMod J.n, i ≠ j → i ≠ j + 1 →
      ∀ y ∈ J.edgeSegment j, r < dist (J.vertex i) y)
    (hlen : ∀ i : ZMod J.n, r < dist (J.vertex i) (J.vertex (i + 1)))
    (i : ZMod J.n) :
    Metric.ball (J.vertex i) r \ J.carrier =
      J.vertexForwardSector i r ∪ J.vertexBackwardSector i r := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxball, hxcarrier⟩
    have hxne : x ≠ J.vertex i := fun h => hxcarrier (h ▸ J.vertex_mem_carrier i)
    set z : ℂ := planeComplexEquiv (x - J.vertex i) with hz
    have hz0 : z ≠ 0 := by
      intro hzero
      apply hxne
      rw [← sub_eq_zero]
      apply planeComplexEquiv.injective
      simpa [hz] using hzero
    have hzr : ‖z‖ < r := by
      rw [hz, norm_planeComplexEquiv]
      simpa only [Metric.mem_ball, dist_eq_norm] using hxball
    have hzpunctured : z ∈ Metric.ball (0 : ℂ) r \ {0} := by
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right] using hzr
      · simpa [Set.mem_singleton_iff] using hz0
    have hcover := puncturedBall_subset_twoSectors_union_rays
      (J.outgoingDirection_ne_incomingRayDirection i) hzpunctured
    rcases hcover with ((hforward | hbackward) | hout) | hin
    · left
      refine ⟨z, hforward, ?_⟩
      change J.vertex i + planeComplexEquiv.symm z = x
      rw [hz, planeComplexEquiv.symm_apply_apply]
      abel
    · right
      refine ⟨z, hbackward, ?_⟩
      change J.vertex i + planeComplexEquiv.symm z = x
      rw [hz, planeComplexEquiv.symm_apply_apply]
      abel
    · exfalso
      apply hxcarrier
      have hrout : r ≤ ‖J.outgoingVector i‖ := by
        have : r < ‖J.outgoingVector i‖ := by
          simpa [outgoingVector, dist_eq_norm, norm_sub_rev] using hlen i
        exact this.le
      have hseg := vertex_add_symm_mem_segment_of_mem_openRadialRay
        (p := J.vertex i) (J.outgoingVector_ne_zero i) hrout hout
      have hxrepr : J.vertex i + planeComplexEquiv.symm z = x := by
        rw [hz, planeComplexEquiv.symm_apply_apply]
        abel
      rw [hxrepr] at hseg
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [edgeSegment]
      simpa [outgoingVector] using hseg
    · exfalso
      apply hxcarrier
      have hlenPrev := hlen (i - 1)
      have hrin : r < ‖J.incomingRayVector i‖ := by
        rw [incomingRayVector]
        simpa only [sub_add_cancel, dist_eq_norm] using hlenPrev
      have hseg := vertex_add_symm_mem_segment_of_mem_openRadialRay
        (p := J.vertex i) (J.incomingRayVector_ne_zero i) hrin.le hin
      have hxrepr : J.vertex i + planeComplexEquiv.symm z = x := by
        rw [hz, planeComplexEquiv.symm_apply_apply]
        abel
      rw [hxrepr] at hseg
      apply Set.mem_iUnion.mpr
      refine ⟨i - 1, ?_⟩
      rw [edgeSegment, segment_symm]
      simpa [incomingRayVector] using hseg
  · intro x hx
    rcases hx with hx | hx
    · exact J.vertexForwardSector_subset_ball_diff_carrier hsep i hx
    · exact J.vertexBackwardSector_subset_ball_diff_carrier hsep i hx


noncomputable def edgeLength (i : ZMod J.n) : ℝ :=
  ‖J.outgoingVector i‖

theorem edgeLength_pos (i : ZMod J.n) : 0 < J.edgeLength i :=
  norm_pos_iff.mpr (J.outgoingVector_ne_zero i)



noncomputable def edgeCoordinate (i : ZMod J.n) (x : Plane) : ℂ :=
  planeComplexEquiv (x - J.vertex i) / (J.outgoingDirection i : ℂ)

 
noncomputable def edgeCoordinateInv (i : ZMod J.n) (z : ℂ) : Plane :=
  J.vertex i + planeComplexEquiv.symm (z * (J.outgoingDirection i : ℂ))

@[simp] theorem edgeCoordinate_edgeCoordinateInv (i : ZMod J.n) (z : ℂ) :
    J.edgeCoordinate i (J.edgeCoordinateInv i z) = z := by
  rw [edgeCoordinate, edgeCoordinateInv]
  have hsub : J.vertex i + planeComplexEquiv.symm
      (z * (J.outgoingDirection i : ℂ)) - J.vertex i =
      planeComplexEquiv.symm (z * (J.outgoingDirection i : ℂ)) := by abel
  rw [hsub, planeComplexEquiv.apply_symm_apply, mul_div_cancel_right₀]
  exact (J.outgoingDirection i).coe_ne_zero

@[simp] theorem edgeCoordinateInv_edgeCoordinate (i : ZMod J.n) (x : Plane) :
    J.edgeCoordinateInv i (J.edgeCoordinate i x) = x := by
  rw [edgeCoordinateInv, edgeCoordinate, div_mul_cancel₀]
  · rw [planeComplexEquiv.symm_apply_apply]
    abel
  · exact (J.outgoingDirection i).coe_ne_zero

@[simp] theorem edgeCoordinate_initial (i : ZMod J.n) :
    J.edgeCoordinate i (J.vertex i) = 0 := by
  simp [edgeCoordinate]

@[simp] theorem edgeCoordinate_terminal (i : ZMod J.n) :
    J.edgeCoordinate i (J.vertex (i + 1)) = J.edgeLength i := by
  rw [edgeCoordinate]
  apply (div_eq_iff (J.outgoingDirection i).coe_ne_zero).2
  change planeComplexEquiv (J.outgoingVector i) =
    (J.edgeLength i : ℂ) * (J.outgoingDirection i : ℂ)
  rw [edgeLength, outgoingDirection, ← norm_planeComplexEquiv]
  exact (norm_mul_complexDirection _ _).symm

 
noncomputable def edgeTube (i : ZMod J.n) (trim width : ℝ) : Set Plane :=
  {x | 2 * trim < (J.edgeCoordinate i x).re ∧
    (J.edgeCoordinate i x).re < J.edgeLength i - 2 * trim ∧
    -width < (J.edgeCoordinate i x).im ∧ (J.edgeCoordinate i x).im < width}

 
noncomputable def edgePositiveSide (i : ZMod J.n) (trim width : ℝ) : Set Plane :=
  {x | 2 * trim < (J.edgeCoordinate i x).re ∧
    (J.edgeCoordinate i x).re < J.edgeLength i - 2 * trim ∧
    0 < (J.edgeCoordinate i x).im ∧ (J.edgeCoordinate i x).im < width}

 
noncomputable def edgeNegativeSide (i : ZMod J.n) (trim width : ℝ) : Set Plane :=
  {x | 2 * trim < (J.edgeCoordinate i x).re ∧
    (J.edgeCoordinate i x).re < J.edgeLength i - 2 * trim ∧
    -width < (J.edgeCoordinate i x).im ∧ (J.edgeCoordinate i x).im < 0}

theorem continuous_edgeCoordinate (i : ZMod J.n) : Continuous (J.edgeCoordinate i) := by
  unfold edgeCoordinate
  fun_prop

theorem isOpen_edgeTube (i : ZMod J.n) (trim width : ℝ) :
    IsOpen (J.edgeTube i trim width) := by
  have hre : Continuous fun x => (J.edgeCoordinate i x).re :=
    Complex.continuous_re.comp (J.continuous_edgeCoordinate i)
  have him : Continuous fun x => (J.edgeCoordinate i x).im :=
    Complex.continuous_im.comp (J.continuous_edgeCoordinate i)
  rw [edgeTube]
  exact (isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter
    ((isOpen_lt continuous_const him).inter (isOpen_lt him continuous_const)))

theorem edgePositiveSide_subset_edgeTube (i : ZMod J.n) {trim width : ℝ}
    (hwidth : 0 < width) :
    J.edgePositiveSide i trim width ⊆ J.edgeTube i trim width := by
  rintro x ⟨hx0, hx1, hy0, hy1⟩
  exact ⟨hx0, hx1, hy0.trans' (neg_neg_of_pos hwidth), hy1⟩

theorem edgeNegativeSide_subset_edgeTube (i : ZMod J.n) {trim width : ℝ}
    (hwidth : 0 < width) :
    J.edgeNegativeSide i trim width ⊆ J.edgeTube i trim width := by
  rintro x ⟨hx0, hx1, hy0, hy1⟩
  exact ⟨hx0, hx1, hy0, hy1.trans hwidth⟩

private theorem edgePositiveSide_eq_image_rectangle (i : ZMod J.n) (trim width : ℝ) :
    J.edgePositiveSide i trim width =
      (fun p : ℝ × ℝ => J.edgeCoordinateInv i ((p.1 : ℂ) + p.2 * Complex.I)) ''
        (Set.Ioo (2 * trim) (J.edgeLength i - 2 * trim) ×ˢ Set.Ioo 0 width) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1, hy0, hy1⟩
    refine ⟨((J.edgeCoordinate i x).re, (J.edgeCoordinate i x).im),
      ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ?_⟩
    change J.edgeCoordinateInv i
      (((J.edgeCoordinate i x).re : ℂ) + (J.edgeCoordinate i x).im * Complex.I) = x
    rw [Complex.re_add_im, J.edgeCoordinateInv_edgeCoordinate]
  · rintro ⟨p, hp, rfl⟩
    change 2 * trim < (J.edgeCoordinate i (J.edgeCoordinateInv i _)).re ∧
      (J.edgeCoordinate i (J.edgeCoordinateInv i _)).re < J.edgeLength i - 2 * trim ∧
      0 < (J.edgeCoordinate i (J.edgeCoordinateInv i _)).im ∧
      (J.edgeCoordinate i (J.edgeCoordinateInv i _)).im < width
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    simpa using ⟨hx0, hx1, hy0, hy1⟩

private theorem edgeNegativeSide_eq_image_rectangle (i : ZMod J.n) (trim width : ℝ) :
    J.edgeNegativeSide i trim width =
      (fun p : ℝ × ℝ => J.edgeCoordinateInv i ((p.1 : ℂ) + p.2 * Complex.I)) ''
        (Set.Ioo (2 * trim) (J.edgeLength i - 2 * trim) ×ˢ Set.Ioo (-width) 0) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1, hy0, hy1⟩
    refine ⟨((J.edgeCoordinate i x).re, (J.edgeCoordinate i x).im),
      ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ?_⟩
    change J.edgeCoordinateInv i
      (((J.edgeCoordinate i x).re : ℂ) + (J.edgeCoordinate i x).im * Complex.I) = x
    rw [Complex.re_add_im, J.edgeCoordinateInv_edgeCoordinate]
  · rintro ⟨p, hp, rfl⟩
    change 2 * trim < (J.edgeCoordinate i (J.edgeCoordinateInv i _)).re ∧
      (J.edgeCoordinate i (J.edgeCoordinateInv i _)).re < J.edgeLength i - 2 * trim ∧
      -width < (J.edgeCoordinate i (J.edgeCoordinateInv i _)).im ∧
      (J.edgeCoordinate i (J.edgeCoordinateInv i _)).im < 0
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    simpa using ⟨hx0, hx1, hy0, hy1⟩

theorem isPathConnected_edgePositiveSide (i : ZMod J.n) {trim width : ℝ}
    (hwidth : 0 < width) (hlen : 4 * trim < J.edgeLength i) :
    IsPathConnected (J.edgePositiveSide i trim width) := by
  rw [edgePositiveSide_eq_image_rectangle]
  have hdom := ((convex_Ioo (2 * trim) (J.edgeLength i - 2 * trim)).prod
    (convex_Ioo (0 : ℝ) width)).isPathConnected (by
    refine ⟨((J.edgeLength i) / 2, width / 2), ?_, ?_⟩
    · constructor <;> linarith
    · constructor <;> linarith)
  exact hdom.image (by unfold edgeCoordinateInv; fun_prop)

theorem isPathConnected_edgeNegativeSide (i : ZMod J.n) {trim width : ℝ}
    (hwidth : 0 < width) (hlen : 4 * trim < J.edgeLength i) :
    IsPathConnected (J.edgeNegativeSide i trim width) := by
  rw [edgeNegativeSide_eq_image_rectangle]
  have hdom := ((convex_Ioo (2 * trim) (J.edgeLength i - 2 * trim)).prod
    (convex_Ioo (-width) (0 : ℝ))).isPathConnected (by
    refine ⟨((J.edgeLength i) / 2, -width / 2), ?_, ?_⟩
    · constructor <;> linarith
    · constructor <;> linarith)
  exact hdom.image (by unfold edgeCoordinateInv; fun_prop)

 
theorem edgeAxis_mem_closure_positiveSide (i : ZMod J.n) {trim width s : ℝ}
    (hwidth : 0 < width) (hlen : 4 * trim < J.edgeLength i)
    (hs : s ∈ Set.Icc (2 * trim) (J.edgeLength i - 2 * trim)) :
    J.edgeCoordinateInv i (s : ℂ) ∈ closure (J.edgePositiveSide i trim width) := by
  rw [edgePositiveSide_eq_image_rectangle]
  let f : ℝ × ℝ → Plane := fun p =>
    J.edgeCoordinateInv i ((p.1 : ℂ) + p.2 * Complex.I)
  have hf : Continuous f := by unfold f edgeCoordinateInv; fun_prop
  apply image_closure_subset_closure_image hf
  refine ⟨(s, 0), ?_, ?_⟩
  · rw [closure_prod_eq,
      closure_Ioo (a := 2 * trim) (b := J.edgeLength i - 2 * trim) (by linarith),
      closure_Ioo (a := (0 : ℝ)) (b := width) hwidth.ne]
    exact ⟨hs, le_rfl, hwidth.le⟩
  · simp only [f, Complex.ofReal_zero, zero_mul, add_zero]

 
theorem edgeAxis_mem_closure_negativeSide (i : ZMod J.n) {trim width s : ℝ}
    (hwidth : 0 < width) (hlen : 4 * trim < J.edgeLength i)
    (hs : s ∈ Set.Icc (2 * trim) (J.edgeLength i - 2 * trim)) :
    J.edgeCoordinateInv i (s : ℂ) ∈ closure (J.edgeNegativeSide i trim width) := by
  rw [edgeNegativeSide_eq_image_rectangle]
  let f : ℝ × ℝ → Plane := fun p =>
    J.edgeCoordinateInv i ((p.1 : ℂ) + p.2 * Complex.I)
  have hf : Continuous f := by unfold f edgeCoordinateInv; fun_prop
  apply image_closure_subset_closure_image hf
  refine ⟨(s, 0), ?_, ?_⟩
  · rw [closure_prod_eq,
      closure_Ioo (a := 2 * trim) (b := J.edgeLength i - 2 * trim) (by linarith),
      closure_Ioo (a := -width) (b := (0 : ℝ)) (by linarith)]
    exact ⟨hs, neg_nonpos.mpr hwidth.le, le_rfl⟩
  · simp only [f, Complex.ofReal_zero, zero_mul, add_zero]

theorem edgeCoordinate_im_eq_zero_of_mem_edgeSegment (i : ZMod J.n) {x : Plane}
    (hx : x ∈ J.edgeSegment i) : (J.edgeCoordinate i x).im = 0 := by
  rw [edgeSegment, segment_eq_image] at hx
  rcases hx with ⟨t, ht, rfl⟩
  change (J.edgeCoordinate i ((1 - t) • J.vertex i + t • J.vertex (i + 1))).im = 0
  have hpoint : (1 - t) • J.vertex i + t • J.vertex (i + 1) =
      J.vertex i + t • J.outgoingVector i := by
    rw [outgoingVector]
    module
  rw [hpoint, edgeCoordinate]
  have hsub : J.vertex i + t • J.outgoingVector i - J.vertex i =
      t • J.outgoingVector i := by abel
  rw [hsub, map_smul, Complex.real_smul, mul_div_assoc,
    show planeComplexEquiv (J.outgoingVector i) / (J.outgoingDirection i : ℂ) =
      J.edgeLength i by
        have ht := J.edgeCoordinate_terminal i
        rw [edgeCoordinate] at ht
        exact ht]
  simp



theorem edgeTube_diff_carrier_eq_sides (i : ZMod J.n) {trim width : ℝ}
    (htrim : 0 < trim) (hwidth : 0 < width)
    (honly : J.edgeTube i trim width ∩ J.carrier ⊆ J.edgeSegment i) :
    J.edgeTube i trim width \ J.carrier =
      J.edgePositiveSide i trim width ∪ J.edgeNegativeSide i trim width := by
  apply Set.Subset.antisymm
  · rintro x ⟨htube, hxcarrier⟩
    rcases lt_trichotomy 0 (J.edgeCoordinate i x).im with him | him | him
    · exact Or.inl ⟨htube.1, htube.2.1, him, htube.2.2.2⟩
    · exfalso
      apply hxcarrier
      have hre0 : 0 < (J.edgeCoordinate i x).re := by linarith [htube.1]
      have hreL : (J.edgeCoordinate i x).re < J.edgeLength i := by
        linarith [htube.2.1]
      have hzray : (J.edgeCoordinate i x) * (J.outgoingDirection i : ℂ) ∈
          openRadialRay (J.outgoingDirection i) (J.edgeLength i) := by
        refine ⟨(J.edgeCoordinate i x).re, ⟨hre0, hreL⟩, ?_⟩
        change ((J.edgeCoordinate i x).re : ℂ) * (J.outgoingDirection i : ℂ) =
          J.edgeCoordinate i x * (J.outgoingDirection i : ℂ)
        congr 1
        rw [← Complex.re_add_im (J.edgeCoordinate i x), ← him]
        simp
      have hseg := vertex_add_symm_mem_segment_of_mem_openRadialRay
        (p := J.vertex i) (J.outgoingVector_ne_zero i) le_rfl hzray
      rw [← edgeCoordinateInv, J.edgeCoordinateInv_edgeCoordinate] at hseg
      exact Set.mem_iUnion.mpr ⟨i, by
        rw [edgeSegment]
        simpa [outgoingVector] using hseg⟩
    · exact Or.inr ⟨htube.1, htube.2.1, htube.2.2.1, him⟩
  · rintro x (hx | hx)
    · refine ⟨J.edgePositiveSide_subset_edgeTube i hwidth hx, ?_⟩
      intro hxcarrier
      have hxedge := honly ⟨J.edgePositiveSide_subset_edgeTube i hwidth hx, hxcarrier⟩
      linarith [hx.2.2.1, J.edgeCoordinate_im_eq_zero_of_mem_edgeSegment i hxedge]
    · refine ⟨J.edgeNegativeSide_subset_edgeTube i hwidth hx, ?_⟩
      intro hxcarrier
      have hxedge := honly ⟨J.edgeNegativeSide_subset_edgeTube i hwidth hx, hxcarrier⟩
      linarith [hx.2.2.2, J.edgeCoordinate_im_eq_zero_of_mem_edgeSegment i hxedge]

 
theorem edgeSegment_inter_subset_endpoints {i j : ZMod J.n} (hij : i ≠ j) :
    J.edgeSegment i ∩ J.edgeSegment j ⊆ {J.vertex i, J.vertex (i + 1)} := by
  intro x hx
  by_cases hprev : i = j + 1
  · have hinter : J.edgeSegment j ∩ J.edgeSegment i = {J.vertex i} := by
      rw [hprev]
      simpa only [edgeSegment, add_assoc, one_add_one_eq_two] using J.consecutive_inter j
    have : x = J.vertex i := by
      have hx' : x ∈ J.edgeSegment j ∩ J.edgeSegment i := ⟨hx.2, hx.1⟩
      rw [hinter] at hx'
      exact hx'
    simp [this]
  by_cases hnext : j = i + 1
  · have hinter : J.edgeSegment i ∩ J.edgeSegment j = {J.vertex (i + 1)} := by
      rw [hnext]
      simpa only [edgeSegment, add_assoc, one_add_one_eq_two] using J.consecutive_inter i
    rw [hinter] at hx
    simp [hx]
  · have hdisj := J.disjoint_edgeSegment_of_nonAdjacent
        (i := i) (j := j) ⟨hij, hprev, hnext⟩
    exact (Set.disjoint_left.1 hdisj hx.1 hx.2).elim

 
def otherEdges (i : ZMod J.n) : Set Plane :=
  ⋃ (j : ZMod J.n) (_ : j ≠ i), J.edgeSegment j

theorem isCompact_otherEdges (i : ZMod J.n) : IsCompact (J.otherEdges i) := by
  exact isCompact_iUnion fun _ => isCompact_iUnion fun _ => J.isCompact_edgeSegment _

theorem isClosed_otherEdges (i : ZMod J.n) : IsClosed (J.otherEdges i) :=
  (J.isCompact_otherEdges i).isClosed

 
theorem exists_ball_inter_carrier_subset_edgeSegment {i : ZMod J.n} {x : Plane}
    (hx : x ∈ openSegment ℝ (J.vertex i) (J.vertex (i + 1))) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ∩ J.carrier ⊆ J.edgeSegment i := by
  have hxEdge : x ∈ J.edgeSegment i := by
    exact openSegment_subset_segment ℝ _ _ hx
  have hxNotOther : x ∉ J.otherEdges i := by
    intro hxOther
    simp only [otherEdges, Set.mem_iUnion] at hxOther
    obtain ⟨j, hji, hxj⟩ := hxOther
    have hxEnds := J.edgeSegment_inter_subset_endpoints (Ne.symm hji) ⟨hxEdge, hxj⟩
    rcases hxEnds with hx0 | hx1
    · subst x
      simp [J.adjacent_ne i] at hx
    · subst x
      simp [J.adjacent_ne i] at hx
  have hnhds : (J.otherEdges i)ᶜ ∈ nhds x :=
    J.isClosed_otherEdges i |>.isOpen_compl.mem_nhds hxNotOther
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨r, hr, ?_⟩
  rintro y ⟨hyBall, hyCarrier⟩
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hyCarrier
  by_cases hji : j = i
  · simpa [hji] using hyj
  · exact False.elim (hball hyBall <|
      Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji, hyj⟩⟩)



theorem exists_basePoints_on_incident_edges {P Q : Plane} (hPQ : P ≠ Q)
    (hbase : segment ℝ P Q ⊆ J.carrier) {i : ZMod J.n}
    (hi : J.vertex i ∈ openSegment ℝ P Q) :
    (∃ y ≠ J.vertex i, y ∈ segment ℝ P Q ∧ y ∈ J.edgeSegment i) ∧
      ∃ y ≠ J.vertex i, y ∈ segment ℝ P Q ∧ y ∈ J.edgeSegment (i - 1) := by
  obtain ⟨ε, hε, -, -, hvertex⟩ := J.exists_featureRadius
  have hvertex3 : ∀ i j : ZMod J.n, i ≠ j → i ≠ j + 1 →
      ∀ y ∈ J.edgeSegment j, 3 * ε < dist (J.vertex i) y := by
    intro i j hij hprev y hy
    exact (by linarith [hε] : 3 * ε < 12 * ε).trans (hvertex i j hij hprev y hy)
  have hiP : J.vertex i ≠ P := by
    intro h
    rw [h] at hi
    have := (left_mem_openSegment_iff (𝕜 := ℝ) (x := P) (y := Q)).mp hi
    exact hPQ this
  have hiQ : J.vertex i ≠ Q := by
    intro h
    rw [h] at hi
    have := (right_mem_openSegment_iff (𝕜 := ℝ) (x := P) (y := Q)).mp hi
    exact hPQ this
  obtain ⟨yP, hyPopen, hyPball⟩ :=
    exists_mem_openSegment_inter_ball hiP (r := 3 * ε) (by positivity)
  obtain ⟨yQ, hyQopen, hyQball⟩ :=
    exists_mem_openSegment_inter_ball hiQ (r := 3 * ε) (by positivity)
  have hiSegment : J.vertex i ∈ segment ℝ P Q :=
    openSegment_subset_segment ℝ _ _ hi
  have hyPBase : yP ∈ segment ℝ P Q :=
    (convex_segment (𝕜 := ℝ) P Q).segment_subset hiSegment
      (left_mem_segment ℝ P Q) (openSegment_subset_segment ℝ _ _ hyPopen)
  have hyQBase : yQ ∈ segment ℝ P Q :=
    (convex_segment (𝕜 := ℝ) P Q).segment_subset hiSegment
      (right_mem_segment ℝ P Q) (openSegment_subset_segment ℝ _ _ hyQopen)
  have hyPne : yP ≠ J.vertex i := by
    intro h
    rw [h] at hyPopen
    simp [hiP] at hyPopen
  have hyQne : yQ ≠ J.vertex i := by
    intro h
    rw [h] at hyQopen
    simp [hiQ] at hyQopen
  have hyPInc : yP ∈ J.edgeSegment i ∪ J.edgeSegment (i - 1) := by
    have hmem : yP ∈ Metric.ball (J.vertex i) (3 * ε) ∩ J.carrier :=
      ⟨hyPball, hbase hyPBase⟩
    rw [J.ball_inter_carrier_eq_incident_edges hvertex3 i] at hmem
    exact hmem.2
  have hyQInc : yQ ∈ J.edgeSegment i ∪ J.edgeSegment (i - 1) := by
    have hmem : yQ ∈ Metric.ball (J.vertex i) (3 * ε) ∩ J.carrier :=
      ⟨hyQball, hbase hyQBase⟩
    rw [J.ball_inter_carrier_eq_incident_edges hvertex3 i] at hmem
    exact hmem.2
  have hsbtw {a b x : Plane} (hab : a ≠ b) (hx : x ∈ openSegment ℝ a b) :
      Sbtw ℝ a x b := by
    apply sbtw_iff_mem_image_Ioo_and_ne.mpr
    rw [← openSegment_eq_image_lineMap]
    exact ⟨hx, hab⟩
  have hPiQ := hsbtw hPQ hi
  have hiPyP := hsbtw hiP hyPopen
  have hiQyQ := hsbtw hiQ hyQopen
  have hstrict : Sbtw ℝ yP (J.vertex i) yQ :=
    (hPiQ.trans_left_right hiPyP.symm).trans_right_left hiQyQ
  have hbetween : J.vertex i ∈ openSegment ℝ yP yQ := by
    rw [openSegment_eq_image_lineMap]
    exact hstrict.mem_image_Ioo
  have hnotBothOutgoing : ¬(yP ∈ J.edgeSegment i ∧ yQ ∈ J.edgeSegment i) := by
    rintro ⟨hyP, hyQ⟩
    exact endpoint_not_mem_openSegment_of_mem_segment (J.adjacent_ne i)
      hstrict.left_ne_right hyP hyQ hbetween
  have hnotBothIncoming :
      ¬(yP ∈ J.edgeSegment (i - 1) ∧ yQ ∈ J.edgeSegment (i - 1)) := by
    rintro ⟨hyP, hyQ⟩
    have hne : J.vertex i ≠ J.vertex (i - 1) := by
      have := J.adjacent_ne (i - 1)
      simpa using this.symm
    apply endpoint_not_mem_openSegment_of_mem_segment hne
      hstrict.left_ne_right _ _ hbetween
    · simpa only [edgeSegment, sub_add_cancel, segment_symm] using hyP
    · simpa only [edgeSegment, sub_add_cancel, segment_symm] using hyQ
  rcases hyPInc with hyPout | hyPin <;> rcases hyQInc with hyQout | hyQin
  · exact False.elim (hnotBothOutgoing ⟨hyPout, hyQout⟩)
  · exact ⟨⟨yP, hyPne, hyPBase, hyPout⟩, yQ, hyQne, hyQBase, hyQin⟩
  · exact ⟨⟨yQ, hyQne, hyQBase, hyQout⟩, yP, hyPne, hyPBase, hyPin⟩
  · exact False.elim (hnotBothIncoming ⟨hyPin, hyQin⟩)



theorem exists_second_basePoint_of_edge_inter_openSegment {P Q x : Plane}
    (hPQ : P ≠ Q) (hbase : segment ℝ P Q ⊆ J.carrier) {i : ZMod J.n}
    (hxEdge : x ∈ J.edgeSegment i) (hxBase : x ∈ openSegment ℝ P Q) :
    ∃ y ≠ x, y ∈ J.edgeSegment i ∧ y ∈ segment ℝ P Q := by
  have hxCases : x = J.vertex i ∨ x = J.vertex (i + 1) ∨
      x ∈ openSegment ℝ (J.vertex i) (J.vertex (i + 1)) := by
    change x ∈ segment ℝ (J.vertex i) (J.vertex (i + 1)) at hxEdge
    rw [← insert_endpoints_openSegment] at hxEdge
    simpa only [Set.mem_insert_iff] using hxEdge
  rcases hxCases with rfl | rfl | hxInterior
  · obtain ⟨hout, -⟩ := J.exists_basePoints_on_incident_edges hPQ hbase hxBase
    obtain ⟨y, hyne, hyBase, hyEdge⟩ := hout
    exact ⟨y, hyne, hyEdge, hyBase⟩
  · obtain ⟨-, hin⟩ := J.exists_basePoints_on_incident_edges hPQ hbase hxBase
    obtain ⟨y, hyne, hyBase, hyEdge⟩ := hin
    refine ⟨y, hyne, ?_, hyBase⟩
    simpa only [add_sub_cancel_right] using hyEdge
  · obtain ⟨r, hr, hlocal⟩ :=
      J.exists_ball_inter_carrier_subset_edgeSegment hxInterior
    have hxP : x ≠ P := by
      intro h
      rw [h] at hxBase
      exact hPQ ((left_mem_openSegment_iff (𝕜 := ℝ) (x := P) (y := Q)).mp hxBase)
    obtain ⟨y, hyOpen, hyBall⟩ := exists_mem_openSegment_inter_ball hxP hr
    have hxSegment : x ∈ segment ℝ P Q :=
      openSegment_subset_segment ℝ _ _ hxBase
    have hyBase : y ∈ segment ℝ P Q :=
      (convex_segment (𝕜 := ℝ) P Q).segment_subset hxSegment
        (left_mem_segment ℝ P Q) (openSegment_subset_segment ℝ _ _ hyOpen)
    have hyne : y ≠ x := by
      intro h
      rw [h] at hyOpen
      simp [hxP] at hyOpen
    exact ⟨y, hyne, hlocal ⟨hyBall, hbase hyBase⟩, hyBase⟩



theorem edge_endpoints_on_axis_of_inter_openBase
    {P Q : Plane} (hPQ : P ≠ Q) (hP0 : P 1 = 0) (hQ0 : Q 1 = 0)
    (hbase : segment ℝ P Q ⊆ J.carrier)
    {i : ZMod J.n} {x : Plane} (hxEdge : x ∈ J.edgeSegment i)
    (hxBase : x ∈ openSegment ℝ P Q) :
    (J.vertex i) 1 = 0 ∧ (J.vertex (i + 1)) 1 = 0 := by
  obtain ⟨y, hyne, hyEdge, hyBase⟩ :=
    J.exists_second_basePoint_of_edge_inter_openSegment hPQ hbase hxEdge hxBase
  have haxis {p : Plane}
      (hp : p ∈ segment ℝ P Q) : p 1 = 0 := by
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨t, -, rfl⟩ := hp
    simp [AffineMap.lineMap_apply_module, hP0, hQ0]
  apply endpoint_secondCoords_eq_zero_of_two_axis_points
    (a := J.vertex i) (b := J.vertex (i + 1)) (x := x) (y := y)
    (J.adjacent_ne i) hyne.symm
  · exact hxEdge
  · exact hyEdge
  · exact haxis (openSegment_subset_segment ℝ _ _ hxBase)
  · exact haxis hyBase

theorem mem_edgeSegment_or_otherEdges {x : Plane} (hx : x ∈ J.carrier) (i : ZMod J.n) :
    x ∈ J.edgeSegment i ∨ x ∈ J.otherEdges i := by
  rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
  rcases eq_or_ne j i with rfl | hji
  · exact Or.inl hxj
  · exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji, hxj⟩⟩)

 
noncomputable def edgeCore (i : ZMod J.n) (trim : ℝ) : Set Plane :=
  (fun s : ℝ => J.edgeCoordinateInv i s) ''
    Set.Icc (2 * trim) (J.edgeLength i - 2 * trim)

theorem isCompact_edgeCore (i : ZMod J.n) (trim : ℝ) :
    IsCompact (J.edgeCore i trim) := by
  apply (isCompact_Icc.image_of_continuousOn)
  unfold edgeCoordinateInv
  fun_prop

theorem edgeCore_subset_edgeSegment (i : ZMod J.n) {trim : ℝ} (htrim : 0 < trim)
    (_ : 4 * trim < J.edgeLength i) : J.edgeCore i trim ⊆ J.edgeSegment i := by
  rintro x ⟨s, hs, rfl⟩
  have hs0 : 0 < s := by linarith [hs.1]
  have hsL : s < J.edgeLength i := by linarith [hs.2]
  have hzray : (s : ℂ) * (J.outgoingDirection i : ℂ) ∈
      openRadialRay (J.outgoingDirection i) (J.edgeLength i) := ⟨s, ⟨hs0, hsL⟩, rfl⟩
  have hseg := vertex_add_symm_mem_segment_of_mem_openRadialRay
    (p := J.vertex i) (J.outgoingVector_ne_zero i) le_rfl hzray
  rw [edgeSegment]
  change J.vertex i + planeComplexEquiv.symm
    ((s : ℂ) * (J.outgoingDirection i : ℂ)) ∈
      segment ℝ (J.vertex i) (J.vertex (i + 1))
  simpa [outgoingVector] using hseg

theorem disjoint_edgeCore_otherEdges (i : ZMod J.n) {trim : ℝ} (htrim : 0 < trim)
    (hlen : 4 * trim < J.edgeLength i) :
    Disjoint (J.edgeCore i trim) (J.otherEdges i) := by
  rw [Set.disjoint_left]
  intro x hxcore hxother
  rcases Set.mem_iUnion.mp hxother with ⟨j, hxother⟩
  rcases Set.mem_iUnion.mp hxother with ⟨hji, hxj⟩
  have hxi := J.edgeCore_subset_edgeSegment i htrim hlen hxcore
  rcases J.edgeSegment_inter_subset_endpoints hji.symm ⟨hxi, hxj⟩ with hstart | hend
  · rcases hxcore with ⟨s, hs, hsx⟩
    have hcoord := congrArg (J.edgeCoordinate i) hsx
    rw [J.edgeCoordinate_edgeCoordinateInv, hstart, J.edgeCoordinate_initial] at hcoord
    have : 0 < s := by linarith [hs.1]
    exact this.ne' (Complex.ofReal_injective hcoord)
  · rcases hxcore with ⟨s, hs, hsx⟩
    have hcoord := congrArg (J.edgeCoordinate i) hsx
    rw [J.edgeCoordinate_edgeCoordinateInv, hend, J.edgeCoordinate_terminal] at hcoord
    have : s < J.edgeLength i := by linarith [hs.2]
    exact this.ne (Complex.ofReal_injective hcoord)

 
theorem dist_edgeCoordinateInv (i : ZMod J.n) (z w : ℂ) :
    dist (J.edgeCoordinateInv i z) (J.edgeCoordinateInv i w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖J.edgeCoordinateInv i z - J.edgeCoordinateInv i w‖ =
        ‖planeComplexEquiv (J.edgeCoordinateInv i z - J.edgeCoordinateInv i w)‖ :=
      (norm_planeComplexEquiv _).symm
    _ = ‖(z - w) * (J.outgoingDirection i : ℂ)‖ := by
      congr 1
      simp only [edgeCoordinateInv, map_sub, map_add, planeComplexEquiv.apply_symm_apply]
      ring
    _ = ‖z - w‖ := by rw [norm_mul, Circle.norm_coe, mul_one]



theorem exists_edgeTube_width {trim : ℝ} (htrim : 0 < trim)
    (hlen : ∀ i : ZMod J.n, 4 * trim < J.edgeLength i) :
    ∃ width : ℝ, 0 < width ∧ width < trim ∧
      ∀ i : ZMod J.n, J.edgeTube i trim width ∩ J.carrier ⊆ J.edgeSegment i := by
  classical
  have hsep : ∀ i : ZMod J.n, ∃ d : NNReal, 0 < d ∧
      ∀ q ∈ J.edgeCore i trim, ∀ x ∈ J.otherEdges i, (d : ℝ) < dist q x := by
    intro i
    obtain ⟨d, hd, hdist⟩ := Metric.exists_pos_forall_lt_edist (J.isCompact_edgeCore i trim)
      (J.isClosed_otherEdges i) (J.disjoint_edgeCore_otherEdges i htrim (hlen i))
    refine ⟨d, hd, ?_⟩
    intro q hq x hx
    have := hdist q hq x hx
    simpa [edist_dist] using this
  let d : ZMod J.n → ℝ := fun i => ((hsep i).choose : NNReal)
  have hdpos : ∀ i, 0 < d i := by
    intro i
    exact_mod_cast (hsep i).choose_spec.1
  obtain ⟨w, hw, hwd⟩ := exists_pos_three_mul_lt_of_finite d hdpos
  set width : ℝ := min w (trim / 2) with hwidth
  have hwidthpos : 0 < width := by rw [hwidth]; positivity
  have hwidthtrim : width < trim := by
    rw [hwidth]
    exact (min_le_right _ _).trans_lt (by linarith)
  refine ⟨width, hwidthpos, hwidthtrim, ?_⟩
  intro i x hx
  rcases J.mem_edgeSegment_or_otherEdges hx.2 i with hxi | hxother
  · exact hxi
  · exfalso
    set q : Plane := J.edgeCoordinateInv i ((J.edgeCoordinate i x).re : ℂ) with hq
    have hqcore : q ∈ J.edgeCore i trim := by
      refine ⟨(J.edgeCoordinate i x).re, ⟨hx.1.1.le, hx.1.2.1.le⟩, hq.symm⟩
    have hdistLower : 3 * width < dist q x := by
      have hdi := (hsep i).choose_spec.2 q hqcore x hxother
      have hwle : width ≤ w := by rw [hwidth]; exact min_le_left _ _
      have h3 : 3 * width ≤ 3 * w := mul_le_mul_of_nonneg_left hwle (by norm_num)
      exact (h3.trans_lt (hwd i)).trans hdi
    have hdistUpper : dist q x < width := by
      have hxinv : J.edgeCoordinateInv i (J.edgeCoordinate i x) = x :=
        J.edgeCoordinateInv_edgeCoordinate i x
      calc
        dist q x = dist ((J.edgeCoordinate i x).re : ℂ) (J.edgeCoordinate i x) := by
          calc
            dist q x = dist (J.edgeCoordinateInv i ((J.edgeCoordinate i x).re : ℂ))
                (J.edgeCoordinateInv i (J.edgeCoordinate i x)) := by rw [hq, hxinv]
            _ = _ := J.dist_edgeCoordinateInv i _ _
        _ = |(J.edgeCoordinate i x).im| := by
          rw [dist_eq_norm]
          have hsub : ((J.edgeCoordinate i x).re : ℂ) - J.edgeCoordinate i x =
              -((J.edgeCoordinate i x).im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one]
        _ < width := abs_lt.mpr ⟨hx.1.2.2.1, hx.1.2.2.2⟩
    linarith

 
theorem edgeCoordinate_mem_real_Icc (i : ZMod J.n) {x : Plane} (hx : x ∈ J.edgeSegment i) :
    ∃ s ∈ Set.Icc (0 : ℝ) (J.edgeLength i), J.edgeCoordinate i x = s := by
  rw [edgeSegment, segment_eq_image] at hx
  rcases hx with ⟨t, ht, rfl⟩
  refine ⟨t * J.edgeLength i, ⟨mul_nonneg ht.1 (J.edgeLength_pos i).le, ?_⟩, ?_⟩
  · exact (mul_le_iff_le_one_left (J.edgeLength_pos i)).mpr ht.2
  · have hpoint : (1 - t) • J.vertex i + t • J.vertex (i + 1) =
        J.vertex i + t • J.outgoingVector i := by
      rw [outgoingVector]
      module
    change J.edgeCoordinate i ((1 - t) • J.vertex i + t • J.vertex (i + 1)) =
      (t * J.edgeLength i : ℝ)
    rw [hpoint, edgeCoordinate]
    have hsub : J.vertex i + t • J.outgoingVector i - J.vertex i =
        t • J.outgoingVector i := by abel
    rw [hsub, map_smul, Complex.real_smul, mul_div_assoc]
    have htcoord : planeComplexEquiv (J.outgoingVector i) /
        (J.outgoingDirection i : ℂ) = J.edgeLength i := by
      have ht := J.edgeCoordinate_terminal i
      rw [edgeCoordinate] at ht
      change planeComplexEquiv (J.outgoingVector i) /
        (J.outgoingDirection i : ℂ) = J.edgeLength i at ht
      exact ht
    rw [htcoord, Complex.ofReal_mul]

 
noncomputable def polygonStrip (trim width : ℝ) : Set Plane :=
  (⋃ i : ZMod J.n, Metric.ball (J.vertex i) (3 * trim)) ∪
    ⋃ i : ZMod J.n, J.edgeTube i trim width

theorem isOpen_polygonStrip (trim width : ℝ) : IsOpen (J.polygonStrip trim width) := by
  apply IsOpen.union
  · exact isOpen_iUnion fun i => Metric.isOpen_ball
  · exact isOpen_iUnion fun i => J.isOpen_edgeTube i trim width



theorem carrier_subset_polygonStrip {trim width : ℝ} (htrim : 0 < trim)
    (hwidth : 0 < width) : J.carrier ⊆ J.polygonStrip trim width := by
  intro x hxcarrier
  rcases Set.mem_iUnion.mp hxcarrier with ⟨i, hxi⟩
  obtain ⟨s, hs, hcoord⟩ := J.edgeCoordinate_mem_real_Icc i hxi
  by_cases hstart : s < 3 * trim
  · left
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    have hdist : dist (J.vertex i) x = s := by
      calc
        dist (J.vertex i) x =
            dist (J.edgeCoordinateInv i 0) (J.edgeCoordinateInv i (J.edgeCoordinate i x)) := by
          rw [J.edgeCoordinateInv_edgeCoordinate]
          have hv0 := J.edgeCoordinateInv_edgeCoordinate i (J.vertex i)
          rw [J.edgeCoordinate_initial] at hv0
          rw [hv0]
        _ = dist (0 : ℂ) (J.edgeCoordinate i x) := J.dist_edgeCoordinateInv i _ _
        _ = s := by rw [hcoord, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hs.1]
    rw [Metric.mem_ball, dist_comm, hdist]
    exact hstart
  by_cases hend : J.edgeLength i - 3 * trim < s
  · left
    apply Set.mem_iUnion.mpr
    refine ⟨i + 1, ?_⟩
    have hdist : dist (J.vertex (i + 1)) x = J.edgeLength i - s := by
      calc
        dist (J.vertex (i + 1)) x =
            dist (J.edgeCoordinateInv i (J.edgeLength i))
              (J.edgeCoordinateInv i (J.edgeCoordinate i x)) := by
          rw [J.edgeCoordinateInv_edgeCoordinate]
          have hvL := J.edgeCoordinateInv_edgeCoordinate i (J.vertex (i + 1))
          rw [J.edgeCoordinate_terminal] at hvL
          rw [hvL]
        _ = dist (J.edgeLength i : ℂ) (J.edgeCoordinate i x) :=
          J.dist_edgeCoordinateInv i _ _
        _ = J.edgeLength i - s := by
          rw [hcoord, dist_eq_norm]
          rw [show (J.edgeLength i : ℂ) - (s : ℂ) =
              (J.edgeLength i - s : ℝ) by norm_num,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [Metric.mem_ball, dist_comm, hdist]
    linarith
  · right
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    have him : (J.edgeCoordinate i x).im = 0 :=
      J.edgeCoordinate_im_eq_zero_of_mem_edgeSegment i hxi
    have hre : (J.edgeCoordinate i x).re = s := by
      rw [hcoord]
      simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hre] at * <;> rw [him] at *
    · linarith
    · linarith
    · linarith
    · exact hwidth

 
structure StripScales where
   
  trim : ℝ
   
  width : ℝ
  trim_pos : 0 < trim
  width_pos : 0 < width
  width_lt_trim : width < trim
  edge_long : ∀ i : ZMod J.n, 12 * trim < J.edgeLength i
  vertex_isolation : ∀ i j : ZMod J.n, i ≠ j → i ≠ j + 1 →
    ∀ y ∈ J.edgeSegment j, 3 * trim < dist (J.vertex i) y
  tube_isolation : ∀ i : ZMod J.n,
    J.edgeTube i trim width ∩ J.carrier ⊆ J.edgeSegment i

theorem exists_stripScales : Nonempty J.StripScales := by
  obtain ⟨trim, htrim, hedge, -, hvertex⟩ := J.exists_featureRadius
  have hlen4 : ∀ i : ZMod J.n, 4 * trim < J.edgeLength i := by
    intro i
    simpa only [edgeLength, outgoingVector, dist_eq_norm, norm_sub_rev] using
      lt_trans (by linarith : 4 * trim < 12 * trim) (hedge i)
  obtain ⟨width, hwidth, hwidthtrim, htube⟩ := J.exists_edgeTube_width htrim hlen4
  refine ⟨⟨trim, width, htrim, hwidth, hwidthtrim, ?_, ?_, htube⟩⟩
  · intro i
    simpa only [edgeLength, outgoingVector, dist_eq_norm, norm_sub_rev] using hedge i
  · intro i j hij hprev y hy
    exact (by linarith : 3 * trim < 12 * trim).trans (hvertex i j hij hprev y hy)

 
noncomputable def stripForwardPieces (S : J.StripScales) : Set Plane :=
  (⋃ i : ZMod J.n, J.vertexForwardSector i (3 * S.trim)) ∪
    ⋃ i : ZMod J.n, J.edgePositiveSide i S.trim S.width

 
noncomputable def stripBackwardPieces (S : J.StripScales) : Set Plane :=
  (⋃ i : ZMod J.n, J.vertexBackwardSector i (3 * S.trim)) ∪
    ⋃ i : ZMod J.n, J.edgeNegativeSide i S.trim S.width



theorem polygonStrip_diff_carrier_eq_pieces (S : J.StripScales) :
    J.polygonStrip S.trim S.width \ J.carrier =
      J.stripForwardPieces S ∪ J.stripBackwardPieces S := by
  ext x
  constructor
  · rintro ⟨hxstrip, hxcarrier⟩
    rcases hxstrip with hvertex | hedge
    · rcases Set.mem_iUnion.mp hvertex with ⟨i, hball⟩
      have hsep : ∀ a b : ZMod J.n, a ≠ b → a ≠ b + 1 →
          ∀ y ∈ J.edgeSegment b, 3 * S.trim < dist (J.vertex a) y :=
        S.vertex_isolation
      have hlen : ∀ a : ZMod J.n,
          3 * S.trim < dist (J.vertex a) (J.vertex (a + 1)) := by
        intro a
        rw [dist_eq_norm, norm_sub_rev]
        have hlong := S.edge_long a
        simpa only [edgeLength, outgoingVector] using
          lt_trans (by linarith [S.trim_pos] : 3 * S.trim < 12 * S.trim) hlong
      have hxlocal : x ∈ J.vertexForwardSector i (3 * S.trim) ∪
          J.vertexBackwardSector i (3 * S.trim) := by
        rw [← J.ball_diff_carrier_eq_vertexSectors hsep hlen i]
        exact ⟨hball, hxcarrier⟩
      rcases hxlocal with hx | hx
      · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, hx⟩))
      · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨i, hx⟩))
    · rcases Set.mem_iUnion.mp hedge with ⟨i, htube⟩
      have hxlocal : x ∈ J.edgePositiveSide i S.trim S.width ∪
          J.edgeNegativeSide i S.trim S.width := by
        rw [← J.edgeTube_diff_carrier_eq_sides i S.trim_pos S.width_pos
          (S.tube_isolation i)]
        exact ⟨htube, hxcarrier⟩
      rcases hxlocal with hx | hx
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩))
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩))
  · rintro (hx | hx)
    · rcases hx with hx | hx
      · rcases Set.mem_iUnion.mp hx with ⟨i, hx⟩
        have hsub := J.vertexForwardSector_subset_ball_diff_carrier
          S.vertex_isolation i hx
        exact ⟨Or.inl (Set.mem_iUnion.mpr ⟨i, hsub.1⟩), hsub.2⟩
      · rcases Set.mem_iUnion.mp hx with ⟨i, hx⟩
        have hsub := J.edgePositiveSide_subset_edgeTube i S.width_pos hx
        have hoff : x ∉ J.carrier := by
          intro hcarrier
          have hedge := S.tube_isolation i ⟨hsub, hcarrier⟩
          linarith [hx.2.2.1, J.edgeCoordinate_im_eq_zero_of_mem_edgeSegment i hedge]
        exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨i, hsub⟩), hoff⟩
    · rcases hx with hx | hx
      · rcases Set.mem_iUnion.mp hx with ⟨i, hx⟩
        have hsub := J.vertexBackwardSector_subset_ball_diff_carrier
          S.vertex_isolation i hx
        exact ⟨Or.inl (Set.mem_iUnion.mpr ⟨i, hsub.1⟩), hsub.2⟩
      · rcases Set.mem_iUnion.mp hx with ⟨i, hx⟩
        have hsub := J.edgeNegativeSide_subset_edgeTube i S.width_pos hx
        have hoff : x ∉ J.carrier := by
          intro hcarrier
          have hedge := S.tube_isolation i ⟨hsub, hcarrier⟩
          linarith [hx.2.2.2, J.edgeCoordinate_im_eq_zero_of_mem_edgeSegment i hedge]
        exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨i, hsub⟩), hoff⟩



theorem StripScales.exists_edgeOverlapAngle (S : J.StripScales) (i : ZMod J.n) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧
      θ < (J.outgoingDirection i).angleDiff (J.incomingRayDirection i) ∧
      θ < (J.incomingRayDirection i).angleDiff (J.outgoingDirection i) ∧
      θ < (J.outgoingDirection (i + 1)).angleDiff (J.incomingRayDirection (i + 1)) ∧
      θ < (J.incomingRayDirection (i + 1)).angleDiff (J.outgoingDirection (i + 1)) ∧
      2 * S.trim < ((5 * S.trim / 2 : ℝ) * (Circle.exp θ : ℂ)).re ∧
      ((5 * S.trim / 2 : ℝ) * (Circle.exp θ : ℂ)).re <
        J.edgeLength i - 2 * S.trim ∧
      |((5 * S.trim / 2 : ℝ) * (Circle.exp θ : ℂ)).im| < S.width := by
  let ρ : ℝ := 5 * S.trim / 2
  let g : ℝ → ℂ := fun θ => (ρ : ℂ) * (Circle.exp θ : ℂ)
  let U : Set ℝ := {θ | 2 * S.trim < (g θ).re ∧
    (g θ).re < J.edgeLength i - 2 * S.trim ∧ |(g θ).im| < S.width}
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hgre : Continuous fun θ => (g θ).re := Complex.continuous_re.comp hg
  have hgimabs : Continuous fun θ => |(g θ).im| :=
    (Complex.continuous_im.comp hg).abs
  have hUopen : IsOpen U := by
    exact (isOpen_lt continuous_const hgre).inter
      ((isOpen_lt hgre continuous_const).inter (isOpen_lt hgimabs continuous_const))
  have hUzero : 0 ∈ U := by
    have hlong := S.edge_long i
    dsimp [U, g]
    simp only [zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_re,
      Complex.ofReal_im, abs_zero]
    constructor
    · dsimp [ρ]
      linarith [S.trim_pos]
    constructor
    · dsimp [ρ]
      linarith [S.trim_pos]
    · exact S.width_pos
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hUzero)
  let d₁ := (J.outgoingDirection i).angleDiff (J.incomingRayDirection i)
  let d₂ := (J.incomingRayDirection i).angleDiff (J.outgoingDirection i)
  let d₃ := (J.outgoingDirection (i + 1)).angleDiff (J.incomingRayDirection (i + 1))
  let d₄ := (J.incomingRayDirection (i + 1)).angleDiff (J.outgoingDirection (i + 1))
  have hd₁ : 0 < d₁ := Circle.angleDiff_pos (J.outgoingDirection_ne_incomingRayDirection i)
  have hd₂ : 0 < d₂ := Circle.angleDiff_pos (J.outgoingDirection_ne_incomingRayDirection i).symm
  have hd₃ : 0 < d₃ :=
    Circle.angleDiff_pos (J.outgoingDirection_ne_incomingRayDirection (i + 1))
  have hd₄ : 0 < d₄ :=
    Circle.angleDiff_pos (J.outgoingDirection_ne_incomingRayDirection (i + 1)).symm
  let m := min ε (min Real.pi (min d₁ (min d₂ (min d₃ d₄))))
  have hm : 0 < m := by unfold m; positivity
  let θ := m / 2
  have hθ : 0 < θ := by unfold θ; positivity
  have hθε : θ < ε := by
    have hmle : m ≤ ε := by unfold m; exact min_le_left _ _
    unfold θ
    linarith
  have hθU : θ ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hθ]
    exact hθε)
  refine ⟨θ, hθ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : m ≤ Real.pi := by
      exact (min_le_right ε _).trans (min_le_left _ _)
    unfold θ
    linarith [Real.pi_pos]
  · have : m ≤ d₁ := by
      exact (min_le_right ε _).trans ((min_le_right Real.pi _).trans (min_le_left _ _))
    have h : θ < d₁ := by unfold θ; linarith
    simpa only [d₁] using h
  · have : m ≤ d₂ := by
      exact (min_le_right ε _).trans ((min_le_right Real.pi _).trans
        ((min_le_right d₁ _).trans (min_le_left _ _)))
    have h : θ < d₂ := by unfold θ; linarith
    simpa only [d₂] using h
  · have : m ≤ d₃ := by
      exact (min_le_right ε _).trans ((min_le_right Real.pi _).trans
        ((min_le_right d₁ _).trans ((min_le_right d₂ _).trans (min_le_left _ _))))
    have h : θ < d₃ := by unfold θ; linarith
    simpa only [d₃] using h
  · have : m ≤ d₄ := by
      exact (min_le_right ε _).trans ((min_le_right Real.pi _).trans
        ((min_le_right d₁ _).trans ((min_le_right d₂ _).trans
          (min_le_right d₃ d₄))))
    have h : θ < d₄ := by unfold θ; linarith
    simpa only [d₄] using h
  · simpa only [U, g, ρ, Set.mem_ofPred_eq] using hθU



theorem StripScales.initial_edge_side_intersections (S : J.StripScales) (i : ZMod J.n) :
    (J.vertexForwardSector i (3 * S.trim) ∩
        J.edgePositiveSide i S.trim S.width).Nonempty ∧
      (J.vertexBackwardSector i (3 * S.trim) ∩
        J.edgeNegativeSide i S.trim S.width).Nonempty := by
  obtain ⟨θ, hθ, hθpi, hδforward, hδbackward, -, -, hre0, hre1, himabs⟩ :=
    S.exists_edgeOverlapAngle J i
  let ρ : ℝ := 5 * S.trim / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [S.trim_pos]
  have hρbound : ρ < 3 * S.trim := by dsimp [ρ]; linarith [S.trim_pos]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθpi
  let zpos : ℂ := (ρ : ℂ) * (Circle.exp θ : ℂ)
  let zneg : ℂ := (ρ : ℂ) * (Circle.exp (-θ) : ℂ)
  have hzposim : 0 < zpos.im := by
    rw [show zpos.im = ρ * Real.sin θ by simp only [zpos, ofReal_mul_circle_exp_im]]
    positivity
  have hznegim : zneg.im < 0 := by
    rw [show zneg.im = ρ * Real.sin (-θ) by
      simp only [zneg, ofReal_mul_circle_exp_im], Real.sin_neg]
    nlinarith [mul_pos hρ hsin]
  have hznegre : zneg.re = zpos.re := by
    simp only [zneg, zpos, ofReal_mul_circle_exp_re, Real.cos_neg]
  have hznegabsim : |zneg.im| = |zpos.im| := by
    simp only [zneg, zpos, ofReal_mul_circle_exp_im, Real.sin_neg, mul_neg, abs_neg]
  have hzposre0 : 2 * S.trim < zpos.re := by simpa only [zpos, ρ] using hre0
  have hzposre1 : zpos.re < J.edgeLength i - 2 * S.trim := by
    simpa only [zpos, ρ] using hre1
  have hzposabsim : |zpos.im| < S.width := by simpa only [zpos, ρ] using himabs
  have hznegabsimlt : |zneg.im| < S.width := by rw [hznegabsim]; exact hzposabsim
  constructor
  · refine ⟨J.edgeCoordinateInv i zpos, ?_, ?_⟩
    · refine ⟨zpos * (J.outgoingDirection i : ℂ), ?_, rfl⟩
      change ((ρ : ℂ) * (Circle.exp θ : ℂ)) * (J.outgoingDirection i : ℂ) ∈ _
      exact pos_rotation_mem_openAngularSector hθ hδforward hρ hρbound
    · change 2 * S.trim < (J.edgeCoordinate i (J.edgeCoordinateInv i zpos)).re ∧
        (J.edgeCoordinate i (J.edgeCoordinateInv i zpos)).re <
          J.edgeLength i - 2 * S.trim ∧
        0 < (J.edgeCoordinate i (J.edgeCoordinateInv i zpos)).im ∧
        (J.edgeCoordinate i (J.edgeCoordinateInv i zpos)).im < S.width
      simp only [J.edgeCoordinate_edgeCoordinateInv]
      refine ⟨hzposre0, hzposre1, hzposim, (abs_lt.mp hzposabsim).2⟩
  · refine ⟨J.edgeCoordinateInv i zneg, ?_, ?_⟩
    · refine ⟨zneg * (J.outgoingDirection i : ℂ), ?_, rfl⟩
      change ((ρ : ℂ) * (Circle.exp (-θ) : ℂ)) * (J.outgoingDirection i : ℂ) ∈ _
      exact neg_rotation_mem_openAngularSector hθ hδbackward hρ hρbound
    · change 2 * S.trim < (J.edgeCoordinate i (J.edgeCoordinateInv i zneg)).re ∧
        (J.edgeCoordinate i (J.edgeCoordinateInv i zneg)).re <
          J.edgeLength i - 2 * S.trim ∧
        -S.width < (J.edgeCoordinate i (J.edgeCoordinateInv i zneg)).im ∧
        (J.edgeCoordinate i (J.edgeCoordinateInv i zneg)).im < 0
      simp only [J.edgeCoordinate_edgeCoordinateInv]
      rw [hznegre]
      exact ⟨hzposre0, hzposre1, (abs_lt.mp hznegabsimlt).1, hznegim⟩

 
@[simp] theorem edgeCoordinate_terminal_ray (i : ZMod J.n) (z : ℂ) :
    J.edgeCoordinate i (J.vertex (i + 1) + planeComplexEquiv.symm
      (z * (J.incomingRayDirection (i + 1) : ℂ))) = (J.edgeLength i : ℂ) - z := by
  rw [edgeCoordinate]
  have hsub : J.vertex (i + 1) + planeComplexEquiv.symm
      (z * (J.incomingRayDirection (i + 1) : ℂ)) - J.vertex i =
      J.outgoingVector i + planeComplexEquiv.symm
        (z * (J.incomingRayDirection (i + 1) : ℂ)) := by
    rw [outgoingVector]
    abel
  rw [hsub, map_add, planeComplexEquiv.apply_symm_apply,
    J.coe_incomingRayDirection_add_one]
  have hout : planeComplexEquiv (J.outgoingVector i) =
      (J.edgeLength i : ℂ) * (J.outgoingDirection i : ℂ) := by
    rw [edgeLength, outgoingDirection, ← norm_planeComplexEquiv]
    exact (norm_mul_complexDirection _ _).symm
  rw [hout]
  field_simp [(J.outgoingDirection i).coe_ne_zero]
  ring



theorem StripScales.terminal_edge_side_intersections (S : J.StripScales) (i : ZMod J.n) :
    (J.vertexForwardSector (i + 1) (3 * S.trim) ∩
        J.edgePositiveSide i S.trim S.width).Nonempty ∧
      (J.vertexBackwardSector (i + 1) (3 * S.trim) ∩
        J.edgeNegativeSide i S.trim S.width).Nonempty := by
  obtain ⟨θ, hθ, hθpi, -, -, hδforward, hδbackward, hre0, hre1, himabs⟩ :=
    S.exists_edgeOverlapAngle J i
  let ρ : ℝ := 5 * S.trim / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [S.trim_pos]
  have hρbound : ρ < 3 * S.trim := by dsimp [ρ]; linarith [S.trim_pos]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθpi
  let zpos : ℂ := (ρ : ℂ) * (Circle.exp θ : ℂ)
  let zneg : ℂ := (ρ : ℂ) * (Circle.exp (-θ) : ℂ)
  have hzposim : 0 < zpos.im := by
    rw [show zpos.im = ρ * Real.sin θ by simp only [zpos, ofReal_mul_circle_exp_im]]
    positivity
  have hznegim : zneg.im < 0 := by
    rw [show zneg.im = ρ * Real.sin (-θ) by
      simp only [zneg, ofReal_mul_circle_exp_im], Real.sin_neg]
    nlinarith [mul_pos hρ hsin]
  have hznegre : zneg.re = zpos.re := by
    simp only [zneg, zpos, ofReal_mul_circle_exp_re, Real.cos_neg]
  have hznegabsim : |zneg.im| = |zpos.im| := by
    simp only [zneg, zpos, ofReal_mul_circle_exp_im, Real.sin_neg, mul_neg, abs_neg]
  have hzposre0 : 2 * S.trim < zpos.re := by simpa only [zpos, ρ] using hre0
  have hzposre1 : zpos.re < J.edgeLength i - 2 * S.trim := by
    simpa only [zpos, ρ] using hre1
  have hzposabsim : |zpos.im| < S.width := by simpa only [zpos, ρ] using himabs
  have hznegabsimlt : |zneg.im| < S.width := by rw [hznegabsim]; exact hzposabsim
  constructor
  · refine ⟨J.vertex (i + 1) + planeComplexEquiv.symm
        (zneg * (J.incomingRayDirection (i + 1) : ℂ)), ?_, ?_⟩
    · refine ⟨zneg * (J.incomingRayDirection (i + 1) : ℂ), ?_, rfl⟩
      change ((ρ : ℂ) * (Circle.exp (-θ) : ℂ)) *
        (J.incomingRayDirection (i + 1) : ℂ) ∈ _
      exact neg_rotation_mem_openAngularSector hθ hδforward hρ hρbound
    · change 2 * S.trim < (J.edgeCoordinate i (J.vertex (i + 1) +
          planeComplexEquiv.symm (zneg * (J.incomingRayDirection (i + 1) : ℂ)))).re ∧
        (J.edgeCoordinate i (J.vertex (i + 1) +
          planeComplexEquiv.symm (zneg * (J.incomingRayDirection (i + 1) : ℂ)))).re <
            J.edgeLength i - 2 * S.trim ∧
        0 < (J.edgeCoordinate i (J.vertex (i + 1) +
          planeComplexEquiv.symm (zneg * (J.incomingRayDirection (i + 1) : ℂ)))).im ∧
        (J.edgeCoordinate i (J.vertex (i + 1) +
          planeComplexEquiv.symm (zneg * (J.incomingRayDirection (i + 1) : ℂ)))).im < S.width
      rw [J.edgeCoordinate_terminal_ray]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        zero_sub]
      rw [hznegre]
      refine ⟨by linarith, by linarith, neg_pos.mpr hznegim, ?_⟩
      rw [← abs_of_neg hznegim]
      exact hznegabsimlt
  · refine ⟨J.vertex (i + 1) + planeComplexEquiv.symm
        (zpos * (J.incomingRayDirection (i + 1) : ℂ)), ?_, ?_⟩
    · refine ⟨zpos * (J.incomingRayDirection (i + 1) : ℂ), ?_, rfl⟩
      change ((ρ : ℂ) * (Circle.exp θ : ℂ)) *
        (J.incomingRayDirection (i + 1) : ℂ) ∈ _
      exact pos_rotation_mem_openAngularSector hθ hδbackward hρ hρbound
    · change 2 * S.trim < (J.edgeCoordinate i (J.vertex (i + 1) +
          planeComplexEquiv.symm (zpos * (J.incomingRayDirection (i + 1) : ℂ)))).re ∧
        (J.edgeCoordinate i (J.vertex (i + 1) +
          planeComplexEquiv.symm (zpos * (J.incomingRayDirection (i + 1) : ℂ)))).re <
            J.edgeLength i - 2 * S.trim ∧
        -S.width < (J.edgeCoordinate i (J.vertex (i + 1) +
          planeComplexEquiv.symm (zpos * (J.incomingRayDirection (i + 1) : ℂ)))).im ∧
        (J.edgeCoordinate i (J.vertex (i + 1) +
          planeComplexEquiv.symm (zpos * (J.incomingRayDirection (i + 1) : ℂ)))).im < 0
      rw [J.edgeCoordinate_terminal_ray]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        zero_sub]
      refine ⟨by linarith, by linarith, ?_, neg_neg_of_pos hzposim⟩
      have := (abs_lt.mp hzposabsim).2
      linarith



theorem isPathConnected_iUnion_of_reflTransGen {X ι : Type*} [TopologicalSpace X] [Nonempty ι]
    {s : ι → Set X} (hs : ∀ i, IsPathConnected (s i))
    (hgraph : ∀ i j, Relation.ReflTransGen
      (fun a b : ι => (s a ∩ s b).Nonempty) i j) :
    IsPathConnected (⋃ i, s i) := by
  have hchain : ∀ i j, Relation.ReflTransGen
      (fun a b : ι => (s a ∩ s b).Nonempty) i j →
      ∃ p : Set ι, i ∈ p ∧ j ∈ p ∧ IsPathConnected (⋃ k ∈ p, s k) := by
    intro i j hij
    induction hij with
    | refl =>
        refine ⟨{i}, Set.mem_singleton i, Set.mem_singleton i, ?_⟩
        simpa using hs i
    | @tail j k _ hjk ih =>
        obtain ⟨p, hip, hjp, hp⟩ := ih
        refine ⟨insert k p, Set.mem_insert_of_mem k hip, Set.mem_insert k p, ?_⟩
        rw [Set.biUnion_insert]
        refine (hs k).union hp ?_
        exact hjk.mono fun x hx =>
          ⟨hx.2, Set.mem_iUnion₂.mpr ⟨j, hjp, hx.1⟩⟩
  rw [isPathConnected_iff]
  constructor
  · exact Nonempty.elim ‹Nonempty ι› fun i =>
      ⟨(hs i).nonempty.some, Set.mem_iUnion.mpr ⟨i, (hs i).nonempty.some_mem⟩⟩
  · intro x hx y hy
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨p, hip, hjp, hp⟩ := hchain i j (hgraph i j)
    exact (hp.joinedIn x (Set.mem_iUnion₂.mpr ⟨i, hip, hxi⟩)
      y (Set.mem_iUnion₂.mpr ⟨j, hjp, hyj⟩)).mono
        (Set.iUnion₂_subset fun k _ => Set.subset_iUnion s k)

private noncomputable def forwardEdgePatch (S : J.StripScales) (i : ZMod J.n) : Set Plane :=
  J.vertexForwardSector i (3 * S.trim) ∪ J.edgePositiveSide i S.trim S.width

private noncomputable def backwardEdgePatch (S : J.StripScales) (i : ZMod J.n) : Set Plane :=
  J.vertexBackwardSector i (3 * S.trim) ∪ J.edgeNegativeSide i S.trim S.width

theorem StripScales.isPathConnected_stripForwardPieces (S : J.StripScales) :
    IsPathConnected (J.stripForwardPieces S) := by
  have hpatch : ∀ i : ZMod J.n, IsPathConnected (J.forwardEdgePatch S i) := by
    intro i
    exact (J.isPathConnected_vertexForwardSector i (by linarith [S.trim_pos])).union
      (J.isPathConnected_edgePositiveSide i S.width_pos (by
        linarith [S.edge_long i, S.trim_pos]))
      (S.initial_edge_side_intersections J i).1
  have hstep : ∀ i : ZMod J.n,
      (J.forwardEdgePatch S i ∩ J.forwardEdgePatch S (i + 1)).Nonempty := by
    intro i
    obtain ⟨x, hxvertex, hxedge⟩ := (S.terminal_edge_side_intersections J i).1
    exact ⟨x, Or.inr hxedge, Or.inl hxvertex⟩
  have hconnected : IsPathConnected (⋃ i : ZMod J.n, J.forwardEdgePatch S i) := by
    apply isPathConnected_iUnion_of_reflTransGen hpatch
    intro i j
    have hwalk : ∀ m : ℕ, Relation.ReflTransGen
        (fun a b : ZMod J.n => (J.forwardEdgePatch S a ∩ J.forwardEdgePatch S b).Nonempty)
        i (i + (m : ZMod J.n)) := by
      intro m
      induction m with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ m ih =>
          apply Relation.ReflTransGen.tail ih
          rw [Nat.cast_succ]
          convert hstep (i + (m : ZMod J.n)) using 1; ring_nf
    convert hwalk (j - i).val using 1
    rw [ZMod.natCast_zmod_val]
    ring
  have heq : (⋃ i : ZMod J.n, J.forwardEdgePatch S i) = J.stripForwardPieces S := by
    ext x
    simp only [forwardEdgePatch, stripForwardPieces, Set.mem_iUnion, Set.mem_union]
    aesop
  rwa [heq] at hconnected

theorem StripScales.isPathConnected_stripBackwardPieces (S : J.StripScales) :
    IsPathConnected (J.stripBackwardPieces S) := by
  have hpatch : ∀ i : ZMod J.n, IsPathConnected (J.backwardEdgePatch S i) := by
    intro i
    exact (J.isPathConnected_vertexBackwardSector i (by linarith [S.trim_pos])).union
      (J.isPathConnected_edgeNegativeSide i S.width_pos (by
        linarith [S.edge_long i, S.trim_pos]))
      (S.initial_edge_side_intersections J i).2
  have hstep : ∀ i : ZMod J.n,
      (J.backwardEdgePatch S i ∩ J.backwardEdgePatch S (i + 1)).Nonempty := by
    intro i
    obtain ⟨x, hxvertex, hxedge⟩ := (S.terminal_edge_side_intersections J i).2
    exact ⟨x, Or.inr hxedge, Or.inl hxvertex⟩
  have hconnected : IsPathConnected (⋃ i : ZMod J.n, J.backwardEdgePatch S i) := by
    apply isPathConnected_iUnion_of_reflTransGen hpatch
    intro i j
    have hwalk : ∀ m : ℕ, Relation.ReflTransGen
        (fun a b : ZMod J.n =>
          (J.backwardEdgePatch S a ∩ J.backwardEdgePatch S b).Nonempty)
        i (i + (m : ZMod J.n)) := by
      intro m
      induction m with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ m ih =>
          apply Relation.ReflTransGen.tail ih
          rw [Nat.cast_succ]
          convert hstep (i + (m : ZMod J.n)) using 1; ring_nf
    convert hwalk (j - i).val using 1
    rw [ZMod.natCast_zmod_val]
    ring
  have heq : (⋃ i : ZMod J.n, J.backwardEdgePatch S i) = J.stripBackwardPieces S := by
    ext x
    simp only [backwardEdgePatch, stripBackwardPieces, Set.mem_iUnion, Set.mem_union]
    aesop
  rwa [heq] at hconnected

 
theorem StripScales.carrier_subset_closure_stripPieces (S : J.StripScales) :
    J.carrier ⊆ closure (J.stripForwardPieces S) ∩ closure (J.stripBackwardPieces S) := by
  intro x hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨s, hs, hcoord⟩ := J.edgeCoordinate_mem_real_Icc i hxi
  have hxinv : J.edgeCoordinateInv i (s : ℂ) = x := by
    rw [← hcoord, J.edgeCoordinateInv_edgeCoordinate]
  have hforwardVertex : ∀ k : ZMod J.n,
      J.vertexForwardSector k (3 * S.trim) ⊆ J.stripForwardPieces S := by
    intro k y hy
    exact Or.inl (Set.mem_iUnion.mpr ⟨k, hy⟩)
  have hbackwardVertex : ∀ k : ZMod J.n,
      J.vertexBackwardSector k (3 * S.trim) ⊆ J.stripBackwardPieces S := by
    intro k y hy
    exact Or.inl (Set.mem_iUnion.mpr ⟨k, hy⟩)
  have hforwardEdge : J.edgePositiveSide i S.trim S.width ⊆ J.stripForwardPieces S := by
    intro y hy
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)
  have hbackwardEdge : J.edgeNegativeSide i S.trim S.width ⊆ J.stripBackwardPieces S := by
    intro y hy
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)
  by_cases hsource : s ≤ 3 * S.trim
  · have hlocal := J.outgoingRay_mem_closure_vertexSectors i
      (by linarith [S.trim_pos] : 0 < 3 * S.trim) ⟨hs.1, hsource⟩
    have hlocal' : x ∈ closure (J.vertexForwardSector i (3 * S.trim)) ∩
        closure (J.vertexBackwardSector i (3 * S.trim)) := by
      rw [← hxinv]
      simpa only [edgeCoordinateInv] using hlocal
    exact ⟨closure_mono (hforwardVertex i) hlocal'.1,
      closure_mono (hbackwardVertex i) hlocal'.2⟩
  by_cases hterminal : J.edgeLength i - s ≤ 3 * S.trim
  · let y : Plane := J.vertex (i + 1) + planeComplexEquiv.symm
        (((J.edgeLength i - s : ℝ) : ℂ) * (J.incomingRayDirection (i + 1) : ℂ))
    have hycoord : J.edgeCoordinate i y = (s : ℂ) := by
      dsimp [y]
      rw [J.edgeCoordinate_terminal_ray]
      norm_num
    have hy : y = x := by
      calc
        y = J.edgeCoordinateInv i (J.edgeCoordinate i y) :=
          (J.edgeCoordinateInv_edgeCoordinate i y).symm
        _ = J.edgeCoordinateInv i (s : ℂ) := by rw [hycoord]
        _ = x := hxinv
    have hradius : J.edgeLength i - s ∈ Set.Icc (0 : ℝ) (3 * S.trim) :=
      ⟨sub_nonneg.mpr hs.2, hterminal⟩
    have hlocal := J.incomingRay_mem_closure_vertexSectors (i + 1)
      (by linarith [S.trim_pos] : 0 < 3 * S.trim) hradius
    have hlocal' : x ∈ closure (J.vertexForwardSector (i + 1) (3 * S.trim)) ∩
        closure (J.vertexBackwardSector (i + 1) (3 * S.trim)) := by
      rw [← hy]
      exact hlocal
    exact ⟨closure_mono (hforwardVertex (i + 1)) hlocal'.1,
      closure_mono (hbackwardVertex (i + 1)) hlocal'.2⟩
  · have hscentral : s ∈ Set.Icc (2 * S.trim) (J.edgeLength i - 2 * S.trim) := by
      constructor <;> linarith [S.trim_pos]
    have hlen : 4 * S.trim < J.edgeLength i := by
      linarith [S.edge_long i, S.trim_pos]
    have hpos := J.edgeAxis_mem_closure_positiveSide i S.width_pos hlen hscentral
    have hneg := J.edgeAxis_mem_closure_negativeSide i S.width_pos hlen hscentral
    rw [hxinv] at hpos hneg
    exact ⟨closure_mono hforwardEdge hpos, closure_mono hbackwardEdge hneg⟩

theorem StripScales.carrier_subset_closure_stripForwardPieces (S : J.StripScales) :
    J.carrier ⊆ closure (J.stripForwardPieces S) := fun _ hx =>
  (S.carrier_subset_closure_stripPieces J hx).1

theorem StripScales.carrier_subset_closure_stripBackwardPieces (S : J.StripScales) :
    J.carrier ⊆ closure (J.stripBackwardPieces S) := fun _ hx =>
  (S.carrier_subset_closure_stripPieces J hx).2


theorem exists_segment_to_open_neighborhood {N : Set Plane} (hN : IsOpen N)
    (hcarrierN : J.carrier ⊆ N) {P : Plane} (hP : P ∉ J.carrier) :
    ∃ Q ∈ N \ J.carrier, segment ℝ P Q ⊆ J.carrierᶜ := by
  obtain ⟨z, hzcarrier, -, hvis⟩ :=
    J.isClosed_carrier.exists_wbtw_isVisible (J.vertex_mem_carrier 0) P
  have hPz : P ≠ z := fun h => hP (h ▸ hzcarrier)
  have hzclosure : z ∈ closure (openSegment ℝ P z) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ P z)
  obtain ⟨Q, hQN, hQopen⟩ := (mem_closure_iff.mp hzclosure) N hN (hcarrierN hzcarrier)
  have hQstrict : Sbtw ℝ P Q z := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    constructor
    · rwa [← openSegment_eq_image_lineMap]
    · exact hPz
  have hQcarrier : Q ∉ J.carrier := fun hQ => hvis hQ hQstrict
  refine ⟨Q, ⟨hQN, hQcarrier⟩, ?_⟩
  intro X hX hXcarrier
  rcases eq_or_ne X P with rfl | hXP
  · exact hP hXcarrier
  rcases eq_or_ne X Q with rfl | hXQ
  · exact hQcarrier hXcarrier
  have hXstrict : Sbtw ℝ P X Q :=
    ⟨mem_segment_iff_wbtw.mp hX, hXP, hXQ⟩
  exact hvis hXcarrier (hQstrict.trans_left hXstrict)


noncomputable def crossingX (v w : Plane) (y : ℝ) : ℝ :=
  v 0 + (y - v 1) / (w 1 - v 1) * (w 0 - v 0)



def EdgeCrossed (i : ZMod J.n) (P : Plane) : Prop :=
  ((J.vertex i) 1 ≤ P 1 ∧ P 1 < (J.vertex (i + 1)) 1 ∨
    (J.vertex (i + 1)) 1 ≤ P 1 ∧ P 1 < (J.vertex i) 1) ∧
  crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) < P 0

open scoped Classical in


noncomputable def index (P : Plane) : ℕ :=
  (Finset.univ.filter fun i : ZMod J.n => J.EdgeCrossed i P).card % 2

theorem index_lt_two (P : Plane) : J.index P < 2 :=
  Nat.mod_lt _ (by norm_num)

 
theorem height_le_max_of_mem_segment {v w q : Plane} (hq : q ∈ segment ℝ v w) :
    q 1 ≤ max (v 1) (w 1) := by
  rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : (a • v + b • w) 1 = a * v 1 + b * w 1 := by
    simp
  rw [h1]
  calc a * v 1 + b * w 1 ≤ a * max (v 1) (w 1) + b * max (v 1) (w 1) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max (v 1) (w 1) := by rw [← add_mul, hab, one_mul]

 
theorem min_le_height_of_mem_segment {v w q : Plane} (hq : q ∈ segment ℝ v w) :
    min (v 1) (w 1) ≤ q 1 := by
  rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : (a • v + b • w) 1 = a * v 1 + b * w 1 := by
    simp
  rw [h1]
  calc min (v 1) (w 1) = a * min (v 1) (w 1) + b * min (v 1) (w 1) := by
        rw [← add_mul, hab, one_mul]
    _ ≤ a * v 1 + b * w 1 := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _

 
theorem height_le_of_mem_carrier {q : Plane} (hq : q ∈ J.carrier) :
    ∃ i : ZMod J.n, q 1 ≤ (J.vertex i) 1 := by
  rcases Set.mem_iUnion.mp hq with ⟨i, hqi⟩
  rcases le_total ((J.vertex i) 1) ((J.vertex (i + 1)) 1) with h | h
  · exact ⟨i + 1, by simpa [max_eq_right h] using height_le_max_of_mem_segment hqi⟩
  · exact ⟨i, by simpa [max_eq_left h] using height_le_max_of_mem_segment hqi⟩

 
theorem index_eq_zero_of_high {P : Plane} (hP : ∀ i : ZMod J.n, (J.vertex i) 1 < P 1) :
    J.index P = 0 := by
  classical
  have hempty : (Finset.univ.filter fun i : ZMod J.n => J.EdgeCrossed i P) = ∅ := by
    apply Finset.filter_false_of_mem
    intro i _
    rintro ⟨hy | hy, -⟩
    · exact absurd hy.2 (not_lt.mpr (hP (i + 1)).le)
    · exact absurd hy.2 (not_lt.mpr (hP i).le)
  simp [index, hempty]

 
theorem notMem_carrier_of_high {P : Plane} (hP : ∀ i : ZMod J.n, (J.vertex i) 1 < P 1) :
    P ∉ J.carrier := by
  intro hmem
  rcases J.height_le_of_mem_carrier hmem with ⟨i, hi⟩
  exact absurd hi (not_le.mpr (hP i))

 
theorem exists_index_eq_zero : ∃ P : Plane, P ∉ J.carrier ∧ J.index P = 0 := by
  classical
  obtain ⟨ymax, hymax⟩ : ∃ y, ∀ i : ZMod J.n, (J.vertex i) 1 ≤ y := by
    set g : ZMod J.n → ℝ := fun i => (J.vertex i) 1 with hg
    exact ⟨(Finset.univ.image g).max' (by simp),
      fun i => Finset.le_max' _ (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i))⟩
  set P : Plane := (WithLp.toLp 2 ![0, ymax + 1] : Plane) with hPdef
  have hP1 : P 1 = ymax + 1 := rfl
  have hhigh : ∀ i : ZMod J.n, (J.vertex i) 1 < P 1 := by
    intro i
    rw [hP1]
    exact lt_of_le_of_lt (hymax i) (by linarith)
  exact ⟨P, J.notMem_carrier_of_high hhigh, J.index_eq_zero_of_high hhigh⟩


theorem mem_segment_of_horizontal {a b P : Plane} (ha : a 1 = P 1) (hb : b 1 = P 1)
    (hax : a 0 ≤ P 0) (hxb : P 0 ≤ b 0) : P ∈ segment ℝ a b := by
  rcases eq_or_lt_of_le (hax.trans hxb) with hab | hab
  · have hPa : P = a := by
      apply plane_ext
      · exact le_antisymm (by rw [hab]; exact hxb) hax
      · exact ha.symm
    rw [hPa]
    exact left_mem_segment ℝ a b
  · set t : ℝ := (P 0 - a 0) / (b 0 - a 0) with ht
    have hden : (0 : ℝ) < b 0 - a 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hden]
      linarith
    have hpt : (1 - t) • a + t • b = P := by
      apply plane_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [ht]
        field_simp
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [ha, hb]
        ring
    exact ⟨1 - t, t, by linarith, ht0, by ring, hpt⟩

variable (J : PolygonalCircle)

open Classical in
 
noncomputable def leftVertices (P : Plane) : Finset (ZMod J.n) :=
  Finset.univ.filter fun k => (J.vertex k) 1 = P 1 ∧ (J.vertex k) 0 < P 0

open Classical in


noncomputable def upLeftEdges (P : Plane) : Finset (ZMod J.n) :=
  Finset.univ.filter fun i =>
    ((J.vertex i) 1 = P 1 ∧ (J.vertex i) 0 < P 0 ∧ P 1 < (J.vertex (i + 1)) 1) ∨
    ((J.vertex (i + 1)) 1 = P 1 ∧ (J.vertex (i + 1)) 0 < P 0 ∧ P 1 < (J.vertex i) 1)

open Classical in


noncomputable def downLeftEdges (P : Plane) : Finset (ZMod J.n) :=
  Finset.univ.filter fun i =>
    ((J.vertex i) 1 = P 1 ∧ (J.vertex i) 0 < P 0 ∧ (J.vertex (i + 1)) 1 < P 1) ∨
    ((J.vertex (i + 1)) 1 = P 1 ∧ (J.vertex (i + 1)) 0 < P 0 ∧ (J.vertex i) 1 < P 1)



theorem left_of_horizontal_partner {P : Plane} (hP : P ∉ J.carrier) {k : ZMod J.n}
    (hk1 : (J.vertex k) 1 = P 1) (hk0 : (J.vertex k) 0 < P 0)
    {l : ZMod J.n} (hl1 : (J.vertex l) 1 = P 1)
    (hedge : segment ℝ (J.vertex k) (J.vertex l) ⊆ J.carrier ∨
      segment ℝ (J.vertex l) (J.vertex k) ⊆ J.carrier) :
    (J.vertex l) 0 < P 0 := by
  by_contra hge
  rw [not_lt] at hge
  have hmem : P ∈ segment ℝ (J.vertex k) (J.vertex l) :=
    mem_segment_of_horizontal hk1 hl1 hk0.le hge
  rcases hedge with h | h
  · exact hP (h hmem)
  · refine hP (h ?_)
    rw [segment_symm]
    exact hmem

 
theorem edgeSegment_subset_carrier (i : ZMod J.n) :
    segment ℝ (J.vertex i) (J.vertex (i + 1)) ⊆ J.carrier :=
  fun _ hx => Set.mem_iUnion.mpr ⟨i, hx⟩

open Classical in
 
theorem upLeft_card_add_downLeft_card_even {P : Plane} (hP : P ∉ J.carrier) :
    Even ((J.upLeftEdges P).card + (J.downLeftEdges P).card) := by
  classical
  set h : ℝ := P 1 with hh
   
  set A : Finset (ZMod J.n) := Finset.univ.filter fun i =>
    ((J.vertex i) 1 = h ∧ (J.vertex i) 0 < P 0) ∧ (J.vertex (i + 1)) 1 ≠ h with hA
  set B : Finset (ZMod J.n) := Finset.univ.filter fun i =>
    ((J.vertex (i + 1)) 1 = h ∧ (J.vertex (i + 1)) 0 < P 0) ∧ (J.vertex i) 1 ≠ h with hB
   
  have hsplit : (J.upLeftEdges P).card + (J.downLeftEdges P).card = A.card + B.card := by
    have hUD : J.upLeftEdges P ∪ J.downLeftEdges P = A ∪ B := by
      ext i
      simp only [upLeftEdges, downLeftEdges, hA, hB, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨h1, h0, hup⟩ | ⟨h1, h0, hup⟩) | (⟨h1, h0, hdn⟩ | ⟨h1, h0, hdn⟩))
        · exact Or.inl ⟨⟨h1, h0⟩, (ne_of_lt hup).symm⟩
        · exact Or.inr ⟨⟨h1, h0⟩, (ne_of_lt hup).symm⟩
        · exact Or.inl ⟨⟨h1, h0⟩, ne_of_lt hdn⟩
        · exact Or.inr ⟨⟨h1, h0⟩, ne_of_lt hdn⟩
      · rintro (⟨⟨h1, h0⟩, hne⟩ | ⟨⟨h1, h0⟩, hne⟩)
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr (Or.inl ⟨h1, h0, hlt⟩)
          · exact Or.inl (Or.inl ⟨h1, h0, hgt⟩)
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr (Or.inr ⟨h1, h0, hlt⟩)
          · exact Or.inl (Or.inr ⟨h1, h0, hgt⟩)
    have hUDdisj : Disjoint (J.upLeftEdges P) (J.downLeftEdges P) := by
      rw [Finset.disjoint_left]
      intro i hiU hiD
      simp only [upLeftEdges, downLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        at hiU hiD
      rcases hiU with ⟨h1, -, hup⟩ | ⟨h1, -, hup⟩ <;>
        rcases hiD with ⟨h1', -, hdn⟩ | ⟨h1', -, hdn⟩ <;> linarith
    have hABdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
      exact hiB.2 hiA.1.1
    rw [← Finset.card_union_of_disjoint hUDdisj, ← Finset.card_union_of_disjoint hABdisj, hUD]
   
  have hAcount : A.card +
      ((J.leftVertices P).filter fun k => (J.vertex (k + 1)) 1 = h).card =
        (J.leftVertices P).card := by
    have hdisj : Disjoint A ((J.leftVertices P).filter fun k => (J.vertex (k + 1)) 1 = h) := by
      rw [Finset.disjoint_left]
      intro i hiA hiL
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiL
      exact hiA.2 hiL.2
    have hunion : A ∪ ((J.leftVertices P).filter fun k => (J.vertex (k + 1)) 1 = h) =
        J.leftVertices P := by
      ext i
      simp only [hA, leftVertices, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, hh]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
   
  have hBcount : B.card +
      ((J.leftVertices P).filter fun k => (J.vertex (k - 1)) 1 = h).card =
        (J.leftVertices P).card := by
    have hBimg : B = ((J.leftVertices P).filter fun k => ¬ (J.vertex (k - 1)) 1 = h).image
        (fun k => k - 1) := by
      ext i
      simp only [hB, leftVertices, Finset.mem_filter, Finset.mem_univ, true_and, hh,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h0⟩, hne⟩
        exact ⟨i + 1, ⟨⟨h1, h0⟩, by simpa using hne⟩, by ring⟩
      · rintro ⟨k, ⟨⟨h1, h0⟩, hne⟩, rfl⟩
        refine ⟨⟨by simpa using h1, by simpa using h0⟩, by simpa using hne⟩
    have himgcard : B.card =
        ((J.leftVertices P).filter fun k => ¬ (J.vertex (k - 1)) 1 = h).card := by
      rw [hBimg]
      exact Finset.card_image_of_injective _ sub_left_injective
    have hdisj : Disjoint ((J.leftVertices P).filter fun k => ¬ (J.vertex (k - 1)) 1 = h)
        ((J.leftVertices P).filter fun k => (J.vertex (k - 1)) 1 = h) := by
      rw [Finset.disjoint_left]
      intro i hiA hiL
      simp only [Finset.mem_filter] at hiA hiL
      exact hiA.2 hiL.2
    have hunion : ((J.leftVertices P).filter fun k => ¬ (J.vertex (k - 1)) 1 = h) ∪
        ((J.leftVertices P).filter fun k => (J.vertex (k - 1)) 1 = h) = J.leftVertices P := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [himgcard, ← Finset.card_union_of_disjoint hdisj, hunion]
   
  have hhoriz : ((J.leftVertices P).filter fun k => (J.vertex (k + 1)) 1 = h).card =
      ((J.leftVertices P).filter fun k => (J.vertex (k - 1)) 1 = h).card := by
    apply Finset.card_bij (fun k _ => k + 1)
    · intro k hk
      simp only [leftVertices, Finset.mem_filter, Finset.mem_univ, true_and, hh] at hk ⊢
      obtain ⟨⟨h1, h0⟩, hpart⟩ := hk
      have hleft : (J.vertex (k + 1)) 0 < P 0 :=
        J.left_of_horizontal_partner hP h1 h0 hpart
          (Or.inl (J.edgeSegment_subset_carrier k))
      exact ⟨⟨hpart, hleft⟩, by simpa using h1⟩
    · intro a _ b _ hab
      exact add_left_injective 1 hab
    · intro k hk
      simp only [leftVertices, Finset.mem_filter, Finset.mem_univ, true_and, hh] at hk
      obtain ⟨⟨h1, h0⟩, hpart⟩ := hk
      refine ⟨k - 1, ?_, by ring⟩
      simp only [leftVertices, Finset.mem_filter, Finset.mem_univ, true_and, hh]
      have hseg : segment ℝ (J.vertex (k - 1)) (J.vertex k) ⊆ J.carrier := by
        have hsub := J.edgeSegment_subset_carrier (k - 1)
        rwa [show k - 1 + 1 = k by ring] at hsub
      have hleft : (J.vertex (k - 1)) 0 < P 0 :=
        J.left_of_horizontal_partner hP h1 h0 (l := k - 1) hpart (Or.inr hseg)
      exact ⟨⟨hpart, hleft⟩, by rwa [show k - 1 + 1 = k by ring]⟩
  rw [hsplit, Nat.even_iff]
  omega

 

theorem continuous_coord (j : Fin 2) : Continuous fun v : Plane => v j :=
  PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) j

 
theorem continuous_crossingX (v w : Plane) :
    Continuous fun Q : Plane => crossingX v w (Q 1) := by
  unfold crossingX
  fun_prop

@[simp] theorem crossingX_left (v w : Plane) : crossingX v w (v 1) = v 0 := by
  unfold crossingX
  simp

theorem crossingX_right (v w : Plane) (hne : v 1 ≠ w 1) : crossingX v w (w 1) = w 0 := by
  unfold crossingX
  field_simp
  ring

end PolygonalCircle

namespace PolygonalCircle

variable (J : PolygonalCircle)



theorem mem_edgeSegment_of_crossing {P : Plane} (i : ZMod J.n)
    (hy : ((J.vertex i) 1 ≤ P 1 ∧ P 1 < (J.vertex (i + 1)) 1) ∨
      ((J.vertex (i + 1)) 1 ≤ P 1 ∧ P 1 < (J.vertex i) 1))
    (hx : crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) = P 0) :
    P ∈ J.edgeSegment i := by
  have hab : (J.vertex (i + 1)) 1 - (J.vertex i) 1 ≠ 0 := by
    intro hz
    rw [sub_eq_zero] at hz
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  set t : ℝ := (P 1 - (J.vertex i) 1) / ((J.vertex (i + 1)) 1 - (J.vertex i) 1) with htdef
  have ht0 : 0 ≤ t := by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_of_lt (div_pos_of_neg_of_neg (by linarith) (by linarith))
  have ht1 : t ≤ 1 := by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [htdef, div_le_one (by linarith)]
      linarith
    · rw [htdef, div_le_one_of_neg (by linarith)]
      linarith
  have hpt : (1 - t) • J.vertex i + t • J.vertex (i + 1) = P := by
    have hcx := hx
    unfold crossingX at hcx
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← hcx, htdef]
      field_simp
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [htdef]
      field_simp
      ring
  exact ⟨1 - t, t, by linarith, ht0, by ring, hpt⟩

 
theorem mem_carrier_of_crossing {P : Plane} (i : ZMod J.n)
    (hy : ((J.vertex i) 1 ≤ P 1 ∧ P 1 < (J.vertex (i + 1)) 1) ∨
      ((J.vertex (i + 1)) 1 ≤ P 1 ∧ P 1 < (J.vertex i) 1))
    (hx : crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) = P 0) :
    P ∈ J.carrier :=
  J.edgeSegment_subset_carrier i (J.mem_edgeSegment_of_crossing i hy hx)



theorem crossingX_eq_of_mem_edgeSegment {P : Plane} {i : ZMod J.n}
    (horiz : (J.vertex i) 1 ≠ (J.vertex (i + 1)) 1) (hP : P ∈ J.edgeSegment i) :
    crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) = P 0 := by
  rcases hP with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  unfold crossingX
  have hden : (J.vertex (i + 1)) 1 - (J.vertex i) 1 ≠ 0 :=
    sub_ne_zero.mpr horiz.symm
  have haeq : a = 1 - b := by linarith
  have hquot :
      (a * (J.vertex i) 1 + b * (J.vertex (i + 1)) 1 - (J.vertex i) 1) /
          ((J.vertex (i + 1)) 1 - (J.vertex i) 1) = b := by
    rw [haeq]
    field_simp [hden]
    ring
  rw [hquot]
  rw [haeq]
  ring



theorem strict_height_band_of_mem_edgeSegment {P : Plane} {i : ZMod J.n}
    (hP : P ∈ J.edgeSegment i)
    (hheight : ∀ k : ZMod J.n, P 1 ≠ (J.vertex k) 1) :
    ((J.vertex i) 1 < P 1 ∧ P 1 < (J.vertex (i + 1)) 1) ∨
      ((J.vertex (i + 1)) 1 < P 1 ∧ P 1 < (J.vertex i) 1) := by
  have hlo := min_le_height_of_mem_segment hP
  have hhi := height_le_max_of_mem_segment hP
  rcases lt_trichotomy ((J.vertex i) 1) ((J.vertex (i + 1)) 1) with hlt | heq | hgt
  · left
    rw [min_eq_left hlt.le] at hlo
    rw [max_eq_right hlt.le] at hhi
    exact ⟨lt_of_le_of_ne hlo (hheight i).symm,
      lt_of_le_of_ne hhi (hheight (i + 1))⟩
  · have hlo' := hlo
    have hhi' := hhi
    simp only [heq, min_self] at hlo'
    simp only [heq, max_self] at hhi'
    have hPeq : P 1 = (J.vertex (i + 1)) 1 := le_antisymm hhi' hlo'
    exact (hheight (i + 1) hPeq).elim
  · right
    rw [min_eq_right hgt.le] at hlo
    rw [max_eq_left hgt.le] at hhi
    exact ⟨lt_of_le_of_ne hlo (hheight (i + 1)).symm,
      lt_of_le_of_ne hhi (hheight i)⟩

 
theorem edge_eq_of_mem_edgeSegments_of_height_ne_vertices {P : Plane} {i j : ZMod J.n}
    (hi : P ∈ J.edgeSegment i) (hj : P ∈ J.edgeSegment j)
    (hheight : ∀ k : ZMod J.n, P 1 ≠ (J.vertex k) 1) : i = j := by
  by_contra hij
  by_cases hij' : i = j + 1
  · have hmem : P ∈ J.edgeSegment j ∩ J.edgeSegment (j + 1) := by
      simpa [hij'] using And.intro hj hi
    have hinter : J.edgeSegment j ∩ J.edgeSegment (j + 1) = {J.vertex (j + 1)} := by
      simpa only [edgeSegment, add_assoc, one_add_one_eq_two] using J.consecutive_inter j
    have hvertex : P = J.vertex (j + 1) := by
      rw [hinter] at hmem
      exact hmem
    exact hheight (j + 1) (congrArg (fun q : Plane => q 1) hvertex)
  by_cases hji' : j = i + 1
  · have hmem : P ∈ J.edgeSegment i ∩ J.edgeSegment (i + 1) := by
      simpa [hji'] using And.intro hi hj
    have hinter : J.edgeSegment i ∩ J.edgeSegment (i + 1) = {J.vertex (i + 1)} := by
      simpa only [edgeSegment, add_assoc, one_add_one_eq_two] using J.consecutive_inter i
    have hvertex : P = J.vertex (i + 1) := by
      rw [hinter] at hmem
      exact hmem
    exact hheight (i + 1) (congrArg (fun q : Plane => q 1) hvertex)
  · have hdisj := J.nonadjacent_disjoint i j hij hij' hji'
    have hmem : P ∈ J.edgeSegment i ∩ J.edgeSegment j := ⟨hi, hj⟩
    rw [edgeSegment, edgeSegment, hdisj] at hmem
    exact hmem



theorem exists_nonhorizontal_edge :
    ∃ i : ZMod J.n, (J.vertex i) 1 ≠ (J.vertex (i + 1)) 1 := by
  classical
  by_contra hnone
  push Not at hnone
  set xs : Finset ℝ := Finset.univ.image fun i : ZMod J.n => (J.vertex i) 0 with hxs
  have hxsne : xs.Nonempty := by simp [hxs]
  set xmin : ℝ := xs.min' hxsne with hxmin
  obtain ⟨k, -, hkx⟩ := Finset.mem_image.mp (xs.min'_mem hxsne)
  have hkmin : ∀ i : ZMod J.n, (J.vertex k) 0 ≤ (J.vertex i) 0 := by
    intro i
    rw [hkx]
    exact Finset.min'_le xs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hprevY : (J.vertex (k - 1)) 1 = (J.vertex k) 1 := by
    simpa using hnone (k - 1)
  have hnextY : (J.vertex k) 1 = (J.vertex (k + 1)) 1 := hnone k
  have hprevNe : J.vertex (k - 1) ≠ J.vertex k := by
    simpa using J.adjacent_ne (k - 1)
  have hnextNe : J.vertex k ≠ J.vertex (k + 1) := J.adjacent_ne k
  have hprevXne : (J.vertex (k - 1)) 0 ≠ (J.vertex k) 0 := by
    intro hx
    exact hprevNe (plane_ext hx hprevY)
  have hnextXne : (J.vertex k) 0 ≠ (J.vertex (k + 1)) 0 := by
    intro hx
    exact hnextNe (plane_ext hx hnextY)
  have hprevX : (J.vertex k) 0 < (J.vertex (k - 1)) 0 :=
    lt_of_le_of_ne (hkmin (k - 1)) hprevXne.symm
  have hnextX : (J.vertex k) 0 < (J.vertex (k + 1)) 0 :=
    lt_of_le_of_ne (hkmin (k + 1)) hnextXne
  set xmid : ℝ :=
    ((J.vertex k) 0 + min ((J.vertex (k - 1)) 0) ((J.vertex (k + 1)) 0)) / 2
      with hxmid
  set q : Plane := (WithLp.toLp 2 ![xmid, (J.vertex k) 1] : Plane) with hq
  have hkxmid : (J.vertex k) 0 < xmid := by
    rw [hxmid]
    have := lt_min hprevX hnextX
    linarith
  have hxmidprev : xmid ≤ (J.vertex (k - 1)) 0 := by
    rw [hxmid]
    have hle := min_le_left ((J.vertex (k - 1)) 0) ((J.vertex (k + 1)) 0)
    have hlt := lt_min hprevX hnextX
    linarith
  have hxmidnext : xmid ≤ (J.vertex (k + 1)) 0 := by
    rw [hxmid]
    have hle := min_le_right ((J.vertex (k - 1)) 0) ((J.vertex (k + 1)) 0)
    have hlt := lt_min hprevX hnextX
    linarith
  have hqprev' : q ∈ segment ℝ (J.vertex k) (J.vertex (k - 1)) := by
    apply mem_segment_of_horizontal
    · rfl
    · exact hprevY
    · exact hkxmid.le
    · exact hxmidprev
  have hqprev : q ∈ J.edgeSegment (k - 1) := by
    rw [edgeSegment, show k - 1 + 1 = k by ring, segment_symm]
    exact hqprev'
  have hqnext : q ∈ J.edgeSegment k := by
    apply mem_segment_of_horizontal
    · rfl
    · exact hnextY.symm
    · exact hkxmid.le
    · exact hxmidnext
  have hinter : J.edgeSegment (k - 1) ∩ J.edgeSegment k = {J.vertex k} := by
    simp only [edgeSegment]
    convert J.consecutive_inter (k - 1) using 1
    all_goals ring_nf
  have hqeq : q = J.vertex k := by
    have hmem : q ∈ J.edgeSegment (k - 1) ∩ J.edgeSegment k := ⟨hqprev, hqnext⟩
    rw [hinter] at hmem
    exact hmem
  have hx := congrArg (fun p : Plane => p 0) hqeq
  change xmid = (J.vertex k) 0 at hx
  linarith

 
theorem not_edgeCrossed_of_horizontal {i : ZMod J.n}
    (hAB : (J.vertex i) 1 = (J.vertex (i + 1)) 1) (R : Plane) : ¬ J.EdgeCrossed i R := by
  rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩ <;> linarith



theorem eventually_edgeCrossed_iff {P : Plane} (hP : P ∉ J.carrier) (i : ZMod J.n) :
    ∀ᶠ Q in nhds P,
      (J.EdgeCrossed i Q ↔
        if i ∈ J.upLeftEdges P then P 1 ≤ Q 1
        else if i ∈ J.downLeftEdges P then Q 1 < P 1
        else J.EdgeCrossed i P) := by
  classical
  have hev_lt : ∀ c : ℝ, P 1 < c → ∀ᶠ Q : Plane in nhds P, Q 1 < c := fun c hc =>
    (isOpen_lt (continuous_coord 1) continuous_const).eventually_mem hc
  have hev_gt : ∀ c : ℝ, c < P 1 → ∀ᶠ Q : Plane in nhds P, c < Q 1 := fun c hc =>
    (isOpen_lt continuous_const (continuous_coord 1)).eventually_mem hc
  have hev_x_lt : crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) < P 0 →
      ∀ᶠ Q : Plane in nhds P, crossingX (J.vertex i) (J.vertex (i + 1)) (Q 1) < Q 0 :=
    fun hc => (isOpen_lt (continuous_crossingX _ _) (continuous_coord 0)).eventually_mem hc
  have hev_x_gt : P 0 < crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) →
      ∀ᶠ Q : Plane in nhds P, Q 0 < crossingX (J.vertex i) (J.vertex (i + 1)) (Q 1) :=
    fun hc => (isOpen_lt (continuous_coord 0) (continuous_crossingX _ _)).eventually_mem hc
  by_cases hU : i ∈ J.upLeftEdges P
  ·  
    simp only [hU, if_pos]
    have hU' := hU
    simp only [upLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hU'
    obtain ⟨hbase1, hbase0, htop⟩ | ⟨hbase1, hbase0, htop⟩ := hU'
    ·  
      have hcx : crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) < P 0 := by
        rw [← hbase1, crossingX_left]
        exact hbase0
      filter_upwards [hev_lt _ htop, hev_x_lt hcx] with Q hQtop hQx
      constructor
      · rintro ⟨⟨h1, -⟩ | ⟨h1, -⟩, -⟩
        · rw [← hbase1]; exact h1
        · linarith
      · intro hQ1
        exact ⟨Or.inl ⟨by rw [hbase1]; exact hQ1, hQtop⟩, hQx⟩
    ·  
      have hcx : crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) < P 0 := by
        rw [← hbase1, crossingX_right _ _ (by rw [hbase1]; exact ne_of_gt htop)]
        exact hbase0
      filter_upwards [hev_lt _ htop, hev_x_lt hcx] with Q hQtop hQx
      constructor
      · rintro ⟨⟨h1', -⟩ | ⟨h1, -⟩, -⟩
        · linarith
        · rw [← hbase1]; exact h1
      · intro hQ1
        exact ⟨Or.inr ⟨by rw [hbase1]; exact hQ1, hQtop⟩, hQx⟩
  by_cases hD : i ∈ J.downLeftEdges P
  ·  
    simp only [hU, hD, if_neg, if_pos, not_false_iff]
    have hD' := hD
    simp only [downLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hD'
    obtain ⟨hbase1, hbase0, hbot⟩ | ⟨hbase1, hbase0, hbot⟩ := hD'
    ·  
      have hcx : crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) < P 0 := by
        rw [← hbase1, crossingX_left]
        exact hbase0
      filter_upwards [hev_gt _ hbot, hev_x_lt hcx] with Q hQbot hQx
      constructor
      · rintro ⟨⟨h1, h2⟩ | ⟨-, h2⟩, -⟩
        · linarith
        · rw [← hbase1]; exact h2
      · intro hQ1
        exact ⟨Or.inr ⟨hQbot.le, by rw [hbase1]; exact hQ1⟩, hQx⟩
    ·  
      have hcx : crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) < P 0 := by
        rw [← hbase1, crossingX_right _ _ (by rw [hbase1]; exact ne_of_lt hbot)]
        exact hbase0
      filter_upwards [hev_gt _ hbot, hev_x_lt hcx] with Q hQbot hQx
      constructor
      · rintro ⟨⟨-, h2⟩ | ⟨h1, h2⟩, -⟩
        · rw [← hbase1]; exact h2
        · linarith
      · intro hQ1
        exact ⟨Or.inl ⟨hQbot.le, by rw [hbase1]; exact hQ1⟩, hQx⟩
  ·  
    simp only [hU, hD, if_neg, not_false_iff]
    by_cases hAB : (J.vertex i) 1 = (J.vertex (i + 1)) 1
    ·  
      filter_upwards [] with Q
      exact iff_of_false (J.not_edgeCrossed_of_horizontal hAB Q)
        (J.not_edgeCrossed_of_horizontal hAB P)
     
    by_cases hyP : ((J.vertex i) 1 ≤ P 1 ∧ P 1 < (J.vertex (i + 1)) 1) ∨
        ((J.vertex (i + 1)) 1 ≤ P 1 ∧ P 1 < (J.vertex i) 1)
    ·  
      have hxne : crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) ≠ P 0 := fun hx =>
        hP (J.mem_carrier_of_crossing i hyP hx)
       
       
      rcases lt_or_gt_of_ne hxne with hxlt | hxgt
      ·  
         
         
        rcases hyP with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases eq_or_lt_of_le h1 with heq | hlt
          ·  
             
             
            exfalso
            have hbx : (J.vertex i) 0 < P 0 := by
              rw [← heq] at hxlt
              rwa [crossingX_left] at hxlt
            exact hU (by
              simp only [upLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and]
              exact Or.inl ⟨heq, hbx, h2⟩)
          ·  
            filter_upwards [hev_gt _ hlt, hev_lt _ h2, hev_x_lt hxlt] with Q hQ1 hQ2 hQx
            exact iff_of_true ⟨Or.inl ⟨hQ1.le, hQ2⟩, hQx⟩ ⟨Or.inl ⟨h1, h2⟩, hxlt⟩
        · rcases eq_or_lt_of_le h1 with heq | hlt
          · exfalso
            have hbx : (J.vertex (i + 1)) 0 < P 0 := by
              rw [← heq] at hxlt
              rwa [crossingX_right _ _ (by rw [heq]; exact ne_of_gt h2)] at hxlt
            exact hU (by
              simp only [upLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and]
              exact Or.inr ⟨heq, hbx, h2⟩)
          · filter_upwards [hev_gt _ hlt, hev_lt _ h2, hev_x_lt hxlt] with Q hQ1 hQ2 hQx
            exact iff_of_true ⟨Or.inr ⟨hQ1.le, hQ2⟩, hQx⟩ ⟨Or.inr ⟨h1, h2⟩, hxlt⟩
      ·  
        filter_upwards [hev_x_gt hxgt] with Q hQx
        exact iff_of_false (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hQx.le))
          (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hxgt.le))
    ·  
       
      have hAne : (J.vertex i) 1 ≠ P 1 ∨ ¬ (P 1 < (J.vertex (i + 1)) 1) := by
        by_cases hA : (J.vertex i) 1 = P 1
        · right
          intro hB
          exact hyP (Or.inl ⟨hA.le, hB⟩)
        · exact Or.inl hA
       
      rcases lt_trichotomy (P 1) ((J.vertex i) 1) with hA | hA | hA
      · rcases lt_trichotomy (P 1) ((J.vertex (i + 1)) 1) with hB | hB | hB
        ·  
          filter_upwards [hev_lt _ hA, hev_lt _ hB] with Q hQ1 hQ2
          refine iff_of_false ?_ ?_
          · rintro ⟨⟨h1, -⟩ | ⟨h1, -⟩, -⟩ <;> linarith
          · rintro ⟨⟨h1, -⟩ | ⟨h1, -⟩, -⟩ <;> linarith
        ·  
           
          have hbase : P 0 < (J.vertex (i + 1)) 0 := by
            rcases lt_trichotomy ((J.vertex (i + 1)) 0) (P 0) with hlt | heq | hgt
            · exact absurd (by
                simp only [upLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Or.inr ⟨hB.symm, hlt, hA⟩) hU
            · exact absurd (J.vertex_mem_carrier (i + 1))
                (by rw [plane_ext heq (by rw [hB])]; exact hP)
            · exact hgt
          have hxgt : P 0 < crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) := by
            rw [hB, crossingX_right _ _ (by rw [← hB]; exact ne_of_gt hA)]
            exact hbase
          filter_upwards [hev_x_gt hxgt] with Q hQx
          exact iff_of_false (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hQx.le))
            (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hxgt.le))
        ·  
           
          exact absurd (Or.inr ⟨hB.le, hA⟩) hyP
      ·  
        have hBne : (J.vertex (i + 1)) 1 ≠ P 1 := by
          intro hB
          exact hAB (hA.symm.trans hB.symm)
        rcases lt_or_gt_of_ne hBne with hB | hB
        ·  
          have hbase : P 0 < (J.vertex i) 0 := by
            rcases lt_trichotomy ((J.vertex i) 0) (P 0) with hlt | heq | hgt
            · exact absurd (by
                simp only [downLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Or.inl ⟨hA.symm, hlt, hB⟩) hD
            · exact absurd (J.vertex_mem_carrier i)
                (by rw [plane_ext heq hA.symm]; exact hP)
            · exact hgt
          have hxgt : P 0 < crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) := by
            rw [hA, crossingX_left]
            exact hbase
          filter_upwards [hev_x_gt hxgt] with Q hQx
          exact iff_of_false (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hQx.le))
            (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hxgt.le))
        ·  
          have hbase : P 0 < (J.vertex i) 0 := by
            rcases lt_trichotomy ((J.vertex i) 0) (P 0) with hlt | heq | hgt
            · exact absurd (by
                simp only [upLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Or.inl ⟨hA.symm, hlt, hB⟩) hU
            · exact absurd (J.vertex_mem_carrier i)
                (by rw [plane_ext heq hA.symm]; exact hP)
            · exact hgt
          have hxgt : P 0 < crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) := by
            rw [hA, crossingX_left]
            exact hbase
          filter_upwards [hev_x_gt hxgt] with Q hQx
          exact iff_of_false (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hQx.le))
            (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hxgt.le))
      · rcases lt_trichotomy (P 1) ((J.vertex (i + 1)) 1) with hB | hB | hB
        ·  
          exact absurd (Or.inl ⟨hA.le, hB⟩) hyP
        ·  
           
          have hbase : P 0 < (J.vertex (i + 1)) 0 := by
            rcases lt_trichotomy ((J.vertex (i + 1)) 0) (P 0) with hlt | heq | hgt
            · exact absurd (by
                simp only [downLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Or.inr ⟨hB.symm, hlt, hA⟩) hD
            · exact absurd (J.vertex_mem_carrier (i + 1))
                (by rw [plane_ext heq (by rw [hB])]; exact hP)
            · exact hgt
          have hxgt : P 0 < crossingX (J.vertex i) (J.vertex (i + 1)) (P 1) := by
            rw [hB, crossingX_right _ _ (by rw [← hB]; exact ne_of_lt hA)]
            exact hbase
          filter_upwards [hev_x_gt hxgt] with Q hQx
          exact iff_of_false (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hQx.le))
            (fun ⟨_, hx⟩ => absurd hx (not_lt.mpr hxgt.le))
        ·  
          filter_upwards [hev_gt _ hA, hev_gt _ hB] with Q hQ1 hQ2
          refine iff_of_false ?_ ?_
          · rintro ⟨⟨-, h2⟩ | ⟨-, h2⟩, -⟩ <;> linarith
          · rintro ⟨⟨-, h2⟩ | ⟨-, h2⟩, -⟩ <;> linarith


theorem index_locallyConstant {P : Plane} (hP : P ∉ J.carrier) :
    ∀ᶠ Q in nhds P, J.index Q = J.index P := by
  classical
  have hnearFin : ∀ s : Finset (ZMod J.n), ∀ᶠ Q in nhds P, ∀ i ∈ s,
      (J.EdgeCrossed i Q ↔
        if i ∈ J.upLeftEdges P then P 1 ≤ Q 1
        else if i ∈ J.downLeftEdges P then Q 1 < P 1
        else J.EdgeCrossed i P) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        filter_upwards [J.eventually_edgeCrossed_iff hP i, ih] with Q hQi hQs
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hQi
        · exact hQs j hj
  have hnear : ∀ᶠ Q in nhds P, ∀ i : ZMod J.n,
      (J.EdgeCrossed i Q ↔
        if i ∈ J.upLeftEdges P then P 1 ≤ Q 1
        else if i ∈ J.downLeftEdges P then Q 1 < P 1
        else J.EdgeCrossed i P) :=
    (hnearFin Finset.univ).mono fun _ h i => h i (Finset.mem_univ i)
  have hatP : ∀ i : ZMod J.n,
      (J.EdgeCrossed i P ↔
        if i ∈ J.upLeftEdges P then P 1 ≤ P 1
        else if i ∈ J.downLeftEdges P then P 1 < P 1
        else J.EdgeCrossed i P) := by
    intro i
    have hmem : {Q : Plane |
        J.EdgeCrossed i Q ↔
          if i ∈ J.upLeftEdges P then P 1 ≤ Q 1
          else if i ∈ J.downLeftEdges P then Q 1 < P 1
          else J.EdgeCrossed i P} ∈ nhds P :=
      J.eventually_edgeCrossed_iff hP i
    exact @Filter.Eventually.self_of_nhds Plane _ P (fun Q =>
      J.EdgeCrossed i Q ↔
        if i ∈ J.upLeftEdges P then P 1 ≤ Q 1
        else if i ∈ J.downLeftEdges P then Q 1 < P 1
        else J.EdgeCrossed i P) hmem
  filter_upwards [hnear] with Q hQ
  by_cases habove : P 1 ≤ Q 1
  · unfold index
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hQ i, hatP i]
    by_cases hU : i ∈ J.upLeftEdges P
    · simp [hU, habove]
    by_cases hD : i ∈ J.downLeftEdges P
    · simp [hU, hD, habove]
    · simp [hU, hD]
  · have hbelow : Q 1 < P 1 := lt_of_not_ge habove
    have hUD : Disjoint (J.upLeftEdges P) (J.downLeftEdges P) := by
      rw [Finset.disjoint_left]
      intro i hiU hiD
      simp only [upLeftEdges, downLeftEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        at hiU hiD
      rcases hiU with ⟨h1, -, hup⟩ | ⟨h1, -, hup⟩ <;>
        rcases hiD with ⟨h1', -, hdn⟩ | ⟨h1', -, hdn⟩ <;> linarith
    set R : Finset (ZMod J.n) := Finset.univ.filter fun i =>
      i ∉ J.upLeftEdges P ∧ i ∉ J.downLeftEdges P ∧ J.EdgeCrossed i P with hR
    have hcrossP :
        (Finset.univ.filter fun i : ZMod J.n => J.EdgeCrossed i P) =
          J.upLeftEdges P ∪ R := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hR]
      rw [hatP i]
      by_cases hU : i ∈ J.upLeftEdges P
      · simp [hU]
      by_cases hD : i ∈ J.downLeftEdges P
      · simp [hU, hD]
      · simp [hU, hD]
    have hcrossQ :
        (Finset.univ.filter fun i : ZMod J.n => J.EdgeCrossed i Q) =
          J.downLeftEdges P ∪ R := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hR]
      rw [hQ i]
      by_cases hU : i ∈ J.upLeftEdges P
      · have hD : i ∉ J.downLeftEdges P := Finset.disjoint_left.mp hUD hU
        simp [hU, hD, habove]
      by_cases hD : i ∈ J.downLeftEdges P
      · simp [hU, hD, hbelow]
      · simp [hU, hD]
    have hUR : Disjoint (J.upLeftEdges P) R := by
      rw [Finset.disjoint_left]
      intro i hiU hiR
      exact (Finset.mem_filter.mp hiR).2.1 hiU
    have hDR : Disjoint (J.downLeftEdges P) R := by
      rw [Finset.disjoint_left]
      intro i hiD hiR
      exact (Finset.mem_filter.mp hiR).2.2.1 hiD
    have heven := J.upLeft_card_add_downLeft_card_even hP
    rw [Nat.even_iff] at heven
    unfold index
    rw [hcrossQ, Finset.card_union_of_disjoint hDR, hcrossP,
      Finset.card_union_of_disjoint hUR]
    omega


theorem exists_index_eq_one : ∃ P : Plane, P ∉ J.carrier ∧ J.index P = 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := J.exists_nonhorizontal_edge
  set vertexHeights : Finset ℝ :=
    Finset.univ.image fun i : ZMod J.n => (J.vertex i) 1 with hvertexHeights
  have hinterval :
      min ((J.vertex i₀) 1) ((J.vertex (i₀ + 1)) 1) <
        max ((J.vertex i₀) 1) ((J.vertex (i₀ + 1)) 1) :=
    min_lt_max.mpr hi₀
  obtain ⟨y, hy, hynot⟩ :=
    (Set.Ioo_infinite hinterval).exists_notMem_finset vertexHeights
  have hyne : ∀ i : ZMod J.n, y ≠ (J.vertex i) 1 := by
    intro i heq
    apply hynot
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩
  set active : Finset (ZMod J.n) := Finset.univ.filter fun i =>
    ((J.vertex i) 1 < y ∧ y < (J.vertex (i + 1)) 1) ∨
      ((J.vertex (i + 1)) 1 < y ∧ y < (J.vertex i) 1) with hactive
  have hi₀active : i₀ ∈ active := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i₀, ?_⟩
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · left
      simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hy
    · right
      simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hy
  set xCross : ZMod J.n → ℝ := fun i =>
    crossingX (J.vertex i) (J.vertex (i + 1)) y with hxCross
  have hxCross_inj : Set.InjOn xCross (active : Set (ZMod J.n)) := by
    intro i hi j hj hij
    change i ∈ active at hi
    change j ∈ active at hj
    have hiband := (Finset.mem_filter.mp hi).2
    have hjband := (Finset.mem_filter.mp hj).2
    set q : Plane := (WithLp.toLp 2 ![xCross i, y] : Plane) with hq
    have hqi : q ∈ J.edgeSegment i := by
      apply J.mem_edgeSegment_of_crossing i
      · rcases hiband with h | h
        · exact Or.inl ⟨h.1.le, h.2⟩
        · exact Or.inr ⟨h.1.le, h.2⟩
      · rfl
    have hqj : q ∈ J.edgeSegment j := by
      apply J.mem_edgeSegment_of_crossing j
      · rcases hjband with h | h
        · exact Or.inl ⟨h.1.le, h.2⟩
        · exact Or.inr ⟨h.1.le, h.2⟩
      · change xCross j = xCross i
        exact hij.symm
    apply J.edge_eq_of_mem_edgeSegments_of_height_ne_vertices hqi hqj
    intro k
    change y ≠ (J.vertex k) 1
    exact hyne k
  set crossingXs : Finset ℝ := active.image xCross with hcrossingXs
  have hcrossingXs_ne : crossingXs.Nonempty :=
    ⟨xCross i₀, Finset.mem_image.mpr ⟨i₀, hi₀active, rfl⟩⟩
  set xmin : ℝ := crossingXs.min' hcrossingXs_ne with hxmin
  have hxmin_mem : xmin ∈ crossingXs := by
    rw [hxmin]
    exact crossingXs.min'_mem hcrossingXs_ne
  obtain ⟨imin, himin, himinx⟩ := Finset.mem_image.mp hxmin_mem
  have hxmin_le : ∀ x ∈ crossingXs, xmin ≤ x := by
    intro x hx
    rw [hxmin]
    exact Finset.min'_le crossingXs x hx
  have hgap : ∃ xp : ℝ, xmin < xp ∧
      ∀ x ∈ crossingXs, x = xmin ∨ xp < x := by
    set above : Finset ℝ := crossingXs.filter fun x => xmin < x with habove
    by_cases hne : above.Nonempty
    · set xnext : ℝ := above.min' hne with hxnext
      have hxnext_mem : xnext ∈ above := by
        rw [hxnext]
        exact above.min'_mem hne
      have hxminnext : xmin < xnext := (Finset.mem_filter.mp hxnext_mem).2
      refine ⟨(xmin + xnext) / 2, by linarith, ?_⟩
      intro x hx
      by_cases hxeq : x = xmin
      · exact Or.inl hxeq
      · right
        have hxminx : xmin < x :=
          lt_of_le_of_ne (hxmin_le x hx) (Ne.symm hxeq)
        have hxabove : x ∈ above := Finset.mem_filter.mpr ⟨hx, hxminx⟩
        have hnextle : xnext ≤ x := by
          rw [hxnext]
          exact Finset.min'_le above x hxabove
        linarith
    · refine ⟨xmin + 1, by linarith, ?_⟩
      intro x hx
      by_cases hxeq : x = xmin
      · exact Or.inl hxeq
      · have hxminx : xmin < x :=
          lt_of_le_of_ne (hxmin_le x hx) (Ne.symm hxeq)
        exact (hne ⟨x, Finset.mem_filter.mpr ⟨hx, hxminx⟩⟩).elim
  obtain ⟨xp, hxminxp, hgap⟩ := hgap
  set P : Plane := (WithLp.toLp 2 ![xp, y] : Plane) with hPdef
  have hcrossed_iff (i : ZMod J.n) : J.EdgeCrossed i P ↔ i = imin := by
    constructor
    · rintro ⟨hiband, hix⟩
      have hiactive : i ∈ active := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ i, ?_⟩
        rcases hiband with h | h
        · exact Or.inl ⟨lt_of_le_of_ne h.1 (hyne i).symm, h.2⟩
        · exact Or.inr ⟨lt_of_le_of_ne h.1 (hyne (i + 1)).symm, h.2⟩
      have hxmem : xCross i ∈ crossingXs :=
        Finset.mem_image.mpr ⟨i, hiactive, rfl⟩
      have hxlt : xCross i < xp := hix
      rcases hgap (xCross i) hxmem with hxmin' | hxp
      · apply hxCross_inj hiactive himin
        exact hxmin'.trans himinx.symm
      · linarith
    · intro hieq
      rw [hieq]
      have hband := (Finset.mem_filter.mp himin).2
      constructor
      · rcases hband with h | h
        · exact Or.inl ⟨h.1.le, h.2⟩
        · exact Or.inr ⟨h.1.le, h.2⟩
      · change xCross imin < xp
        rw [himinx]
        exact hxminxp
  have hPnot : P ∉ J.carrier := by
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    have hheight : ∀ k : ZMod J.n, P 1 ≠ (J.vertex k) 1 := by
      intro k
      change y ≠ (J.vertex k) 1
      exact hyne k
    have hiband := J.strict_height_band_of_mem_edgeSegment hi hheight
    have hiactive : i ∈ active :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiband⟩
    have horiz : (J.vertex i) 1 ≠ (J.vertex (i + 1)) 1 := by
      rcases hiband with h | h
      · exact ne_of_lt (h.1.trans h.2)
      · exact (ne_of_lt (h.1.trans h.2)).symm
    have hxeq := J.crossingX_eq_of_mem_edgeSegment horiz hi
    change xCross i = xp at hxeq
    have hxmem : xCross i ∈ crossingXs :=
      Finset.mem_image.mpr ⟨i, hiactive, rfl⟩
    rcases hgap (xCross i) hxmem with hxmin' | hxp
    · linarith
    · linarith
  refine ⟨P, hPnot, ?_⟩
  unfold index
  have hfilter :
      (Finset.univ.filter fun i : ZMod J.n => J.EdgeCrossed i P) = {imin} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact hcrossed_iff i
  rw [hfilter]
  simp



def indexRegion (k : ℕ) : Set Plane :=
  {P | P ∉ J.carrier ∧ J.index P = k}



theorem isOpen_indexRegion (k : ℕ) : IsOpen (J.indexRegion k) := by
  rw [isOpen_iff_mem_nhds]
  rintro P ⟨hPmem, hPk⟩
  have hcompl : J.carrierᶜ ∈ nhds P :=
    J.isClosed_carrier.isOpen_compl.mem_nhds hPmem
  filter_upwards [J.index_locallyConstant hPmem, hcompl] with Q hQ hQmem
  exact ⟨hQmem, by rw [hQ, hPk]⟩

theorem indexRegion_zero_nonempty : (J.indexRegion 0).Nonempty := by
  obtain ⟨P, hPmem, hPindex⟩ := J.exists_index_eq_zero
  exact ⟨P, hPmem, hPindex⟩

theorem indexRegion_one_nonempty : (J.indexRegion 1).Nonempty := by
  obtain ⟨P, hPmem, hPindex⟩ := J.exists_index_eq_one
  exact ⟨P, hPmem, hPindex⟩

 
theorem not_isBounded_indexRegion_zero : ¬ Bornology.IsBounded (J.indexRegion 0) := by
  intro hbounded
  obtain ⟨C, hC⟩ := hbounded.exists_norm_le
  obtain ⟨ymax, hymax⟩ : ∃ y, ∀ i : ZMod J.n, (J.vertex i) 1 ≤ y := by
    set heights : Finset ℝ := Finset.univ.image fun i : ZMod J.n => (J.vertex i) 1 with hheights
    have hne : heights.Nonempty := by simp [hheights]
    exact ⟨heights.max' hne,
      fun i => Finset.le_max' heights _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  set y : ℝ := max (ymax + 1) (|C| + 1) with hy
  set P : Plane := (WithLp.toLp 2 ![0, y] : Plane) with hP
  have hhigh : ∀ i : ZMod J.n, (J.vertex i) 1 < P 1 := by
    intro i
    change (J.vertex i) 1 < y
    have := hymax i
    have : ymax + 1 ≤ y := by rw [hy]; exact le_max_left _ _
    linarith
  have hPreg : P ∈ J.indexRegion 0 :=
    ⟨J.notMem_carrier_of_high hhigh, J.index_eq_zero_of_high hhigh⟩
  have hnorm := hC P hPreg
  have hcoord := PiLp.norm_apply_le (p := 2) P (1 : Fin 2)
  have hyC : |C| + 1 ≤ y := by rw [hy]; exact le_max_right _ _
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) hyC
  change |y| ≤ ‖P‖ at hcoord
  rw [abs_of_pos hypos] at hcoord
  have hCle : C ≤ |C| := le_abs_self C
  linarith

theorem disjoint_indexRegion_zero_one : Disjoint (J.indexRegion 0) (J.indexRegion 1) := by
  rw [Set.disjoint_left]
  intro P hP0 hP1
  change P ∉ J.carrier ∧ J.index P = 0 at hP0
  change P ∉ J.carrier ∧ J.index P = 1 at hP1
  rw [hP0.2] at hP1
  norm_num at hP1

theorem indexRegion_zero_union_one :
    J.indexRegion 0 ∪ J.indexRegion 1 = J.carrierᶜ := by
  ext P
  constructor
  · rintro (hP | hP)
    · exact hP.1
    · exact hP.1
  · intro hP
    have hlt := J.index_lt_two P
    interval_cases hindex : J.index P
    · exact Or.inl ⟨hP, hindex⟩
    · exact Or.inr ⟨hP, hindex⟩


theorem frontier_indexRegion_zero_subset_carrier :
    frontier (J.indexRegion 0) ⊆ J.carrier := by
  intro P hP
  by_contra hPcarrier
  have hPcompl : P ∈ J.carrierᶜ := hPcarrier
  rw [← J.indexRegion_zero_union_one] at hPcompl
  rcases hPcompl with hP0 | hP1
  · exact Set.disjoint_left.1
      (disjoint_frontier_iff_isOpen.mpr (J.isOpen_indexRegion 0)) hP hP0
  · exact Set.disjoint_left.1
      (J.disjoint_indexRegion_zero_one.frontier_left (J.isOpen_indexRegion 1)) hP hP1

theorem frontier_indexRegion_one_subset_carrier :
    frontier (J.indexRegion 1) ⊆ J.carrier := by
  intro P hP
  by_contra hPcarrier
  have hPcompl : P ∈ J.carrierᶜ := hPcarrier
  rw [← J.indexRegion_zero_union_one] at hPcompl
  rcases hPcompl with hP0 | hP1
  · exact Set.disjoint_left.1
      (J.disjoint_indexRegion_zero_one.frontier_right (J.isOpen_indexRegion 0)) hP0 hP
  · exact Set.disjoint_left.1
      (disjoint_frontier_iff_isOpen.mpr (J.isOpen_indexRegion 1)) hP hP1


theorem index_eq_of_isPreconnected {s : Set Plane} (hs : IsPreconnected s)
    (hsub : s ⊆ J.carrierᶜ) {P Q : Plane} (hP : P ∈ s) (hQ : Q ∈ s) :
    J.index P = J.index Q := by
  by_contra hne
  have hPlt := J.index_lt_two P
  have hQlt := J.index_lt_two Q
  interval_cases hPi : J.index P <;> interval_cases hQi : J.index Q
  · exact hne rfl
  · obtain ⟨R, -, hR0, hR1⟩ := hs (J.indexRegion 0) (J.indexRegion 1)
      (J.isOpen_indexRegion 0) (J.isOpen_indexRegion 1)
      (by rw [J.indexRegion_zero_union_one]; exact hsub)
      ⟨P, hP, hsub hP, hPi⟩ ⟨Q, hQ, hsub hQ, hQi⟩
    exact Set.disjoint_left.1 J.disjoint_indexRegion_zero_one hR0 hR1
  · obtain ⟨R, -, hR1, hR0⟩ := hs (J.indexRegion 1) (J.indexRegion 0)
      (J.isOpen_indexRegion 1) (J.isOpen_indexRegion 0)
      (by rw [Set.union_comm, J.indexRegion_zero_union_one]; exact hsub)
      ⟨P, hP, hsub hP, hPi⟩ ⟨Q, hQ, hsub hQ, hQi⟩
    exact Set.disjoint_left.1 J.disjoint_indexRegion_zero_one hR0 hR1
  · exact hne rfl

 
theorem index_eq_of_joinedIn_compl {P Q : Plane} (h : JoinedIn J.carrierᶜ P Q) :
    J.index P = J.index Q := by
  let γ := h.somePath
  have hconn : IsPreconnected (Set.range γ) :=
    (isConnected_range γ.continuous).isPreconnected
  have hsub : Set.range γ ⊆ J.carrierᶜ := by
    rintro x ⟨t, ht⟩
    rw [← ht]
    exact h.somePath_mem t
  apply J.index_eq_of_isPreconnected hconn hsub
  · exact ⟨0, γ.source⟩
  · exact ⟨1, γ.target⟩



theorem JoinedIn.mono_indexRegion {N : Set Plane} {P Q : Plane} {k : ℕ}
    (h : JoinedIn (N \ J.carrier) P Q) (hindex : J.index P = k) :
    JoinedIn (N ∩ J.indexRegion k) P Q := by
  let γ := h.somePath
  refine ⟨γ, fun t => ?_⟩
  have ht := h.somePath_mem t
  refine ⟨ht.1, ht.2, ?_⟩
  have hconn : IsPreconnected (Set.range γ) :=
    (isConnected_range γ.continuous).isPreconnected
  have hsub : Set.range γ ⊆ J.carrierᶜ := by
    rintro x ⟨u, hu⟩
    rw [← hu]
    exact (h.somePath_mem u).2
  have heq := J.index_eq_of_isPreconnected hconn hsub
    (P := P) (Q := γ t) ⟨0, γ.source⟩ ⟨t, rfl⟩
  exact heq.symm.trans hindex


structure TwoGateStrip where
   
  strip : Set Plane
  isOpen_strip : IsOpen strip
  carrier_subset : J.carrier ⊆ strip
   
  gateA : Plane
   
  gateB : Plane
  gateA_mem : gateA ∈ (strip \ J.carrier)
  gateB_mem : gateB ∈ (strip \ J.carrier)
   
  reaches : ∀ {P : Plane}, P ∈ (strip \ J.carrier) →
    JoinedIn (strip \ J.carrier) gateA P ∨
      JoinedIn (strip \ J.carrier) gateB P
   
  gateA_approaches : J.carrier ⊆ closure
    {P | P ∈ (strip \ J.carrier) ∧ JoinedIn (strip \ J.carrier) gateA P}
  gateB_approaches : J.carrier ⊆ closure
    {P | P ∈ (strip \ J.carrier) ∧ JoinedIn (strip \ J.carrier) gateB P}



noncomputable def StripScales.toTwoGateStrip (S : J.StripScales) : J.TwoGateStrip := by
  let F := J.stripForwardPieces S
  let B := J.stripBackwardPieces S
  have hF : IsPathConnected F := S.isPathConnected_stripForwardPieces J
  have hB : IsPathConnected B := S.isPathConnected_stripBackwardPieces J
  let gateA : Plane := hF.nonempty.some
  let gateB : Plane := hB.nonempty.some
  have hgateA : gateA ∈ F := hF.nonempty.some_mem
  have hgateB : gateB ∈ B := hB.nonempty.some_mem
  have hFsub : F ⊆ J.polygonStrip S.trim S.width \ J.carrier := by
    rw [J.polygonStrip_diff_carrier_eq_pieces S]
    exact Set.subset_union_left
  have hBsub : B ⊆ J.polygonStrip S.trim S.width \ J.carrier := by
    rw [J.polygonStrip_diff_carrier_eq_pieces S]
    exact Set.subset_union_right
  refine
    { strip := J.polygonStrip S.trim S.width
      isOpen_strip := J.isOpen_polygonStrip S.trim S.width
      carrier_subset := J.carrier_subset_polygonStrip S.trim_pos S.width_pos
      gateA := gateA
      gateB := gateB
      gateA_mem := hFsub hgateA
      gateB_mem := hBsub hgateB
      reaches := ?_
      gateA_approaches := ?_
      gateB_approaches := ?_ }
  · intro P hP
    rw [J.polygonStrip_diff_carrier_eq_pieces S] at hP
    rcases hP with hPF | hPB
    · exact Or.inl ((hF.joinedIn gateA hgateA P hPF).mono hFsub)
    · exact Or.inr ((hB.joinedIn gateB hgateB P hPB).mono hBsub)
  · intro x hx
    apply closure_mono _ (S.carrier_subset_closure_stripForwardPieces J hx)
    intro P hPF
    exact ⟨hFsub hPF, (hF.joinedIn gateA hgateA P hPF).mono hFsub⟩
  · intro x hx
    apply closure_mono _ (S.carrier_subset_closure_stripBackwardPieces J hx)
    intro P hPB
    exact ⟨hBsub hPB, (hB.joinedIn gateB hgateB P hPB).mono hBsub⟩

theorem exists_twoGateStrip : Nonempty J.TwoGateStrip := by
  let S := J.exists_stripScales.some
  exact ⟨S.toTwoGateStrip J⟩

 
def TwoGateStrip.gateAComponent (S : J.TwoGateStrip) : Set Plane :=
  {P | P ∈ (S.strip \ J.carrier) ∧ JoinedIn (S.strip \ J.carrier) S.gateA P}

 
def TwoGateStrip.gateBComponent (S : J.TwoGateStrip) : Set Plane :=
  {P | P ∈ (S.strip \ J.carrier) ∧ JoinedIn (S.strip \ J.carrier) S.gateB P}

theorem TwoGateStrip.gateAComponent_subset_indexRegion (S : J.TwoGateStrip) {k : ℕ}
    (hk : J.index S.gateA = k) : S.gateAComponent ⊆ J.indexRegion k := by
  rintro P ⟨hP, hjoin⟩
  have heq := J.index_eq_of_joinedIn_compl (hjoin.mono fun _ hx => hx.2)
  exact ⟨hP.2, heq.symm.trans hk⟩

theorem TwoGateStrip.gateBComponent_subset_indexRegion (S : J.TwoGateStrip) {k : ℕ}
    (hk : J.index S.gateB = k) : S.gateBComponent ⊆ J.indexRegion k := by
  rintro P ⟨hP, hjoin⟩
  have heq := J.index_eq_of_joinedIn_compl (hjoin.mono fun _ hx => hx.2)
  exact ⟨hP.2, heq.symm.trans hk⟩



theorem TwoGateStrip.carrier_subset_frontier_indexRegion_of_gateA
    (S : J.TwoGateStrip) {k : ℕ} (hk : J.index S.gateA = k) :
    J.carrier ⊆ frontier (J.indexRegion k) := by
  intro P hP
  rw [(J.isOpen_indexRegion k).frontier_eq]
  refine ⟨closure_mono (TwoGateStrip.gateAComponent_subset_indexRegion J S hk) ?_, ?_⟩
  · simpa only [TwoGateStrip.gateAComponent] using S.gateA_approaches hP
  · exact fun hPregion => hPregion.1 hP



theorem TwoGateStrip.carrier_subset_frontier_indexRegion_of_gateB
    (S : J.TwoGateStrip) {k : ℕ} (hk : J.index S.gateB = k) :
    J.carrier ⊆ frontier (J.indexRegion k) := by
  intro P hP
  rw [(J.isOpen_indexRegion k).frontier_eq]
  refine ⟨closure_mono (TwoGateStrip.gateBComponent_subset_indexRegion J S hk) ?_, ?_⟩
  · simpa only [TwoGateStrip.gateBComponent] using S.gateB_approaches hP
  · exact fun hPregion => hPregion.1 hP


theorem indexRegion_inter_neighborhood_nonempty {N : Set Plane} (hN : IsOpen N)
    (hcarrierN : J.carrier ⊆ N) {k : ℕ} (hk : (J.indexRegion k).Nonempty) :
    (N ∩ J.indexRegion k).Nonempty := by
  obtain ⟨P, hPk⟩ := hk
  obtain ⟨Q, ⟨hQN, hQcarrier⟩, hsegment⟩ :=
    J.exists_segment_to_open_neighborhood hN hcarrierN hPk.1
  have hconn : IsPreconnected (segment ℝ P Q) := (convex_segment P Q).isPreconnected
  have hindex := J.index_eq_of_isPreconnected hconn hsegment
    (left_mem_segment ℝ P Q) (right_mem_segment ℝ P Q)
  exact ⟨Q, hQN, hQcarrier, hindex.symm.trans hPk.2⟩



theorem TwoGateStrip.index_gateA_ne_index_gateB (S : J.TwoGateStrip) :
    J.index S.gateA ≠ J.index S.gateB := by
  obtain ⟨P₀, hP₀N, hP₀carrier, hP₀index⟩ :=
    J.indexRegion_inter_neighborhood_nonempty S.isOpen_strip S.carrier_subset
      J.indexRegion_zero_nonempty
  obtain ⟨P₁, hP₁N, hP₁carrier, hP₁index⟩ :=
    J.indexRegion_inter_neighborhood_nonempty S.isOpen_strip S.carrier_subset
      J.indexRegion_one_nonempty
  rcases S.reaches ⟨hP₀N, hP₀carrier⟩ with hA₀ | hB₀ <;>
    rcases S.reaches ⟨hP₁N, hP₁carrier⟩ with hA₁ | hB₁
  · have h01 := (J.index_eq_of_joinedIn_compl
        (hA₀.mono fun _ hx => hx.2)).symm.trans
        (J.index_eq_of_joinedIn_compl (hA₁.mono fun _ hx => hx.2))
    rw [hP₀index, hP₁index] at h01
    norm_num at h01
  · intro h
    have h0 := J.index_eq_of_joinedIn_compl (hA₀.mono fun _ hx => hx.2)
    have h1 := J.index_eq_of_joinedIn_compl (hB₁.mono fun _ hx => hx.2)
    have h01 : (0 : ℕ) = 1 :=
      hP₀index.symm.trans (h0.symm.trans (h.trans (h1.trans hP₁index)))
    omega
  · intro h
    have h0 := J.index_eq_of_joinedIn_compl (hB₀.mono fun _ hx => hx.2)
    have h1 := J.index_eq_of_joinedIn_compl (hA₁.mono fun _ hx => hx.2)
    have h01 : (0 : ℕ) = 1 :=
      hP₀index.symm.trans (h0.symm.trans (h.symm.trans (h1.trans hP₁index)))
    omega
  · have h01 := (J.index_eq_of_joinedIn_compl
        (hB₀.mono fun _ hx => hx.2)).symm.trans
        (J.index_eq_of_joinedIn_compl (hB₁.mono fun _ hx => hx.2))
    rw [hP₀index, hP₁index] at h01
    norm_num at h01

 
theorem TwoGateStrip.frontier_indexRegion_zero (S : J.TwoGateStrip) :
    frontier (J.indexRegion 0) = J.carrier := by
  apply Set.Subset.antisymm J.frontier_indexRegion_zero_subset_carrier
  have hA := J.index_lt_two S.gateA
  have hB := J.index_lt_two S.gateB
  interval_cases hAi : J.index S.gateA <;> interval_cases hBi : J.index S.gateB
  · exact (TwoGateStrip.index_gateA_ne_index_gateB J S (hAi.trans hBi.symm)).elim
  · exact TwoGateStrip.carrier_subset_frontier_indexRegion_of_gateA J S hAi
  · exact TwoGateStrip.carrier_subset_frontier_indexRegion_of_gateB J S hBi
  · exact (TwoGateStrip.index_gateA_ne_index_gateB J S (hAi.trans hBi.symm)).elim

 
theorem TwoGateStrip.frontier_indexRegion_one (S : J.TwoGateStrip) :
    frontier (J.indexRegion 1) = J.carrier := by
  apply Set.Subset.antisymm J.frontier_indexRegion_one_subset_carrier
  have hA := J.index_lt_two S.gateA
  have hB := J.index_lt_two S.gateB
  interval_cases hAi : J.index S.gateA <;> interval_cases hBi : J.index S.gateB
  · exact (TwoGateStrip.index_gateA_ne_index_gateB J S (hAi.trans hBi.symm)).elim
  · exact TwoGateStrip.carrier_subset_frontier_indexRegion_of_gateB J S hBi
  · exact TwoGateStrip.carrier_subset_frontier_indexRegion_of_gateA J S hAi
  · exact (TwoGateStrip.index_gateA_ne_index_gateB J S (hAi.trans hBi.symm)).elim


theorem TwoGateStrip.isPathConnected_indexRegion (S : J.TwoGateStrip) (k : ℕ)
    (hk : k = 0 ∨ k = 1) :
    IsPathConnected (S.strip ∩ J.indexRegion k) := by
  have hzero := J.indexRegion_inter_neighborhood_nonempty S.isOpen_strip
    S.carrier_subset J.indexRegion_zero_nonempty
  have hone := J.indexRegion_inter_neighborhood_nonempty S.isOpen_strip
    S.carrier_subset J.indexRegion_one_nonempty
  obtain ⟨P₀, hP₀N, hP₀carrier, hP₀index⟩ := hzero
  obtain ⟨P₁, hP₁N, hP₁carrier, hP₁index⟩ := hone
  have hgate_ne := S.index_gateA_ne_index_gateB
  rcases hk with rfl | rfl
  · rcases S.reaches ⟨hP₀N, hP₀carrier⟩ with hA₀ | hB₀
    · have hAindex : J.index S.gateA = 0 :=
        (J.index_eq_of_joinedIn_compl (hA₀.mono fun _ hx => hx.2)).trans hP₀index
      refine ⟨S.gateA, ⟨S.gateA_mem.1, S.gateA_mem.2, hAindex⟩, ?_⟩
      intro Q hQ
      rcases S.reaches ⟨hQ.1, hQ.2.1⟩ with hAQ | hBQ
      · exact PolygonalCircle.JoinedIn.mono_indexRegion J hAQ hAindex
      · have hBindex : J.index S.gateB = 0 :=
          (J.index_eq_of_joinedIn_compl (hBQ.mono fun _ hx => hx.2)).trans hQ.2.2
        exact (hgate_ne (hAindex.trans hBindex.symm)).elim
    · have hBindex : J.index S.gateB = 0 :=
        (J.index_eq_of_joinedIn_compl (hB₀.mono fun _ hx => hx.2)).trans hP₀index
      refine ⟨S.gateB, ⟨S.gateB_mem.1, S.gateB_mem.2, hBindex⟩, ?_⟩
      intro Q hQ
      rcases S.reaches ⟨hQ.1, hQ.2.1⟩ with hAQ | hBQ
      · have hAindex : J.index S.gateA = 0 :=
          (J.index_eq_of_joinedIn_compl (hAQ.mono fun _ hx => hx.2)).trans hQ.2.2
        exact (hgate_ne (hAindex.trans hBindex.symm)).elim
      · exact PolygonalCircle.JoinedIn.mono_indexRegion J hBQ hBindex
  · rcases S.reaches ⟨hP₁N, hP₁carrier⟩ with hA₁ | hB₁
    · have hAindex : J.index S.gateA = 1 :=
        (J.index_eq_of_joinedIn_compl (hA₁.mono fun _ hx => hx.2)).trans hP₁index
      refine ⟨S.gateA, ⟨S.gateA_mem.1, S.gateA_mem.2, hAindex⟩, ?_⟩
      intro Q hQ
      rcases S.reaches ⟨hQ.1, hQ.2.1⟩ with hAQ | hBQ
      · exact PolygonalCircle.JoinedIn.mono_indexRegion J hAQ hAindex
      · have hBindex : J.index S.gateB = 1 :=
          (J.index_eq_of_joinedIn_compl (hBQ.mono fun _ hx => hx.2)).trans hQ.2.2
        exact (hgate_ne (hAindex.trans hBindex.symm)).elim
    · have hBindex : J.index S.gateB = 1 :=
        (J.index_eq_of_joinedIn_compl (hB₁.mono fun _ hx => hx.2)).trans hP₁index
      refine ⟨S.gateB, ⟨S.gateB_mem.1, S.gateB_mem.2, hBindex⟩, ?_⟩
      intro Q hQ
      rcases S.reaches ⟨hQ.1, hQ.2.1⟩ with hAQ | hBQ
      · have hAindex : J.index S.gateA = 1 :=
          (J.index_eq_of_joinedIn_compl (hAQ.mono fun _ hx => hx.2)).trans hQ.2.2
        exact (hgate_ne (hAindex.trans hBindex.symm)).elim
      · exact PolygonalCircle.JoinedIn.mono_indexRegion J hBQ hBindex


theorem isPreconnected_indexRegion_of_strip (k : ℕ) {N : Set Plane} (hN : IsOpen N)
    (hcarrierN : J.carrier ⊆ N) (hstrip : IsPreconnected (N ∩ J.indexRegion k)) :
    IsPreconnected (J.indexRegion k) := by
  apply isPreconnected_of_forall_pair
  intro P hPk Q hQk
  have hPk' := hPk
  have hQk' := hQk
  change P ∉ J.carrier ∧ J.index P = k at hPk'
  change Q ∉ J.carrier ∧ J.index Q = k at hQk'
  obtain ⟨P', ⟨hP'N, hP'carrier⟩, hsegP⟩ :=
    J.exists_segment_to_open_neighborhood hN hcarrierN hPk'.1
  obtain ⟨Q', ⟨hQ'N, hQ'carrier⟩, hsegQ⟩ :=
    J.exists_segment_to_open_neighborhood hN hcarrierN hQk'.1
  have hsegPconn : IsPreconnected (segment ℝ P P') :=
    (convex_segment P P').isPreconnected
  have hsegQconn : IsPreconnected (segment ℝ Q Q') :=
    (convex_segment Q Q').isPreconnected
  have hsegPregion : segment ℝ P P' ⊆ J.indexRegion k := by
    intro X hX
    have hindex := J.index_eq_of_isPreconnected hsegPconn hsegP
      (left_mem_segment ℝ P P') hX
    exact ⟨hsegP hX, hindex.symm.trans hPk'.2⟩
  have hsegQregion : segment ℝ Q Q' ⊆ J.indexRegion k := by
    intro X hX
    have hindex := J.index_eq_of_isPreconnected hsegQconn hsegQ
      (left_mem_segment ℝ Q Q') hX
    exact ⟨hsegQ hX, hindex.symm.trans hQk'.2⟩
  have hP'strip : P' ∈ N ∩ J.indexRegion k :=
    ⟨hP'N, hsegPregion (right_mem_segment ℝ P P')⟩
  have hQ'strip : Q' ∈ N ∩ J.indexRegion k :=
    ⟨hQ'N, hsegQregion (right_mem_segment ℝ Q Q')⟩
  let T := segment ℝ P P' ∪ (N ∩ J.indexRegion k) ∪ segment ℝ Q Q'
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rintro X ((hX | hX) | hX)
    · exact hsegPregion hX
    · exact hX.2
    · exact hsegQregion hX
  · exact Or.inl (Or.inl (left_mem_segment ℝ P P'))
  · exact Or.inr (left_mem_segment ℝ Q Q')
  · apply IsPreconnected.union'
      ⟨Q', Or.inr hQ'strip, right_mem_segment ℝ Q Q'⟩
    · exact IsPreconnected.union'
        ⟨P', right_mem_segment ℝ P P', hP'strip⟩ hsegPconn hstrip
    · exact hsegQconn



theorem isBounded_indexRegion_one : Bornology.IsBounded (J.indexRegion 1) := by
  obtain ⟨R, hR⟩ := J.isCompact_carrier.isBounded.subset_closedBall (0 : Plane)
  set R₀ : ℝ := max R 0 with hR₀
  have hcarrier : J.carrier ⊆ Metric.closedBall (0 : Plane) R₀ := by
    intro P hP
    exact (hR hP).trans (le_max_left R 0)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨R₀, ?_⟩
  intro P hP
  change P ∉ J.carrier ∧ J.index P = 1 at hP
  by_contra hPR
  have hRlt : R₀ < ‖P‖ := lt_of_not_ge hPR
  set r : ℝ := ‖P‖ with hr
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg P
  set Q : Plane := (WithLp.toLp 2 ![0, r] : Plane) with hQ
  have hQnorm : ‖Q‖ = r := by
    have hsquare : ‖Q‖ ^ 2 = r ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Q, Fin.sum_univ_two]
    nlinarith [norm_nonneg Q]
  set S : Set Plane := Metric.sphere (0 : Plane) r with hS
  have hSconn : IsPreconnected S := by
    rw [hS]
    apply isPreconnected_sphere (E := Plane)
    rw [← Module.finrank_eq_rank]
    simp [Plane]
  have hPS : P ∈ S := by
    rw [hS, Metric.mem_sphere, dist_zero_right, hr]
  have hQS : Q ∈ S := by
    rw [hS, Metric.mem_sphere, dist_zero_right, hQnorm]
  have hSsub : S ⊆ J.carrierᶜ := by
    intro X hXS hXcarrier
    have hXle := hcarrier hXcarrier
    rw [Metric.mem_closedBall, dist_zero_right] at hXle
    have hXnorm : ‖X‖ = r := by
      simpa [hS, Metric.mem_sphere, dist_zero_right] using hXS
    rw [hXnorm] at hXle
    linarith
  have hQhigh : ∀ i : ZMod J.n, (J.vertex i) 1 < Q 1 := by
    intro i
    have hvle := hcarrier (J.vertex_mem_carrier i)
    rw [Metric.mem_closedBall, dist_zero_right] at hvle
    have hcoord := PiLp.norm_apply_le (p := 2) (J.vertex i) (1 : Fin 2)
    have hyle : (J.vertex i) 1 ≤ |(J.vertex i) 1| := le_abs_self _
    change |(J.vertex i) 1| ≤ ‖J.vertex i‖ at hcoord
    change (J.vertex i) 1 < r
    linarith
  have hQindex : J.index Q = 0 := J.index_eq_zero_of_high hQhigh
  have heq := J.index_eq_of_isPreconnected hSconn hSsub hPS hQS
  rw [hP.2, hQindex] at heq
  norm_num at heq


theorem polygonal_jordan_of_twoGateStrip (S : J.TwoGateStrip) :
    ∃ inside outside : Set Plane,
      IsOpen inside ∧ IsOpen outside ∧ Disjoint inside outside ∧
      inside ∪ outside = J.carrierᶜ ∧
      IsConnected inside ∧ IsConnected outside ∧
      Bornology.IsBounded inside ∧ ¬ Bornology.IsBounded outside ∧
      frontier inside = J.carrier ∧ frontier outside = J.carrier := by
  have hlocal₀ := TwoGateStrip.isPathConnected_indexRegion J S 0 (Or.inl rfl)
  have hlocal₁ := TwoGateStrip.isPathConnected_indexRegion J S 1 (Or.inr rfl)
  have hconn₀ : IsConnected (J.indexRegion 0) := ⟨J.indexRegion_zero_nonempty,
    J.isPreconnected_indexRegion_of_strip 0 S.isOpen_strip S.carrier_subset
      hlocal₀.isConnected.isPreconnected⟩
  have hconn₁ : IsConnected (J.indexRegion 1) := ⟨J.indexRegion_one_nonempty,
    J.isPreconnected_indexRegion_of_strip 1 S.isOpen_strip S.carrier_subset
      hlocal₁.isConnected.isPreconnected⟩
  refine ⟨J.indexRegion 1, J.indexRegion 0,
    J.isOpen_indexRegion 1, J.isOpen_indexRegion 0,
    J.disjoint_indexRegion_zero_one.symm, ?_, hconn₁, hconn₀,
    J.isBounded_indexRegion_one, J.not_isBounded_indexRegion_zero, ?_, ?_⟩
  · simpa [Set.union_comm] using J.indexRegion_zero_union_one
  · exact TwoGateStrip.frontier_indexRegion_one J S
  · exact TwoGateStrip.frontier_indexRegion_zero J S


theorem polygonal_jordan :
    ∃ inside outside : Set Plane,
      IsOpen inside ∧ IsOpen outside ∧ Disjoint inside outside ∧
      inside ∪ outside = J.carrierᶜ ∧
      IsConnected inside ∧ IsConnected outside ∧
      Bornology.IsBounded inside ∧ ¬ Bornology.IsBounded outside ∧
      frontier inside = J.carrier ∧ frontier outside = J.carrier := by
  exact J.polygonal_jordan_of_twoGateStrip J.exists_twoGateStrip.some

 
noncomputable def interiorRegion : Set Plane :=
  J.polygonal_jordan.choose

 
noncomputable def exteriorRegion : Set Plane :=
  J.polygonal_jordan.choose_spec.choose

theorem isOpen_interiorRegion : IsOpen J.interiorRegion :=
  J.polygonal_jordan.choose_spec.choose_spec.1

theorem isOpen_exteriorRegion : IsOpen J.exteriorRegion :=
  J.polygonal_jordan.choose_spec.choose_spec.2.1

theorem disjoint_interior_exterior : Disjoint J.interiorRegion J.exteriorRegion :=
  J.polygonal_jordan.choose_spec.choose_spec.2.2.1

theorem interior_union_exterior : J.interiorRegion ∪ J.exteriorRegion = J.carrierᶜ :=
  J.polygonal_jordan.choose_spec.choose_spec.2.2.2.1

theorem isConnected_interiorRegion : IsConnected J.interiorRegion :=
  J.polygonal_jordan.choose_spec.choose_spec.2.2.2.2.1

theorem isConnected_exteriorRegion : IsConnected J.exteriorRegion :=
  J.polygonal_jordan.choose_spec.choose_spec.2.2.2.2.2.1

theorem isBounded_interiorRegion : Bornology.IsBounded J.interiorRegion :=
  J.polygonal_jordan.choose_spec.choose_spec.2.2.2.2.2.2.1

theorem not_isBounded_exteriorRegion : ¬ Bornology.IsBounded J.exteriorRegion :=
  J.polygonal_jordan.choose_spec.choose_spec.2.2.2.2.2.2.2.1

theorem frontier_interiorRegion : frontier J.interiorRegion = J.carrier :=
  J.polygonal_jordan.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1

theorem frontier_exteriorRegion : frontier J.exteriorRegion = J.carrier :=
  J.polygonal_jordan.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2

theorem exteriorRegion_eq_indexRegion_zero : J.exteriorRegion = J.indexRegion 0 := by
  have hExteriorSubset : J.exteriorRegion ⊆ J.indexRegion 0 := by
    have hsubset : J.exteriorRegion ⊆ J.indexRegion 0 ∪ J.indexRegion 1 := by
      rw [J.indexRegion_zero_union_one]
      intro x hx
      rw [← J.interior_union_exterior]
      exact Or.inr hx
    by_contra hnot
    obtain ⟨x, hxExterior, hxNotZero⟩ := Set.not_subset.mp hnot
    have hxOne := (hsubset hxExterior).resolve_left hxNotZero
    have hallOne : J.exteriorRegion ⊆ J.indexRegion 1 :=
      J.isConnected_exteriorRegion.isPreconnected.subset_right_of_subset_union
        (J.isOpen_indexRegion 0) (J.isOpen_indexRegion 1)
        J.disjoint_indexRegion_zero_one hsubset ⟨x, hxExterior, hxOne⟩
    exact J.not_isBounded_exteriorRegion (J.isBounded_indexRegion_one.subset hallOne)
  apply Set.Subset.antisymm hExteriorSubset
  have hsubset : J.indexRegion 0 ⊆ J.interiorRegion ∪ J.exteriorRegion := by
    rw [J.interior_union_exterior]
    intro x hx
    exact hx.1
  obtain ⟨x, hxExterior⟩ := J.isConnected_exteriorRegion.nonempty
  have hxZero := hExteriorSubset hxExterior
  let S := J.exists_twoGateStrip.some
  have hpre : IsPreconnected (J.indexRegion 0) :=
    J.isPreconnected_indexRegion_of_strip 0 S.isOpen_strip S.carrier_subset
    (TwoGateStrip.isPathConnected_indexRegion J S 0
      (Or.inl rfl)).isConnected.isPreconnected
  exact hpre.subset_right_of_subset_union J.isOpen_interiorRegion J.isOpen_exteriorRegion
    J.disjoint_interior_exterior hsubset ⟨x, hxZero, hxExterior⟩

theorem interiorRegion_eq_indexRegion_one : J.interiorRegion = J.indexRegion 1 := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxCompl : x ∈ J.carrierᶜ := by
      rw [← J.interior_union_exterior]
      exact Or.inl hx
    rw [← J.indexRegion_zero_union_one] at hxCompl
    rcases hxCompl with hxZero | hxOne
    · rw [← J.exteriorRegion_eq_indexRegion_zero] at hxZero
      exact (Set.disjoint_left.mp J.disjoint_interior_exterior hx hxZero).elim
    · exact hxOne
  · intro x hx
    have hxCompl : x ∈ J.carrierᶜ := by
      rw [← J.indexRegion_zero_union_one]
      exact Or.inr hx
    rw [← J.interior_union_exterior] at hxCompl
    rcases hxCompl with hxInside | hxExterior
    · exact hxInside
    · rw [J.exteriorRegion_eq_indexRegion_zero] at hxExterior
      exact (Set.disjoint_left.mp J.disjoint_indexRegion_zero_one hxExterior hx).elim

 
noncomputable def closedRegion : Set Plane :=
  closure J.interiorRegion

theorem closedRegion_eq_union : J.closedRegion = J.interiorRegion ∪ J.carrier := by
  rw [closedRegion, closure_eq_self_union_frontier, J.frontier_interiorRegion]

theorem isCompact_closedRegion : IsCompact J.closedRegion :=
  J.isBounded_interiorRegion.isCompact_closure

end PolygonalCircle

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.PolygonalPolyhedron -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

namespace PolygonalCircle

variable (J : PolygonalCircle)

 
noncomputable def edgeNormalLinear (p q : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun x := (q - p) 0 * x 1 - (q - p) 1 * x 0
  map_add' := by
    intro x y
    simp only [PiLp.add_apply]
    ring
  map_smul' := by
    intro c x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

 
noncomputable def edgeLine (i : ZMod J.n) : Plane →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun x => edgeNormalLinear (J.vertex i) (J.vertex (i + 1))
      (x - J.vertex i))
    (edgeNormalLinear (J.vertex i) (J.vertex (i + 1))) (J.vertex i) (by
      intro x
      simp)

@[simp] theorem edgeLine_initial (i : ZMod J.n) :
    J.edgeLine i (J.vertex i) = 0 := by
  simp [edgeLine]

@[simp] theorem edgeLine_terminal (i : ZMod J.n) :
    J.edgeLine i (J.vertex (i + 1)) = 0 := by
  simp [edgeLine, edgeNormalLinear]
  ring

theorem edgeLine_eq_zero_of_mem_edgeSegment (i : ZMod J.n) {x : Plane}
    (hx : x ∈ J.edgeSegment i) : J.edgeLine i x = 0 := by
  rw [edgeSegment, segment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  simp [edgeLine, edgeNormalLinear]
  ring

theorem edgeLine_surjective (i : ZMod J.n) : Function.Surjective (J.edgeLine i) := by
  let dx : ℝ := (J.vertex (i + 1) - J.vertex i) 0
  let dy : ℝ := (J.vertex (i + 1) - J.vertex i) 1
  have hxy : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h
    push Not at h
    apply J.adjacent_ne i
    ext j
    fin_cases j
    · exact (sub_eq_zero.mp (by simpa [dx, PiLp.sub_apply] using h.1)).symm
    · exact (sub_eq_zero.mp (by simpa [dy, PiLp.sub_apply] using h.2)).symm
  have hden : dx ^ 2 + dy ^ 2 ≠ 0 := by
    rcases hxy with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx]
    · nlinarith [sq_pos_of_ne_zero hy]
  intro y
  refine ⟨J.vertex i + (y / (dx ^ 2 + dy ^ 2)) • planePoint (-dy) dx, ?_⟩
  change (J.vertex (i + 1) - J.vertex i) 0 *
      (J.vertex i + (y / (dx ^ 2 + dy ^ 2)) • planePoint (-dy) dx - J.vertex i) 1 -
      (J.vertex (i + 1) - J.vertex i) 1 *
      (J.vertex i + (y / (dx ^ 2 + dy ^ 2)) • planePoint (-dy) dx - J.vertex i) 0 = y
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, planePoint_apply_zero,
    planePoint_apply_one, smul_eq_mul]
  ring_nf
  field_simp [hden]
  dsimp [dx, dy]
  ring_nf

theorem interior_edgeLine_nonneg (i : ZMod J.n) :
    interior {x | 0 ≤ J.edgeLine i x} = {x | 0 < J.edgeLine i x} := by
  let f := J.edgeLine i
  change interior (f ⁻¹' Set.Ici 0) = f ⁻¹' Set.Ioi 0
  rw [← (f.isOpenMap f.continuous_of_finiteDimensional
    (J.edgeLine_surjective i)).preimage_interior_eq_interior_preimage
      f.continuous_of_finiteDimensional, interior_Ici]

theorem interior_edgeLine_nonpos (i : ZMod J.n) :
    interior {x | J.edgeLine i x ≤ 0} = {x | J.edgeLine i x < 0} := by
  let f := J.edgeLine i
  change interior (f ⁻¹' Set.Iic 0) = f ⁻¹' Set.Iio 0
  rw [← (f.isOpenMap f.continuous_of_finiteDimensional
    (J.edgeLine_surjective i)).preimage_interior_eq_interior_preimage
      f.continuous_of_finiteDimensional, interior_Iic]

 
noncomputable def edgeLines : List (Plane →ᵃ[ℝ] ℝ) :=
  (Finset.univ : Finset (ZMod J.n)).toList.map J.edgeLine

theorem edgeLine_mem_edgeLines (i : ZMod J.n) : J.edgeLine i ∈ J.edgeLines := by
  simp [edgeLines]

 
noncomputable def enclosingRadius : ℝ :=
  max (J.isCompact_closedRegion.isBounded.subset_closedBall (0 : Plane)).choose 1

theorem enclosingRadius_pos : 0 < J.enclosingRadius := by
  unfold enclosingRadius
  exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)

theorem closedRegion_subset_enclosingBall :
    J.closedRegion ⊆ Metric.closedBall (0 : Plane) J.enclosingRadius := by
  intro x hx
  have h := (J.isCompact_closedRegion.isBounded.subset_closedBall (0 : Plane)).choose_spec hx
  rw [Metric.mem_closedBall] at h ⊢
  exact h.trans (le_max_left _ _)

 
def enclosingTriangleVertices (R : ℝ) : Fin 3 → Plane :=
  ![planePoint (-3 * R) (-2 * R), planePoint (3 * R) (-2 * R), planePoint 0 (4 * R)]

theorem enclosingTriangleVertices_affineIndependent {R : ℝ} (hR : 0 < R) :
    AffineIndependent ℝ (enclosingTriangleVertices R) := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
  nlinarith

theorem closedBall_subset_enclosingTriangle {R : ℝ} (hR : 0 < R) :
    Metric.closedBall (0 : Plane) R ⊆
      convexHull ℝ (Set.range (enclosingTriangleVertices R)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hx0 := PiLp.norm_apply_le (p := 2) x (0 : Fin 2)
  have hx1 := PiLp.norm_apply_le (p := 2) x (1 : Fin 2)
  simp only [Real.norm_eq_abs] at hx0 hx1
  have hx0lo : -R ≤ x 0 := by linarith [neg_abs_le (x 0)]
  have hx0hi : x 0 ≤ R := by linarith [le_abs_self (x 0)]
  have hx1lo : -R ≤ x 1 := by linarith [neg_abs_le (x 1)]
  have hx1hi : x 1 ≤ R := by linarith [le_abs_self (x 1)]
  let w : Fin 3 → ℝ :=
    ![(4 * R - x 1 - 2 * x 0) / (12 * R),
      (4 * R - x 1 + 2 * x 0) / (12 * R),
      (x 1 + 2 * R) / (6 * R)]
  apply mem_convexHull_range_fin3_of_weights _ x w
  · intro i
    fin_cases i
    · dsimp [w]
      exact div_nonneg (by linarith) (by positivity)
    · dsimp [w]
      exact div_nonneg (by linarith) (by positivity)
    · dsimp [w]
      exact div_nonneg (by linarith) (by positivity)
  · change (4 * R - x 1 - 2 * x 0) / (12 * R) +
        (4 * R - x 1 + 2 * x 0) / (12 * R) +
        (x 1 + 2 * R) / (6 * R) = 1
    field_simp [hR.ne']
    ring
  · ext i
    fin_cases i <;> simp [w, enclosingTriangleVertices, planePoint]
    all_goals field_simp [hR.ne']; ring

 
noncomputable def enclosingMesh : TriangleMesh :=
  TriangleMesh.single (enclosingTriangleVertices J.enclosingRadius)
    (enclosingTriangleVertices_affineIndependent J.enclosingRadius_pos)

theorem closedRegion_subset_enclosingMesh_support :
    J.closedRegion ⊆ J.enclosingMesh.toPlaneComplex.support := by
  rw [enclosingMesh, TriangleMesh.single_support]
  exact J.closedRegion_subset_enclosingBall.trans
    (closedBall_subset_enclosingTriangle J.enclosingRadius_pos)

 
noncomputable def arrangementMesh : TriangleMesh :=
  J.enclosingMesh.refineByLines J.edgeLines

theorem arrangementMesh_support :
    J.arrangementMesh.toPlaneComplex.support = J.enclosingMesh.toPlaneComplex.support :=
  J.enclosingMesh.refineByLines_support J.edgeLines

theorem arrangementMesh_isMonochromatic (i : ZMod J.n) :
    J.arrangementMesh.IsMonochromatic (J.edgeLine i) :=
  J.enclosingMesh.refineByLines_isMonochromatic_of_mem J.edgeLines (J.edgeLine_mem_edgeLines i)

theorem closedRegion_subset_arrangementMesh_support :
    J.closedRegion ⊆ J.arrangementMesh.toPlaneComplex.support := by
  rw [J.arrangementMesh_support]
  exact J.closedRegion_subset_enclosingMesh_support

 
def arrangementTriangleCarrier (t : Finset J.arrangementMesh.Vertex) : Set Plane :=
  convexHull ℝ (J.arrangementMesh.position '' (t : Set _))

theorem convex_arrangementTriangleCarrier (t : Finset J.arrangementMesh.Vertex) :
    Convex ℝ (J.arrangementTriangleCarrier t) :=
  convex_convexHull ℝ _

theorem isClosed_arrangementTriangleCarrier (t : Finset J.arrangementMesh.Vertex) :
    IsClosed (J.arrangementTriangleCarrier t) :=
  (t.finite_toSet.image J.arrangementMesh.position).isClosed_convexHull ℝ

theorem arrangementTriangleCarrier_interior_nonempty
    {t : Finset J.arrangementMesh.Vertex} (ht : t ∈ J.arrangementMesh.triangles) :
    (interior (J.arrangementTriangleCarrier t)).Nonempty := by
  apply (J.convex_arrangementTriangleCarrier t).interior_nonempty_iff_affineSpan_eq_top.mpr
  rw [arrangementTriangleCarrier, affineSpan_convexHull]
  have hrange : Set.range (fun v : t => J.arrangementMesh.position v) =
      J.arrangementMesh.position '' (t : Set _) := by
    ext x
    simp
  rw [← hrange]
  have hAI := J.arrangementMesh.affineIndependent_triangle t ht
  apply hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  rw [Fintype.card_coe, J.arrangementMesh.card_triangle t ht]
  simp [Plane]

theorem closure_interior_arrangementTriangleCarrier
    {t : Finset J.arrangementMesh.Vertex} (ht : t ∈ J.arrangementMesh.triangles) :
    closure (interior (J.arrangementTriangleCarrier t)) = J.arrangementTriangleCarrier t := by
  calc
    closure (interior (J.arrangementTriangleCarrier t)) =
        closure (J.arrangementTriangleCarrier t) :=
      (J.convex_arrangementTriangleCarrier t).closure_interior_eq_closure_of_nonempty_interior
        (J.arrangementTriangleCarrier_interior_nonempty ht)
    _ = J.arrangementTriangleCarrier t := (J.isClosed_arrangementTriangleCarrier t).closure_eq

 
theorem arrangementTriangle_interior_disjoint_carrier
    {t : Finset J.arrangementMesh.Vertex} (ht : t ∈ J.arrangementMesh.triangles) :
    Disjoint
      (interior (J.arrangementTriangleCarrier t))
      J.carrier := by
  rw [Set.disjoint_left]
  intro x hxint hxcarrier
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxcarrier
  have hxzero : J.edgeLine i x = 0 := J.edgeLine_eq_zero_of_mem_edgeSegment i hxi
  rcases J.arrangementMesh_isMonochromatic i t ht with hpos | hneg
  · have hsubset : J.arrangementTriangleCarrier t ⊆
        {y | 0 ≤ J.edgeLine i y} := by
      rw [arrangementTriangleCarrier]
      apply convexHull_min
      · rintro y ⟨v, hv, rfl⟩
        exact hpos v hv
      · exact (convex_Ici (0 : ℝ)).affine_preimage (J.edgeLine i)
    have hxstrict := interior_mono hsubset hxint
    rw [J.interior_edgeLine_nonneg i] at hxstrict
    change 0 < J.edgeLine i x at hxstrict
    linarith
  · have hsubset : J.arrangementTriangleCarrier t ⊆
        {y | J.edgeLine i y ≤ 0} := by
      rw [arrangementTriangleCarrier]
      apply convexHull_min
      · rintro y ⟨v, hv, rfl⟩
        exact hneg v hv
      · exact (convex_Iic (0 : ℝ)).affine_preimage (J.edgeLine i)
    have hxstrict := interior_mono hsubset hxint
    rw [J.interior_edgeLine_nonpos i] at hxstrict
    change J.edgeLine i x < 0 at hxstrict
    linarith

theorem arrangementTriangle_interior_side
    {t : Finset J.arrangementMesh.Vertex} (ht : t ∈ J.arrangementMesh.triangles) :
    interior (J.arrangementTriangleCarrier t) ⊆ J.interiorRegion ∨
      interior (J.arrangementTriangleCarrier t) ⊆ J.exteriorRegion := by
  let s := interior (J.arrangementTriangleCarrier t)
  have hsconn : IsPreconnected s :=
    (J.convex_arrangementTriangleCarrier t).interior.isPreconnected
  have hscarrier : s ⊆ J.carrierᶜ := by
    intro x hx
    exact Set.disjoint_left.mp (J.arrangementTriangle_interior_disjoint_carrier ht) hx
  have hsunion : s ⊆ J.interiorRegion ∪ J.exteriorRegion := by
    rw [J.interior_union_exterior]
    exact hscarrier
  obtain ⟨x, hx⟩ := J.arrangementTriangleCarrier_interior_nonempty ht
  have hxside := hsunion hx
  rcases hxside with hxin | hxout
  · exact Or.inl <| hsconn.subset_left_of_subset_union J.isOpen_interiorRegion
      J.isOpen_exteriorRegion J.disjoint_interior_exterior hsunion ⟨x, hx, hxin⟩
  · exact Or.inr <| hsconn.subset_right_of_subset_union J.isOpen_interiorRegion
      J.isOpen_exteriorRegion J.disjoint_interior_exterior hsunion ⟨x, hx, hxout⟩

 
def IsInteriorArrangementTriangle (t : Finset J.arrangementMesh.Vertex) : Prop :=
  interior (J.arrangementTriangleCarrier t) ⊆ J.interiorRegion

 
noncomputable def closedRegionMesh : TriangleMesh :=
  by
    classical
    exact J.arrangementMesh.restrictTriangles J.IsInteriorArrangementTriangle

theorem closedRegionMesh_triangle_mem {t : Finset J.closedRegionMesh.Vertex} :
    t ∈ J.closedRegionMesh.triangles ↔
      t ∈ J.arrangementMesh.triangles ∧ J.IsInteriorArrangementTriangle t := by
  classical
  exact J.arrangementMesh.mem_restrictTriangles_triangles J.IsInteriorArrangementTriangle

theorem arrangementTriangleCarrier_subset_closedRegion
    {t : Finset J.arrangementMesh.Vertex} (ht : t ∈ J.arrangementMesh.triangles)
    (hinside : J.IsInteriorArrangementTriangle t) :
    J.arrangementTriangleCarrier t ⊆ J.closedRegion := by
  rw [← J.closure_interior_arrangementTriangleCarrier ht, closedRegion]
  exact closure_mono hinside

theorem closedRegionMesh_support_subset :
    J.closedRegionMesh.toPlaneComplex.support ⊆ J.closedRegion := by
  rw [TriangleMesh.toPlaneComplex_support]
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨t, ht, hxt⟩ := hx
  obtain ⟨htarr, htinside⟩ := J.closedRegionMesh_triangle_mem.mp ht
  exact J.arrangementTriangleCarrier_subset_closedRegion htarr htinside hxt

theorem interiorRegion_subset_closedRegionMesh_support :
    J.interiorRegion ⊆ J.closedRegionMesh.toPlaneComplex.support := by
  intro x hxinside
  have hxclosed : x ∈ J.closedRegion := by
    rw [J.closedRegion_eq_union]
    exact Or.inl hxinside
  have hxsupport := J.closedRegion_subset_arrangementMesh_support hxclosed
  rw [TriangleMesh.toPlaneComplex_support] at hxsupport
  simp only [Set.mem_iUnion] at hxsupport
  obtain ⟨t, ht, hxt⟩ := hxsupport
  have hxclosure : x ∈ closure (interior (J.arrangementTriangleCarrier t)) := by
    rw [J.closure_interior_arrangementTriangleCarrier ht]
    exact hxt
  have hxclosureInter :
      x ∈ closure (J.interiorRegion ∩ interior (J.arrangementTriangleCarrier t)) :=
    J.isOpen_interiorRegion.inter_closure ⟨hxinside, hxclosure⟩
  have hmeet' :
      (J.interiorRegion ∩ interior (J.arrangementTriangleCarrier t)).Nonempty :=
    Set.Nonempty.of_closure ⟨x, hxclosureInter⟩
  have hmeet :
      (interior (J.arrangementTriangleCarrier t) ∩ J.interiorRegion).Nonempty := by
    obtain ⟨y, hyinside, hyt⟩ := hmeet'
    exact ⟨y, hyt, hyinside⟩
  have htinside : J.IsInteriorArrangementTriangle t := by
    rcases J.arrangementTriangle_interior_side ht with hin | hout
    · exact hin
    · obtain ⟨y, hyt, hyinside⟩ := hmeet
      exact False.elim <| Set.disjoint_left.mp J.disjoint_interior_exterior hyinside (hout hyt)
  rw [TriangleMesh.toPlaneComplex_support]
  simp only [Set.mem_iUnion]
  exact ⟨t, J.closedRegionMesh_triangle_mem.mpr ⟨ht, htinside⟩, hxt⟩

theorem closedRegionMesh_support :
    J.closedRegionMesh.toPlaneComplex.support = J.closedRegion := by
  apply Set.Subset.antisymm J.closedRegionMesh_support_subset
  rw [closedRegion]
  exact closure_minimal
    J.interiorRegion_subset_closedRegionMesh_support
    J.closedRegionMesh.toPlaneComplex.isCompact_support.isClosed

theorem disjoint_carrier_exteriorRegion : Disjoint J.carrier J.exteriorRegion := by
  rw [Set.disjoint_left]
  intro x hxcarrier hxexterior
  have hxcompl : x ∈ J.carrierᶜ := by
    rw [← J.interior_union_exterior]
    exact Or.inr hxexterior
  exact hxcompl hxcarrier

theorem disjoint_closedRegion_exteriorRegion : Disjoint J.closedRegion J.exteriorRegion := by
  rw [J.closedRegion_eq_union]
  exact J.disjoint_interior_exterior.sup_left J.disjoint_carrier_exteriorRegion

 
theorem frontier_closedRegion : frontier J.closedRegion = J.carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxclosed : x ∈ J.closedRegion := by
      have hx' := frontier_subset_closure hx
      simpa [J.isCompact_closedRegion.isClosed.closure_eq] using hx'
    rw [J.closedRegion_eq_union] at hxclosed
    rcases hxclosed with hxinside | hxcarrier
    · have hxint : x ∈ interior J.closedRegion :=
        interior_maximal (by rw [J.closedRegion_eq_union]; exact Set.subset_union_left)
          J.isOpen_interiorRegion hxinside
      exact False.elim <| Set.disjoint_left.mp disjoint_interior_frontier hxint hx
    · exact hxcarrier
  · intro x hxcarrier
    have hxclosed : x ∈ J.closedRegion := by
      rw [J.closedRegion_eq_union]
      exact Or.inr hxcarrier
    rw [J.isCompact_closedRegion.isClosed.frontier_eq]
    refine ⟨hxclosed, ?_⟩
    intro hxint
    have hxclosureExterior : x ∈ closure J.exteriorRegion :=
      frontier_subset_closure (J.frontier_exteriorRegion.symm ▸ hxcarrier)
    have hxclosureInter :
        x ∈ closure (interior J.closedRegion ∩ J.exteriorRegion) :=
      isOpen_interior.inter_closure ⟨hxint, hxclosureExterior⟩
    obtain ⟨y, hyint, hyexterior⟩ := Set.Nonempty.of_closure ⟨x, hxclosureInter⟩
    exact Set.disjoint_left.mp J.disjoint_closedRegion_exteriorRegion
      (interior_subset hyint) hyexterior

theorem interior_closedRegion : interior J.closedRegion = J.interiorRegion := by
  apply Set.Subset.antisymm
  · intro p hp
    have hpClosed : p ∈ J.closedRegion := interior_subset hp
    rw [J.closedRegion_eq_union] at hpClosed
    rcases hpClosed with hpInside | hpCarrier
    · exact hpInside
    · have hpFrontier : p ∈ frontier J.closedRegion := by
        rw [J.frontier_closedRegion]
        exact hpCarrier
      exact (Set.disjoint_left.mp disjoint_interior_frontier hp hpFrontier).elim
  · exact interior_maximal (by rw [J.closedRegion_eq_union]; exact Set.subset_union_left)
      J.isOpen_interiorRegion


end PolygonalCircle

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.PolygonalCrosscut -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

namespace PolygonalCircle



theorem segment_split_inter {a b p : Plane} (hp : p ∈ segment ℝ a b)
    (hpa : p ≠ a) (hpb : p ≠ b) :
    segment ℝ a p ∩ segment ℝ p b = {p} := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨c, hc, rfl⟩ := hp
  have hab : a ≠ b := by
    intro hab
    subst b
    rw [AffineMap.lineMap_same_apply] at hpa
    exact hpa rfl
  have hc0 : 0 < c := by
    exact lt_of_le_of_ne hc.1 fun hc0 => hpa <| by
      rw [← hc0, AffineMap.lineMap_apply_zero]
  have hc1 : c < 1 := by
    exact lt_of_le_of_ne hc.2 fun hc1 => hpb <| by
      rw [hc1, AffineMap.lineMap_apply_one]
  apply Set.Subset.antisymm
  · rintro x ⟨hxLeft, hxRight⟩
    rw [segment_eq_image_lineMap] at hxLeft hxRight
    obtain ⟨d, hd, rfl⟩ := hxLeft
    obtain ⟨e, he, heq⟩ := hxRight
    rw [AffineMap.lineMap_lineMap_right, AffineMap.lineMap_lineMap_left] at heq
    have hparam : d * c = 1 - (1 - e) * (1 - c) :=
      (AffineMap.lineMap_eq_lineMap_iff.mp heq.symm).resolve_left hab
    have hle : d * c ≤ c := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) hc.1]
    have hge : c ≤ 1 - (1 - e) * (1 - c) := by
      nlinarith [mul_nonneg he.1 (sub_nonneg.mpr hc.2)]
    have hdc : d * c = c := le_antisymm hle (hparam ▸ hge)
    rw [AffineMap.lineMap_lineMap_right, hdc]
    exact Set.mem_singleton _
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩



def insertZeroVertex (J : PolygonalCircle) (p : Plane) : ZMod (J.n + 1) → Plane :=
  fun i => if i.val = 0 then p else J.vertex (i.val : ZMod J.n)

@[simp] theorem insertZeroVertex_zero (J : PolygonalCircle) (p : Plane) :
    J.insertZeroVertex p 0 = p := by
  simp [insertZeroVertex]

theorem insertZeroVertex_natCast (J : PolygonalCircle) (p : Plane) {m : ℕ}
    (hm0 : 0 < m) (hm : m < J.n + 1) :
    J.insertZeroVertex p (m : ZMod (J.n + 1)) = J.vertex (m : ZMod J.n) := by
  rw [insertZeroVertex, ZMod.val_natCast_of_lt hm]
  simp only [if_neg hm0.ne']

 
def insertZeroEdgeSegment (J : PolygonalCircle) (p : Plane)
    (i : ZMod (J.n + 1)) : Set Plane :=
  segment ℝ (J.insertZeroVertex p i) (J.insertZeroVertex p (i + 1))

theorem insertZeroEdgeSegment_zero (J : PolygonalCircle) (p : Plane) :
    J.insertZeroEdgeSegment p 0 = segment ℝ p (J.vertex 1) := by
  unfold insertZeroEdgeSegment
  rw [insertZeroVertex_zero]
  have htwo : 1 < J.n + 1 := by
    have := J.three_le
    omega
  rw [show (0 : ZMod (J.n + 1)) + 1 = 1 by simp]
  unfold insertZeroVertex
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt htwo]
  simp

theorem insertZeroEdgeSegment_middle (J : PolygonalCircle) (p : Plane) {m : ℕ}
    (hm0 : 0 < m) (hm : m < J.n) :
    J.insertZeroEdgeSegment p (m : ZMod (J.n + 1)) =
      J.edgeSegment (m : ZMod J.n) := by
  unfold insertZeroEdgeSegment edgeSegment
  rw [J.insertZeroVertex_natCast p hm0 (by omega)]
  have hm1 : m + 1 < J.n + 1 := by omega
  have hsucc : (m : ZMod (J.n + 1)) + 1 = (m + 1 : ℕ) := by
    norm_num [Nat.cast_add]
  rw [hsucc, J.insertZeroVertex_natCast p (by omega) hm1]
  congr 2
  norm_num [Nat.cast_add]

theorem insertZeroEdgeSegment_last (J : PolygonalCircle) (p : Plane) :
    J.insertZeroEdgeSegment p (J.n : ZMod (J.n + 1)) =
      segment ℝ (J.vertex 0) p := by
  unfold insertZeroEdgeSegment
  have hn : 0 < J.n := by
    have := J.three_le
    omega
  rw [J.insertZeroVertex_natCast p hn (by omega)]
  have hwrap : (J.n : ZMod (J.n + 1)) + 1 = 0 := by
    calc
      (J.n : ZMod (J.n + 1)) + 1 =
          ((J.n + 1 : ℕ) : ZMod (J.n + 1)) := by
            rw [Nat.cast_add, Nat.cast_one]
      _ = 0 := ZMod.natCast_self (J.n + 1)
  rw [hwrap, J.insertZeroVertex_zero]
  congr 2
  exact ZMod.natCast_self J.n

theorem insertZeroVertex_adjacent_ne (J : PolygonalCircle) {p : Plane}
    (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1)
    (i : ZMod (J.n + 1)) :
    J.insertZeroVertex p i ≠ J.insertZeroVertex p (i + 1) := by
  let m := i.val
  have hi : (m : ZMod (J.n + 1)) = i := ZMod.natCast_zmod_val i
  have hmle : m ≤ J.n := by
    have := i.val_lt
    omega
  rw [← hi]
  by_cases hm0 : m = 0
  · rw [hm0]
    change J.insertZeroVertex p (0 : ZMod (J.n + 1)) ≠
      J.insertZeroVertex p ((0 : ZMod (J.n + 1)) + 1)
    rw [J.insertZeroVertex_zero]
    have htwo : 1 < J.n + 1 := by
      have := J.three_le
      omega
    have hsucc : (0 : ZMod (J.n + 1)) + 1 = (1 : ZMod (J.n + 1)) := by simp
    rw [hsucc]
    unfold insertZeroVertex
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt htwo]
    simp only [if_neg (by omega : (1 : ℕ) ≠ 0)]
    simpa only [Nat.cast_one] using hp1
  by_cases hmn : m = J.n
  · rw [hmn]
    have hn : 0 < J.n := by
      have := J.three_le
      omega
    rw [J.insertZeroVertex_natCast p hn (by omega)]
    have hwrap : (J.n : ZMod (J.n + 1)) + 1 = 0 := by
      calc
        (J.n : ZMod (J.n + 1)) + 1 =
            ((J.n + 1 : ℕ) : ZMod (J.n + 1)) := by
              rw [Nat.cast_add, Nat.cast_one]
        _ = 0 := ZMod.natCast_self (J.n + 1)
    rw [hwrap, J.insertZeroVertex_zero]
    intro h
    apply hp0
    calc
      p = J.vertex (J.n : ZMod J.n) := h.symm
      _ = J.vertex 0 := congrArg J.vertex (ZMod.natCast_self J.n)
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hmlt : m < J.n := lt_of_le_of_ne hmle hmn
    rw [J.insertZeroVertex_natCast p hmpos (by omega)]
    have hsucc : (m : ZMod (J.n + 1)) + 1 = (m + 1 : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hsucc, J.insertZeroVertex_natCast p (by omega) (by omega)]
    simpa only [Nat.cast_add, Nat.cast_one] using
      J.adjacent_ne (m : ZMod J.n)

theorem insertZero_consecutive_inter (J : PolygonalCircle) {p : Plane}
    (hp : p ∈ J.edgeSegment 0) (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1)
    (i : ZMod (J.n + 1)) :
    J.insertZeroEdgeSegment p i ∩ J.insertZeroEdgeSegment p (i + 1) =
      {J.insertZeroVertex p (i + 1)} := by
  have hp' : p ∈ segment ℝ (J.vertex 0) (J.vertex 1) := by
    simpa only [edgeSegment, zero_add] using hp
  let m := i.val
  have hi : (m : ZMod (J.n + 1)) = i := ZMod.natCast_zmod_val i
  have hmle : m ≤ J.n := by
    have := i.val_lt
    omega
  rw [← hi]
  by_cases hm0 : m = 0
  · rw [hm0]
    rw [Nat.cast_zero]
    simp only [zero_add]
    change J.insertZeroEdgeSegment p 0 ∩ J.insertZeroEdgeSegment p 1 =
      {J.insertZeroVertex p 1}
    rw [J.insertZeroEdgeSegment_zero]
    have hn : 1 < J.n := by
      have := J.three_le
      omega
    have hedge1 := J.insertZeroEdgeSegment_middle p (m := 1) (by omega) hn
    have hvertex1 := J.insertZeroVertex_natCast p (m := 1) (by omega) (by omega)
    have hedge1' : J.insertZeroEdgeSegment p (1 : ZMod (J.n + 1)) =
        J.edgeSegment (1 : ZMod J.n) := by
      simpa only [Nat.cast_one] using hedge1
    have hvertex1' : J.insertZeroVertex p (1 : ZMod (J.n + 1)) =
        J.vertex (1 : ZMod J.n) := by
      simpa only [Nat.cast_one] using hvertex1
    rw [hedge1', hvertex1']
    have hbase := J.consecutive_inter 0
    have hsub : segment ℝ p (J.vertex 1) ⊆
        segment ℝ (J.vertex 0) (J.vertex 1) :=
      (convex_segment (J.vertex 0) (J.vertex 1)).segment_subset hp'
        (right_mem_segment ℝ _ _)
    unfold edgeSegment at hbase ⊢
    simp only [zero_add, one_add_one_eq_two] at hbase ⊢
    apply Set.Subset.antisymm
    · intro x hx
      exact hbase ▸ ⟨hsub hx.1, hx.2⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  by_cases hmn : m = J.n
  · rw [hmn]
    have hwrap : (J.n : ZMod (J.n + 1)) + 1 = 0 := by
      calc
        (J.n : ZMod (J.n + 1)) + 1 =
            ((J.n + 1 : ℕ) : ZMod (J.n + 1)) := by
              rw [Nat.cast_add, Nat.cast_one]
        _ = 0 := ZMod.natCast_self (J.n + 1)
    rw [hwrap, J.insertZeroEdgeSegment_last, J.insertZeroEdgeSegment_zero,
      J.insertZeroVertex_zero]
    exact segment_split_inter hp' hp0 hp1
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hmlt : m < J.n := lt_of_le_of_ne hmle hmn
    by_cases hmlast : m + 1 = J.n
    · have hedgeM := J.insertZeroEdgeSegment_middle p hmpos hmlt
      have hedgeLast := J.insertZeroEdgeSegment_last p
      have hsucc : (m : ZMod (J.n + 1)) + 1 = (J.n : ZMod (J.n + 1)) := by
        calc
          (m : ZMod (J.n + 1)) + 1 = (m + 1 : ℕ) := by
            rw [Nat.cast_add, Nat.cast_one]
          _ = (J.n : ℕ) := by rw [hmlast]
      rw [hedgeM, hsucc, hedgeLast]
      have hvertex : J.insertZeroVertex p (J.n : ZMod (J.n + 1)) = J.vertex 0 := by
        rw [J.insertZeroVertex_natCast p (by omega) (by omega)]
        exact congrArg J.vertex (ZMod.natCast_self J.n)
      rw [hvertex]
      have hprev : (m : ZMod J.n) + 1 = 0 := by
        calc
          (m : ZMod J.n) + 1 = (m + 1 : ℕ) := by
            rw [Nat.cast_add, Nat.cast_one]
          _ = (J.n : ℕ) := by rw [hmlast]
          _ = 0 := ZMod.natCast_self J.n
      have hbase := J.consecutive_inter (m : ZMod J.n)
      have hprev2 : (m : ZMod J.n) + 2 = 1 := by
        calc
          (m : ZMod J.n) + 2 = ((m : ZMod J.n) + 1) + 1 := by
            rw [show (2 : ZMod J.n) = 1 + 1 by norm_num]
            abel
          _ = 0 + 1 := by rw [hprev]
          _ = 1 := zero_add 1
      unfold edgeSegment at hbase ⊢
      rw [hprev, hprev2] at hbase
      rw [hprev]
      have hsub : segment ℝ (J.vertex 0) p ⊆
          segment ℝ (J.vertex 0) (J.vertex 1) :=
        (convex_segment (J.vertex 0) (J.vertex 1)).segment_subset
          (left_mem_segment ℝ _ _) hp'
      apply Set.Subset.antisymm
      · intro x hx
        exact hbase ▸ ⟨hx.1, hsub hx.2⟩
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    · have hm1lt : m + 1 < J.n := by omega
      have hedgeM := J.insertZeroEdgeSegment_middle p hmpos hmlt
      have hedgeM1 := J.insertZeroEdgeSegment_middle p (m := m + 1) (by omega) hm1lt
      have hsucc : (m : ZMod (J.n + 1)) + 1 = (m + 1 : ℕ) := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hedgeM, hsucc, hedgeM1]
      have hvertex := J.insertZeroVertex_natCast p (m := m + 1) (by omega) (by omega)
      rw [hvertex]
      simpa only [edgeSegment, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using
        J.consecutive_inter (m : ZMod J.n)

theorem vertex_zero_not_mem_insertZero_first (J : PolygonalCircle) {p : Plane}
    (hp : p ∈ J.edgeSegment 0) (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1) :
    J.vertex 0 ∉ segment ℝ p (J.vertex 1) := by
  have hp' : p ∈ segment ℝ (J.vertex 0) (J.vertex 1) := by
    simpa only [edgeSegment, zero_add] using hp
  intro hmem
  have hinter := segment_split_inter hp' hp0 hp1
  have hboth : J.vertex 0 ∈
      segment ℝ (J.vertex 0) p ∩ segment ℝ p (J.vertex 1) :=
    ⟨left_mem_segment ℝ _ _, hmem⟩
  rw [hinter, Set.mem_singleton_iff] at hboth
  exact hp0 hboth.symm

theorem vertex_one_not_mem_insertZero_last (J : PolygonalCircle) {p : Plane}
    (hp : p ∈ J.edgeSegment 0) (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1) :
    J.vertex 1 ∉ segment ℝ (J.vertex 0) p := by
  have hp' : p ∈ segment ℝ (J.vertex 0) (J.vertex 1) := by
    simpa only [edgeSegment, zero_add] using hp
  intro hmem
  have hinter := segment_split_inter hp' hp0 hp1
  have hboth : J.vertex 1 ∈
      segment ℝ (J.vertex 0) p ∩ segment ℝ p (J.vertex 1) :=
    ⟨hmem, right_mem_segment ℝ _ _⟩
  rw [hinter, Set.mem_singleton_iff] at hboth
  exact hp1 hboth.symm

theorem disjoint_insertZero_first_previous (J : PolygonalCircle) {p : Plane}
    (hp : p ∈ J.edgeSegment 0) (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1) :
    Disjoint (segment ℝ p (J.vertex 1))
      (J.edgeSegment ((J.n - 1 : ℕ) : ZMod J.n)) := by
  have hn : 0 < J.n := by
    have := J.three_le
    omega
  have hp' : p ∈ segment ℝ (J.vertex 0) (J.vertex 1) := by
    simpa only [edgeSegment, zero_add] using hp
  have hprev : ((J.n - 1 : ℕ) : ZMod J.n) + 1 = 0 := by
    calc
      ((J.n - 1 : ℕ) : ZMod J.n) + 1 = ((J.n - 1 + 1 : ℕ) : ZMod J.n) := by
        rw [Nat.cast_add, Nat.cast_one]
      _ = (J.n : ℕ) := congrArg (fun q : ℕ => (q : ZMod J.n))
        (Nat.sub_add_cancel (by omega))
      _ = 0 := ZMod.natCast_self J.n
  have hprev2 : ((J.n - 1 : ℕ) : ZMod J.n) + 2 = 1 := by
    calc
      ((J.n - 1 : ℕ) : ZMod J.n) + 2 =
          (((J.n - 1 : ℕ) : ZMod J.n) + 1) + 1 := by
            rw [show (2 : ZMod J.n) = 1 + 1 by norm_num]
            abel
      _ = 0 + 1 := by rw [hprev]
      _ = 1 := zero_add 1
  have hbase := J.consecutive_inter ((J.n - 1 : ℕ) : ZMod J.n)
  rw [hprev, hprev2] at hbase
  rw [Set.disjoint_left]
  intro x hxFirst hxPrev
  have hxEdge0 : x ∈ J.edgeSegment 0 := by
    simpa only [edgeSegment, zero_add] using
      (convex_segment (J.vertex 0) (J.vertex 1)).segment_subset hp'
        (right_mem_segment ℝ _ _) hxFirst
  have hxBase : x ∈ J.edgeSegment ((J.n - 1 : ℕ) : ZMod J.n) ∩
      J.edgeSegment 0 := ⟨hxPrev, hxEdge0⟩
  unfold edgeSegment at hxBase
  rw [hprev] at hxBase
  have hxBase' : x = J.vertex 0 := by
    simpa only [zero_add, hbase, Set.mem_singleton_iff] using hxBase
  exact J.vertex_zero_not_mem_insertZero_first hp hp0 hp1 (hxBase' ▸ hxFirst)

theorem disjoint_insertZero_last_next (J : PolygonalCircle) {p : Plane}
    (hp : p ∈ J.edgeSegment 0) (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1) :
    Disjoint (segment ℝ (J.vertex 0) p) (J.edgeSegment 1) := by
  have hp' : p ∈ segment ℝ (J.vertex 0) (J.vertex 1) := by
    simpa only [edgeSegment, zero_add] using hp
  have hbase := J.consecutive_inter 0
  simp only [zero_add] at hbase
  rw [Set.disjoint_left]
  intro x hxLast hxNext
  have hxEdge0 : x ∈ J.edgeSegment 0 := by
    simpa only [edgeSegment, zero_add] using
      (convex_segment (J.vertex 0) (J.vertex 1)).segment_subset
        (left_mem_segment ℝ _ _) hp' hxLast
  have hxBase : x ∈ J.edgeSegment 0 ∩ J.edgeSegment 1 := by
    exact ⟨hxEdge0, hxNext⟩
  unfold edgeSegment at hxBase
  simp only [zero_add, one_add_one_eq_two, hbase, Set.mem_singleton_iff] at hxBase
  exact J.vertex_one_not_mem_insertZero_last hp hp0 hp1 (hxBase ▸ hxLast)

private theorem natCast_eq_natCast_of_lt {n m l : ℕ}
    (hm : m < n) (hl : l < n) (h : (m : ZMod n) = (l : ZMod n)) : m = l := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hl] at hv

private theorem natCast_eq_succ_of_pos_lt {n m l : ℕ} [NeZero n] [Fact (1 < n)]
    (hm0 : 0 < m) (hm : m < n) (hl : l < n)
    (h : (m : ZMod n) = (l : ZMod n) + 1) : m = l + 1 := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hm, ZMod.val_add,
    ZMod.val_natCast_of_lt hl, ZMod.val_one] at hv
  by_cases hln : l + 1 < n
  · rwa [Nat.mod_eq_of_lt hln] at hv
  · have hle : n ≤ l + 1 := Nat.le_of_not_gt hln
    have heq : l + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv
    omega

theorem insertZero_first_subset_edge_zero (J : PolygonalCircle) {p : Plane}
    (hp : p ∈ J.edgeSegment 0) :
    segment ℝ p (J.vertex 1) ⊆ J.edgeSegment 0 := by
  have hp' : p ∈ segment ℝ (J.vertex 0) (J.vertex 1) := by
    simpa only [edgeSegment, zero_add] using hp
  intro x hx
  simpa only [edgeSegment, zero_add] using
    (convex_segment (J.vertex 0) (J.vertex 1)).segment_subset hp'
      (right_mem_segment ℝ _ _) hx

theorem insertZero_last_subset_edge_zero (J : PolygonalCircle) {p : Plane}
    (hp : p ∈ J.edgeSegment 0) :
    segment ℝ (J.vertex 0) p ⊆ J.edgeSegment 0 := by
  have hp' : p ∈ segment ℝ (J.vertex 0) (J.vertex 1) := by
    simpa only [edgeSegment, zero_add] using hp
  intro x hx
  simpa only [edgeSegment, zero_add] using
    (convex_segment (J.vertex 0) (J.vertex 1)).segment_subset
      (left_mem_segment ℝ _ _) hp' hx

 
theorem insertZero_nonadjacent_disjoint (J : PolygonalCircle) {p : Plane}
    (hp : p ∈ J.edgeSegment 0) (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1)
    (i j : ZMod (J.n + 1)) (hij : i ≠ j) (hprev : i ≠ j + 1)
    (hnext : j ≠ i + 1) :
    J.insertZeroEdgeSegment p i ∩ J.insertZeroEdgeSegment p j = ∅ := by
  let : Fact (1 < J.n) := ⟨by have := J.three_le; omega⟩
  let m := i.val
  let l := j.val
  have hm : m < J.n + 1 := i.val_lt
  have hl : l < J.n + 1 := j.val_lt
  have hi : (m : ZMod (J.n + 1)) = i := ZMod.natCast_zmod_val i
  have hj : (l : ZMod (J.n + 1)) = j := ZMod.natCast_zmod_val j
  rw [← hi, ← hj] at hij hprev hnext ⊢
  have hmle : m ≤ J.n := by omega
  have hlle : l ≤ J.n := by omega
  have hwrap : (J.n : ZMod (J.n + 1)) + 1 = 0 := by
    calc
      (J.n : ZMod (J.n + 1)) + 1 = ((J.n + 1 : ℕ) : ZMod (J.n + 1)) := by
        rw [Nat.cast_add, Nat.cast_one]
      _ = 0 := ZMod.natCast_self (J.n + 1)
  by_cases hm0 : m = 0
  · rw [hm0] at hij hprev hnext ⊢
    simp only [Nat.cast_zero] at hij hprev hnext ⊢
    by_cases hl0 : l = 0
    · rw [hl0] at hij hprev hnext ⊢
      simp only [Nat.cast_zero] at hij hprev hnext ⊢
      exact (hij rfl).elim
    by_cases hln : l = J.n
    · rw [hln] at hij hprev hnext ⊢
      exact (hprev hwrap.symm).elim
    have hlpos : 0 < l := Nat.pos_of_ne_zero hl0
    have hllt : l < J.n := lt_of_le_of_ne hlle hln
    rw [J.insertZeroEdgeSegment_zero,
      J.insertZeroEdgeSegment_middle p hlpos hllt]
    by_cases hl1 : l = 1
    · rw [hl1] at hnext ⊢
      exact (hnext (by norm_num)).elim
    by_cases hllast : l = J.n - 1
    · rw [hllast]
      exact Set.disjoint_iff_inter_eq_empty.mp
        (J.disjoint_insertZero_first_previous hp hp0 hp1)
    have hOld : J.edgeSegment 0 ∩ J.edgeSegment (l : ZMod J.n) = ∅ := by
      apply J.nonadjacent_disjoint
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt hllt] at hv
        omega
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_add, ZMod.val_natCast_of_lt hllt,
          ZMod.val_one] at hv
        have hsum : l + 1 < J.n := by omega
        rw [Nat.mod_eq_of_lt hsum] at hv
        omega
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hllt, ZMod.val_add, ZMod.val_zero,
          ZMod.val_one, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < J.n)] at hv
        exact hl1 hv
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hxFirst, hxOld⟩
    exact Set.eq_empty_iff_forall_notMem.mp hOld x
      ⟨J.insertZero_first_subset_edge_zero hp hxFirst, hxOld⟩
  by_cases hmn : m = J.n
  · rw [hmn] at hij hprev hnext ⊢
    by_cases hl0 : l = 0
    · rw [hl0] at hij hprev hnext ⊢
      simp only [Nat.cast_zero] at hij hprev hnext ⊢
      exact (hnext hwrap.symm).elim
    by_cases hln : l = J.n
    · rw [hln] at hij hprev hnext ⊢
      exact (hij rfl).elim
    have hlpos : 0 < l := Nat.pos_of_ne_zero hl0
    have hllt : l < J.n := lt_of_le_of_ne hlle hln
    rw [J.insertZeroEdgeSegment_last,
      J.insertZeroEdgeSegment_middle p hlpos hllt]
    by_cases hl1 : l = 1
    · rw [hl1]
      rw [Set.inter_comm]
      simpa only [Nat.cast_one] using Set.disjoint_iff_inter_eq_empty.mp
        (J.disjoint_insertZero_last_next hp hp0 hp1).symm
    by_cases hllast : l = J.n - 1
    · have hcast : (l : ZMod (J.n + 1)) + 1 =
          (J.n : ZMod (J.n + 1)) := by
        rw [hllast]
        calc
          ((J.n - 1 : ℕ) : ZMod (J.n + 1)) + 1 =
              ((J.n - 1 + 1 : ℕ) : ZMod (J.n + 1)) := by
                rw [Nat.cast_add, Nat.cast_one]
          _ = (J.n : ℕ) := congrArg (fun q : ℕ => (q : ZMod (J.n + 1)))
            (Nat.sub_add_cancel (by have := J.three_le; omega))
      exact (hprev hcast.symm).elim
    have hOld : J.edgeSegment 0 ∩ J.edgeSegment (l : ZMod J.n) = ∅ := by
      apply J.nonadjacent_disjoint
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt hllt] at hv
        omega
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_add, ZMod.val_natCast_of_lt hllt,
          ZMod.val_one] at hv
        have hsum : l + 1 < J.n := by omega
        rw [Nat.mod_eq_of_lt hsum] at hv
        omega
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hllt, ZMod.val_add, ZMod.val_zero,
          ZMod.val_one, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < J.n)] at hv
        exact hl1 hv
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hxLast, hxOld⟩
    exact Set.eq_empty_iff_forall_notMem.mp hOld x
      ⟨J.insertZero_last_subset_edge_zero hp hxLast, hxOld⟩
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hmlt : m < J.n := lt_of_le_of_ne hmle hmn
  rw [J.insertZeroEdgeSegment_middle p hmpos hmlt]
  by_cases hl0 : l = 0
  · rw [hl0] at hij hprev hnext ⊢
    simp only [Nat.cast_zero] at hij hprev hnext ⊢
    rw [J.insertZeroEdgeSegment_zero]
    by_cases hm1 : m = 1
    · rw [hm1] at hprev
      exact (hprev (by norm_num)).elim
    by_cases hmlast : m = J.n - 1
    · rw [hmlast]
      rw [Set.inter_comm]
      exact Set.disjoint_iff_inter_eq_empty.mp
        (J.disjoint_insertZero_first_previous hp hp0 hp1)
    have hOld : J.edgeSegment (m : ZMod J.n) ∩ J.edgeSegment 0 = ∅ := by
      apply J.nonadjacent_disjoint
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hmlt, ZMod.val_zero] at hv
        omega
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hmlt, ZMod.val_add, ZMod.val_zero,
          ZMod.val_one, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < J.n)] at hv
        exact hm1 hv
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_add, ZMod.val_natCast_of_lt hmlt,
          ZMod.val_one] at hv
        have hsum : m + 1 < J.n := by omega
        rw [Nat.mod_eq_of_lt hsum] at hv
        omega
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hxOld, hxFirst⟩
    exact Set.eq_empty_iff_forall_notMem.mp hOld x
      ⟨hxOld, J.insertZero_first_subset_edge_zero hp hxFirst⟩
  by_cases hln : l = J.n
  · rw [hln] at hij hprev hnext ⊢
    rw [J.insertZeroEdgeSegment_last]
    by_cases hm1 : m = 1
    · rw [hm1]
      simpa only [Nat.cast_one] using Set.disjoint_iff_inter_eq_empty.mp
        (J.disjoint_insertZero_last_next hp hp0 hp1).symm
    by_cases hmlast : m = J.n - 1
    · have hcast : (m : ZMod (J.n + 1)) + 1 =
          (J.n : ZMod (J.n + 1)) := by
        rw [hmlast]
        calc
          ((J.n - 1 : ℕ) : ZMod (J.n + 1)) + 1 =
              ((J.n - 1 + 1 : ℕ) : ZMod (J.n + 1)) := by
                rw [Nat.cast_add, Nat.cast_one]
          _ = (J.n : ℕ) := congrArg (fun q : ℕ => (q : ZMod (J.n + 1)))
            (Nat.sub_add_cancel (by have := J.three_le; omega))
      exact (hnext hcast.symm).elim
    have hOld : J.edgeSegment (m : ZMod J.n) ∩ J.edgeSegment 0 = ∅ := by
      apply J.nonadjacent_disjoint
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hmlt, ZMod.val_zero] at hv
        omega
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hmlt, ZMod.val_add, ZMod.val_zero,
          ZMod.val_one, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < J.n)] at hv
        exact hm1 hv
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_add, ZMod.val_natCast_of_lt hmlt,
          ZMod.val_one] at hv
        have hsum : m + 1 < J.n := by omega
        rw [Nat.mod_eq_of_lt hsum] at hv
        omega
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hxOld, hxLast⟩
    exact Set.eq_empty_iff_forall_notMem.mp hOld x
      ⟨hxOld, J.insertZero_last_subset_edge_zero hp hxLast⟩
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl0
  have hllt : l < J.n := lt_of_le_of_ne hlle hln
  rw [J.insertZeroEdgeSegment_middle p hlpos hllt]
  apply J.nonadjacent_disjoint
  · intro h
    have hml := natCast_eq_natCast_of_lt hmlt hllt h
    apply hij
    rw [hml]
  · intro h
    have hml := natCast_eq_succ_of_pos_lt hmpos hmlt hllt h
    apply hprev
    rw [hml, Nat.cast_add, Nat.cast_one]
  · intro h
    have hlm := natCast_eq_succ_of_pos_lt hlpos hllt hmlt h
    apply hnext
    rw [hlm, Nat.cast_add, Nat.cast_one]

 
theorem segment_split_union {a b p : Plane} (hp : p ∈ segment ℝ a b) :
    segment ℝ a p ∪ segment ℝ p b = segment ℝ a b := by
  apply Set.Subset.antisymm
  · rintro x (hx | hx)
    · exact (convex_segment a b).segment_subset (left_mem_segment ℝ _ _) hp hx
    · exact (convex_segment a b).segment_subset hp (right_mem_segment ℝ _ _) hx
  · intro x hx
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (right_mem_segment ℝ _ _)
    · have hpRange : p ∈ Set.range (AffineMap.lineMap a b : ℝ → Plane) := by
        rw [segment_eq_image_lineMap] at hp
        obtain ⟨c, -, hc⟩ := hp
        exact ⟨c, hc⟩
      rcases openSegment_subset_union a b hpRange hx with rfl | hx | hx
      · exact Or.inl (right_mem_segment ℝ _ _)
      · exact Or.inl (openSegment_subset_segment ℝ _ _ hx)
      · exact Or.inr (openSegment_subset_segment ℝ _ _ hx)



def insertZero (J : PolygonalCircle) (p : Plane) (hp : p ∈ J.edgeSegment 0)
    (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1) : PolygonalCircle where
  n := J.n + 1
  three_le := by have := J.three_le; omega
  vertex := J.insertZeroVertex p
  adjacent_ne := J.insertZeroVertex_adjacent_ne hp0 hp1
  consecutive_inter := by
    intro i
    simpa only [insertZeroEdgeSegment, add_assoc, one_add_one_eq_two] using
      J.insertZero_consecutive_inter hp hp0 hp1 i
  nonadjacent_disjoint := by
    intro i j hij hprev hnext
    simpa only [insertZeroEdgeSegment] using
      J.insertZero_nonadjacent_disjoint hp hp0 hp1 i j hij hprev hnext

@[simp] theorem insertZero_n (J : PolygonalCircle) (p : Plane)
    (hp : p ∈ J.edgeSegment 0) (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1) :
    (J.insertZero p hp hp0 hp1).n = J.n + 1 := rfl

@[simp] theorem insertZero_vertex_zero (J : PolygonalCircle) (p : Plane)
    (hp : p ∈ J.edgeSegment 0) (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1) :
    (J.insertZero p hp hp0 hp1).vertex 0 = p := by
  exact J.insertZeroVertex_zero p

 
theorem insertZero_carrier (J : PolygonalCircle) (p : Plane) (hp : p ∈ J.edgeSegment 0)
    (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1) :
    (J.insertZero p hp hp0 hp1).carrier = J.carrier := by
  change (⋃ i : ZMod (J.n + 1), J.insertZeroEdgeSegment p i) =
    ⋃ i : ZMod J.n, J.edgeSegment i
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    let m := i.val
    have hm : m < J.n + 1 := i.val_lt
    have hcast : (m : ZMod (J.n + 1)) = i := ZMod.natCast_zmod_val i
    rw [← hcast] at hi
    change x ∈ J.insertZeroEdgeSegment p (m : ZMod (J.n + 1)) at hi
    by_cases hm0 : m = 0
    · rw [hm0, Nat.cast_zero, J.insertZeroEdgeSegment_zero] at hi
      exact ⟨0, J.insertZero_first_subset_edge_zero hp hi⟩
    by_cases hmn : m = J.n
    · rw [hmn, J.insertZeroEdgeSegment_last] at hi
      exact ⟨0, J.insertZero_last_subset_edge_zero hp hi⟩
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hmlt : m < J.n := by omega
    rw [J.insertZeroEdgeSegment_middle p hmpos hmlt] at hi
    exact ⟨(m : ZMod J.n), hi⟩
  · intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    by_cases hi0 : i = 0
    · subst i
      have hp' : p ∈ segment ℝ (J.vertex 0) (J.vertex 1) := by
        simpa only [edgeSegment, zero_add] using hp
      have hsplit := segment_split_union hp'
      have hi' : x ∈ segment ℝ (J.vertex 0) (J.vertex 1) := by
        simpa only [edgeSegment, zero_add] using hi
      rw [← hsplit] at hi'
      rcases hi' with hi' | hi'
      · refine ⟨(J.n : ZMod (J.n + 1)), ?_⟩
        rwa [J.insertZeroEdgeSegment_last]
      · refine ⟨0, ?_⟩
        rwa [J.insertZeroEdgeSegment_zero]
    · let m := i.val
      have hmpos : 0 < m := Nat.pos_of_ne_zero fun hm0 =>
        hi0 ((ZMod.val_eq_zero i).mp hm0)
      have hmlt : m < J.n := i.val_lt
      refine ⟨(m : ZMod (J.n + 1)), ?_⟩
      rw [J.insertZeroEdgeSegment_middle p hmpos hmlt]
      rwa [ZMod.natCast_zmod_val i]

 
def rotate (J : PolygonalCircle) (a : ZMod J.n) : PolygonalCircle where
  n := J.n
  three_le := J.three_le
  vertex i := J.vertex (i + a)
  adjacent_ne i := by
    simpa only [add_right_comm] using J.adjacent_ne (i + a)
  consecutive_inter i := by
    simpa only [add_right_comm] using J.consecutive_inter (i + a)
  nonadjacent_disjoint i j hij hprev hnext := by
    have h := J.nonadjacent_disjoint (i + a) (j + a)
      (fun h => hij (add_right_cancel h))
      (fun h => hprev (add_right_cancel (by calc
        i + a = j + a + 1 := h
        _ = (j + 1) + a := by ring)))
      (fun h => hnext (add_right_cancel (by calc
        j + a = i + a + 1 := h
        _ = (i + 1) + a := by ring)))
    simpa only [add_right_comm] using h

@[simp] theorem rotate_n (J : PolygonalCircle) (a : ZMod J.n) :
    (J.rotate a).n = J.n := rfl

@[simp] theorem rotate_vertex (J : PolygonalCircle) (a i : ZMod J.n) :
    (J.rotate a).vertex i = J.vertex (i + a) := rfl

theorem rotate_edgeSegment (J : PolygonalCircle) (a i : ZMod J.n) :
    (J.rotate a).edgeSegment i = J.edgeSegment (i + a) := by
  change segment ℝ (J.vertex (i + a)) (J.vertex (i + 1 + a)) =
    segment ℝ (J.vertex (i + a)) (J.vertex (i + a + 1))
  rw [add_right_comm i (1 : ZMod J.n) a]

theorem rotate_carrier (J : PolygonalCircle) (a : ZMod J.n) :
    (J.rotate a).carrier = J.carrier := by
  change (⋃ i : ZMod J.n, (J.rotate a).edgeSegment i) =
    ⋃ i : ZMod J.n, J.edgeSegment i
  trans ⋃ i : ZMod J.n, J.edgeSegment (i + a)
  · exact Set.iUnion_congr fun i => J.rotate_edgeSegment a i
  · exact (Equiv.addRight a).surjective.iUnion_comp J.edgeSegment



theorem regions_eq_of_carrier_eq {J J' : PolygonalCircle}
    (hcarrier : J.carrier = J'.carrier) :
    J.interiorRegion = J'.interiorRegion ∧ J.exteriorRegion = J'.exteriorRegion := by
  have hsplitJ' : J'.exteriorRegion ⊆ J.interiorRegion ∪ J.exteriorRegion := by
    intro p hp
    have hpCompl : p ∈ J'.carrierᶜ := by
      rw [← J'.interior_union_exterior]
      exact Or.inr hp
    have hpCompl' : p ∈ J.carrierᶜ := by rwa [hcarrier]
    rwa [← J.interior_union_exterior] at hpCompl'
  have hmeetExterior : (J'.exteriorRegion ∩ J.exteriorRegion).Nonempty := by
    by_contra h
    have hsubsetInterior : J'.exteriorRegion ⊆ J.interiorRegion := by
      intro p hp
      rcases hsplitJ' hp with hpInt | hpExt
      · exact hpInt
      · exact False.elim <| h ⟨p, hp, hpExt⟩
    exact J'.not_isBounded_exteriorRegion
      (J.isBounded_interiorRegion.subset hsubsetInterior)
  have hExteriorSub : J'.exteriorRegion ⊆ J.exteriorRegion :=
    J'.isConnected_exteriorRegion.isPreconnected.subset_right_of_subset_union
      J.isOpen_interiorRegion J.isOpen_exteriorRegion J.disjoint_interior_exterior
      hsplitJ' hmeetExterior
  have hsplitJ : J.exteriorRegion ⊆ J'.interiorRegion ∪ J'.exteriorRegion := by
    intro p hp
    have hpCompl : p ∈ J.carrierᶜ := by
      rw [← J.interior_union_exterior]
      exact Or.inr hp
    have hpCompl' : p ∈ J'.carrierᶜ := by rwa [← hcarrier]
    rwa [← J'.interior_union_exterior] at hpCompl'
  have hmeetExterior' : (J.exteriorRegion ∩ J'.exteriorRegion).Nonempty := by
    obtain ⟨p, hpJ', hpJ⟩ := hmeetExterior
    exact ⟨p, hpJ, hpJ'⟩
  have hExteriorSub' : J.exteriorRegion ⊆ J'.exteriorRegion :=
    J.isConnected_exteriorRegion.isPreconnected.subset_right_of_subset_union
      J'.isOpen_interiorRegion J'.isOpen_exteriorRegion J'.disjoint_interior_exterior
      hsplitJ hmeetExterior'
  have hExterior : J.exteriorRegion = J'.exteriorRegion :=
    Set.Subset.antisymm hExteriorSub' hExteriorSub
  refine ⟨?_, hExterior⟩
  have hcomplements : J.interiorRegion ∪ J.exteriorRegion =
      J'.interiorRegion ∪ J'.exteriorRegion := by
    rw [J.interior_union_exterior, J'.interior_union_exterior, hcarrier]
  apply Set.Subset.antisymm
  · intro p hp
    have hpUnion : p ∈ J'.interiorRegion ∪ J'.exteriorRegion := by
      rw [← hcomplements]
      exact Or.inl hp
    rcases hpUnion with hpInt | hpExt
    · exact hpInt
    · exact False.elim <| Set.disjoint_left.mp J.disjoint_interior_exterior
        hp (hExterior ▸ hpExt)
  · intro p hp
    have hpUnion : p ∈ J.interiorRegion ∪ J.exteriorRegion := by
      rw [hcomplements]
      exact Or.inl hp
    rcases hpUnion with hpInt | hpExt
    · exact hpInt
    · exact False.elim <| Set.disjoint_left.mp J'.disjoint_interior_exterior
        hp (hExterior ▸ hpExt)

theorem rotate_interiorRegion (J : PolygonalCircle) (a : ZMod J.n) :
    (J.rotate a).interiorRegion = J.interiorRegion :=
  (regions_eq_of_carrier_eq (J.rotate_carrier a)).1


def IsVertexPoint (J : PolygonalCircle) (p : Plane) : Prop :=
  ∃ i, J.vertex i = p



theorem IsVertexPoint.mem_edgeSegment_iff {J : PolygonalCircle} {p : Plane}
    (hp : J.IsVertexPoint p) (i : ZMod J.n) :
    p ∈ J.edgeSegment i ↔ p = J.vertex i ∨ p = J.vertex (i + 1) := by
  obtain ⟨j, rfl⟩ := hp
  rw [J.vertex_mem_edgeSegment_iff j i]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (J.vertex_injective h)
    · exact Or.inr (J.vertex_injective h)

theorem isVertexPoint_rotate_iff (J : PolygonalCircle) (a : ZMod J.n) (p : Plane) :
    (J.rotate a).IsVertexPoint p ↔ J.IsVertexPoint p := by
  change (∃ i : ZMod J.n, J.vertex (i + a) = p) ↔
    ∃ i : ZMod J.n, J.vertex i = p
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i + a, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i - a, ?_⟩
    simpa only [rotate_vertex, sub_add_cancel] using hi

theorem isVertexPoint_insertZero (J : PolygonalCircle) (p : Plane)
    (hp : p ∈ J.edgeSegment 0) (hp0 : p ≠ J.vertex 0) (hp1 : p ≠ J.vertex 1)
    {q : Plane} (hq : J.IsVertexPoint q) :
    (J.insertZero p hp hp0 hp1).IsVertexPoint q := by
  obtain ⟨i, rfl⟩ := hq
  by_cases hi0 : i = 0
  · subst i
    refine ⟨(J.n : ZMod (J.n + 1)), ?_⟩
    change J.insertZeroVertex p (J.n : ZMod (J.n + 1)) = J.vertex 0
    rw [J.insertZeroVertex_natCast p (by have := J.three_le; omega) (by omega)]
    exact congrArg J.vertex (ZMod.natCast_self J.n)
  · let m := i.val
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm =>
      hi0 ((ZMod.val_eq_zero i).mp hm)
    have hmlt : m < J.n := i.val_lt
    refine ⟨(m : ZMod (J.n + 1)), ?_⟩
    change J.insertZeroVertex p (m : ZMod (J.n + 1)) = J.vertex i
    rw [J.insertZeroVertex_natCast p hm0 (by omega), ZMod.natCast_zmod_val i]


theorem exists_refinement_vertex_zero (J : PolygonalCircle) {p : Plane}
    (hp : p ∈ J.carrier) :
    ∃ J' : PolygonalCircle,
      J'.carrier = J.carrier ∧ J'.vertex 0 = p ∧
        ∀ q, J.IsVertexPoint q → J'.IsVertexPoint q := by
  simp only [carrier, Set.mem_iUnion] at hp
  obtain ⟨i, hi⟩ := hp
  let R := J.rotate i
  have hiR : p ∈ R.edgeSegment 0 := by
    change p ∈ (J.rotate i).edgeSegment (0 : ZMod J.n)
    rw [J.rotate_edgeSegment]
    simpa only [zero_add] using hi
  by_cases hp0 : p = R.vertex 0
  · refine ⟨R, J.rotate_carrier i, hp0.symm, ?_⟩
    intro q hq
    exact (J.isVertexPoint_rotate_iff i q).mpr hq
  by_cases hp1 : p = R.vertex 1
  · let R' := R.rotate 1
    refine ⟨R', ?_, ?_, ?_⟩
    · exact (R.rotate_carrier 1).trans (J.rotate_carrier i)
    · dsimp [R']
      change R.vertex ((0 : ZMod R.n) + 1) = p
      rw [zero_add]
      exact hp1.symm
    · intro q hq
      exact (R.isVertexPoint_rotate_iff 1 q).mpr
        ((J.isVertexPoint_rotate_iff i q).mpr hq)
  · let J' := R.insertZero p hiR hp0 hp1
    refine ⟨J', (R.insertZero_carrier p hiR hp0 hp1).trans (J.rotate_carrier i), ?_, ?_⟩
    · exact R.insertZero_vertex_zero p hiR hp0 hp1
    · intro q hq
      exact R.isVertexPoint_insertZero p hiR hp0 hp1
        ((J.isVertexPoint_rotate_iff i q).mpr hq)



theorem exists_refinement_vertices (J : PolygonalCircle) (F : Finset Plane)
    (hF : ∀ p ∈ F, p ∈ J.carrier) :
    ∃ J' : PolygonalCircle, J'.carrier = J.carrier ∧
      ∀ p ∈ F, J'.IsVertexPoint p := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      exact ⟨J, rfl, by simp⟩
  | @insert p F hpF ih =>
      obtain ⟨K, hKcarrier, hKF⟩ := ih (fun q hq => hF q (Finset.mem_insert_of_mem hq))
      have hpK : p ∈ K.carrier := by
        rw [hKcarrier]
        exact hF p (Finset.mem_insert_self p F)
      obtain ⟨K', hK'carrier, hK'p, hkeep⟩ := K.exists_refinement_vertex_zero hpK
      refine ⟨K', hK'carrier.trans hKcarrier, ?_⟩
      intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact ⟨0, hK'p⟩
      · exact hkeep q (hKF q hq)



structure ProperChord (J : PolygonalCircle) where
   
  P : Plane
   
  Q : Plane
  ne : P ≠ Q
  P_mem : P ∈ J.carrier
  Q_mem : Q ∈ J.carrier
  interior_subset : segment ℝ P Q \ {P, Q} ⊆ J.interiorRegion

namespace ProperChord

variable {J : PolygonalCircle} (C : J.ProperChord)



def congrCarrier {J' : PolygonalCircle} (hcarrier : J'.carrier = J.carrier) :
    J'.ProperChord where
  P := C.P
  Q := C.Q
  ne := C.ne
  P_mem := by rw [hcarrier]; exact C.P_mem
  Q_mem := by rw [hcarrier]; exact C.Q_mem
  interior_subset := by
    rw [(regions_eq_of_carrier_eq hcarrier).1]
    exact C.interior_subset

 
def rotate (a : ZMod J.n) : (J.rotate a).ProperChord where
  P := C.P
  Q := C.Q
  ne := C.ne
  P_mem := by rw [J.rotate_carrier]; exact C.P_mem
  Q_mem := by rw [J.rotate_carrier]; exact C.Q_mem
  interior_subset := by
    rw [J.rotate_interiorRegion]
    exact C.interior_subset

 
theorem segment_inter_carrier :
    segment ℝ C.P C.Q ∩ J.carrier = {C.P, C.Q} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxSegment, hxCarrier⟩
    by_contra hxEndpoints
    have hxInterior := C.interior_subset ⟨hxSegment, hxEndpoints⟩
    have hxCompl : x ∈ J.carrierᶜ := by
      rw [← J.interior_union_exterior]
      exact Or.inl hxInterior
    exact hxCompl hxCarrier
  · intro x hx
    rcases hx with rfl | rfl
    · exact ⟨left_mem_segment ℝ _ _, C.P_mem⟩
    · exact ⟨right_mem_segment ℝ _ _, C.Q_mem⟩

theorem interior_nonempty :
    (segment ℝ C.P C.Q \ {C.P, C.Q}).Nonempty := by
  refine ⟨midpoint ℝ C.P C.Q, midpoint_mem_segment C.P C.Q, ?_⟩
  intro h
  rcases h with h | h
  · exact C.ne ((midpoint_eq_left_iff (R := ℝ)).mp h)
  · exact C.ne ((midpoint_eq_right_iff (R := ℝ)).mp h)


theorem endpoint_edges_ne {i j : ZMod J.n} (hi : C.P ∈ J.edgeSegment i)
    (hj : C.Q ∈ J.edgeSegment j) : i ≠ j := by
  intro hij
  subst j
  let m := midpoint ℝ C.P C.Q
  have hmSegment : m ∈ segment ℝ C.P C.Q := midpoint_mem_segment C.P C.Q
  have hmEndpoints : m ∉ ({C.P, C.Q} : Set Plane) := by
    intro hm
    rcases hm with hm | hm
    · exact C.ne ((midpoint_eq_left_iff (R := ℝ)).mp hm)
    · exact C.ne ((midpoint_eq_right_iff (R := ℝ)).mp hm)
  have hmInterior : m ∈ J.interiorRegion :=
    C.interior_subset ⟨hmSegment, hmEndpoints⟩
  have hmEdge : m ∈ J.edgeSegment i := by
    exact (convex_segment (𝕜 := ℝ) (J.vertex i) (J.vertex (i + 1))).segment_subset
      hi hj hmSegment
  have hmCarrier : m ∈ J.carrier := J.edgeSegment_subset_carrier i hmEdge
  have hmCompl : m ∈ J.carrierᶜ := by
    rw [← J.interior_union_exterior]
    exact Or.inl hmInterior
  exact hmCompl hmCarrier


theorem exists_vertex_normalization :
    ∃ J' : PolygonalCircle, ∃ k : ℕ,
      2 ≤ k ∧ k + 1 < J'.n ∧ J'.carrier = J.carrier ∧
        J'.vertex 0 = C.P ∧ J'.vertex (k : ZMod J'.n) = C.Q ∧
          ∃ C' : J'.ProperChord, C'.P = C.P ∧ C'.Q = C.Q := by
  obtain ⟨JP, hJPcarrier, hJPP, -⟩ :=
    J.exists_refinement_vertex_zero C.P_mem
  let CP : JP.ProperChord := C.congrCarrier hJPcarrier
  obtain ⟨JQ, hJQcarrier, hJQQ, hkeep⟩ :=
    JP.exists_refinement_vertex_zero CP.Q_mem
  have hPVertex : JQ.IsVertexPoint C.P := by
    apply hkeep C.P
    exact ⟨0, hJPP⟩
  obtain ⟨i, hiP⟩ := hPVertex
  have hi0 : i ≠ 0 := by
    intro hi0
    subst i
    apply C.ne
    calc
      C.P = JQ.vertex 0 := hiP.symm
      _ = C.Q := hJQQ
  let R := JQ.rotate i
  let d : ZMod JQ.n := -i
  have hd0 : d ≠ 0 := by
    intro hd
    apply hi0
    have : -d = i := by simp [d]
    rw [hd] at this
    simpa using this.symm
  have hRcarrier : R.carrier = J.carrier := by
    exact (JQ.rotate_carrier i).trans (hJQcarrier.trans hJPcarrier)
  have hRzero : R.vertex 0 = C.P := by
    change JQ.vertex ((0 : ZMod JQ.n) + i) = C.P
    simpa only [zero_add] using hiP
  have hRk : R.vertex (d.val : ZMod R.n) = C.Q := by
    have hdcast : (d.val : ZMod JQ.n) = d := ZMod.natCast_zmod_val d
    change JQ.vertex ((d.val : ZMod JQ.n) + i) = C.Q
    rw [hdcast]
    simp only [d, neg_add_cancel]
    exact hJQQ
  let CR : R.ProperChord := C.congrCarrier hRcarrier
  have hk1 : d.val ≠ 1 := by
    intro hk1
    have hPedge : CR.P ∈ R.edgeSegment 0 := by
      change C.P ∈ R.edgeSegment 0
      rw [← hRzero]
      exact left_mem_segment ℝ _ _
    have hQedge : CR.Q ∈ R.edgeSegment 0 := by
      change C.Q ∈ R.edgeSegment 0
      rw [← hRk, hk1]
      unfold edgeSegment
      simpa only [Nat.cast_one, zero_add] using
        right_mem_segment ℝ (R.vertex 0) (R.vertex 1)
    exact (CR.endpoint_edges_ne hPedge hQedge) rfl
  have hklast : d.val + 1 ≠ JQ.n := by
    intro hlast
    change d.val + 1 = R.n at hlast
    have hQedge : CR.Q ∈ R.edgeSegment (d.val : ZMod R.n) := by
      change C.Q ∈ R.edgeSegment (d.val : ZMod R.n)
      rw [← hRk]
      exact left_mem_segment ℝ _ _
    have hsucc : (d.val : ZMod R.n) + 1 = 0 := by
      calc
        (d.val : ZMod R.n) + 1 = ((d.val + 1 : ℕ) : ZMod R.n) := by
          rw [Nat.cast_add, Nat.cast_one]
        _ = (R.n : ℕ) := by rw [hlast]
        _ = 0 := ZMod.natCast_self R.n
    have hPedge : CR.P ∈ R.edgeSegment (d.val : ZMod R.n) := by
      change C.P ∈ R.edgeSegment (d.val : ZMod R.n)
      rw [← hRzero]
      unfold edgeSegment
      rw [hsucc]
      exact right_mem_segment ℝ _ _
    exact (CR.endpoint_edges_ne hPedge hQedge) rfl
  refine ⟨R, d.val, ?_, ?_, hRcarrier, hRzero, hRk, CR, rfl, rfl⟩
  · have hdpos := Nat.pos_of_ne_zero fun hdval => hd0 ((ZMod.val_eq_zero d).mp hdval)
    omega
  · have := d.val_lt
    change d.val + 1 < JQ.n
    omega

 
def symm : J.ProperChord where
  P := C.Q
  Q := C.P
  ne := C.ne.symm
  P_mem := C.Q_mem
  Q_mem := C.P_mem
  interior_subset := by
    rw [segment_symm]
    simpa only [Set.pair_comm] using C.interior_subset

 
def forwardCutVertex (k : ℕ) : ZMod (k + 1) → Plane :=
  fun i => J.vertex (i.val : ZMod J.n)

theorem forwardCutVertex_natCast {k m : ℕ} (hm : m < k + 1) :
    forwardCutVertex (J := J) k (m : ZMod (k + 1)) = J.vertex (m : ZMod J.n) := by
  unfold forwardCutVertex
  rw [ZMod.val_natCast_of_lt hm]

theorem edgeBeforeChord_inter_chord {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    J.edgeSegment ((k - 1 : ℕ) : ZMod J.n) ∩ segment ℝ C.Q C.P = {C.Q} := by
  let : Fact (1 < J.n) := ⟨by omega⟩
  have hkpos : 0 < k := by omega
  have hkmem : C.Q ∈ J.edgeSegment ((k - 1 : ℕ) : ZMod J.n) := by
    rw [← hQ]
    apply (J.vertex_mem_edgeSegment_iff (k : ZMod J.n)
      ((k - 1 : ℕ) : ZMod J.n)).mpr
    right
    calc
      (k : ZMod J.n) = ((k - 1 + 1 : ℕ) : ZMod J.n) :=
        congrArg (fun q : ℕ => (q : ZMod J.n)) (by omega)
      _ = ((k - 1 : ℕ) : ZMod J.n) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
  have hPnot : C.P ∉ J.edgeSegment ((k - 1 : ℕ) : ZMod J.n) := by
    rw [← hP]
    intro hmem
    rcases (J.vertex_mem_edgeSegment_iff (0 : ZMod J.n)
      ((k - 1 : ℕ) : ZMod J.n)).mp hmem with h | h
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : k - 1 < J.n)] at hv
      omega
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_add,
        ZMod.val_natCast_of_lt (by omega : k - 1 < J.n), ZMod.val_one] at hv
      rw [Nat.mod_eq_of_lt (by omega : k - 1 + 1 < J.n)] at hv
      omega
  apply Set.Subset.antisymm
  · rintro x ⟨hxEdge, hxChord⟩
    have hxCarrier : x ∈ J.carrier := J.edgeSegment_subset_carrier _ hxEdge
    have hx : x ∈ segment ℝ C.P C.Q ∩ J.carrier := by
      rw [segment_symm]
      exact ⟨hxChord, hxCarrier⟩
    rw [C.segment_inter_carrier] at hx
    rcases hx with rfl | rfl
    · exact (hPnot hxEdge).elim
    · exact Set.mem_singleton _
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨hkmem, left_mem_segment ℝ _ _⟩

theorem chord_inter_firstEdge {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    segment ℝ C.Q C.P ∩ J.edgeSegment 0 = {C.P} := by
  let : Fact (1 < J.n) := ⟨by omega⟩
  have hQnot : C.Q ∉ J.edgeSegment 0 := by
    rw [← hQ]
    intro hmem
    rcases (J.vertex_mem_edgeSegment_iff (k : ZMod J.n) 0).mp hmem with h | h
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : k < J.n), ZMod.val_zero] at hv
      omega
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : k < J.n), ZMod.val_add,
        ZMod.val_zero, ZMod.val_one, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < J.n)] at hv
      omega
  have hPmem : C.P ∈ J.edgeSegment 0 := by
    rw [← hP]
    exact left_mem_segment ℝ _ _
  apply Set.Subset.antisymm
  · rintro x ⟨hxChord, hxEdge⟩
    have hxCarrier : x ∈ J.carrier := J.edgeSegment_subset_carrier _ hxEdge
    have hx : x ∈ segment ℝ C.P C.Q ∩ J.carrier := by
      rw [segment_symm]
      exact ⟨hxChord, hxCarrier⟩
    rw [C.segment_inter_carrier] at hx
    rcases hx with rfl | rfl
    · exact Set.mem_singleton _
    · exact (hQnot hxEdge).elim
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨right_mem_segment ℝ _ _, hPmem⟩

theorem chord_disjoint_middleEdge {k m : ℕ} (hm0 : 0 < m) (hmk : m + 1 < k)
    (hk : k < J.n) (hP : J.vertex 0 = C.P)
    (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    Disjoint (segment ℝ C.Q C.P) (J.edgeSegment (m : ZMod J.n)) := by
  let : Fact (1 < J.n) := ⟨by omega⟩
  have hPnot : C.P ∉ J.edgeSegment (m : ZMod J.n) := by
    rw [← hP]
    intro hmem
    rcases (J.vertex_mem_edgeSegment_iff (0 : ZMod J.n) (m : ZMod J.n)).mp hmem with h | h
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : m < J.n)] at hv
      omega
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_add, ZMod.val_natCast_of_lt (by omega : m < J.n),
        ZMod.val_one, Nat.mod_eq_of_lt (by omega : m + 1 < J.n)] at hv
      omega
  have hQnot : C.Q ∉ J.edgeSegment (m : ZMod J.n) := by
    rw [← hQ]
    intro hmem
    rcases (J.vertex_mem_edgeSegment_iff (k : ZMod J.n) (m : ZMod J.n)).mp hmem with h | h
    · have := natCast_eq_natCast_of_lt hk (by omega : m < J.n) h
      omega
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hk, ZMod.val_add,
        ZMod.val_natCast_of_lt (by omega : m < J.n), ZMod.val_one,
        Nat.mod_eq_of_lt (by omega : m + 1 < J.n)] at hv
      omega
  rw [Set.disjoint_left]
  intro x hxChord hxEdge
  have hxCarrier : x ∈ J.carrier := J.edgeSegment_subset_carrier _ hxEdge
  have hx : x ∈ segment ℝ C.P C.Q ∩ J.carrier := by
    rw [segment_symm]
    exact ⟨hxChord, hxCarrier⟩
  rw [C.segment_inter_carrier] at hx
  exact hx.elim (fun h => hPnot (h ▸ hxEdge)) (fun h => hQnot (h ▸ hxEdge))

 
def forwardCutEdgeSegment (k : ℕ) (i : ZMod (k + 1)) : Set Plane :=
  segment ℝ (forwardCutVertex (J := J) k i)
    (forwardCutVertex (J := J) k (i + 1))

theorem forwardCutEdgeSegment_of_lt {k m : ℕ} (hm : m < k) :
    forwardCutEdgeSegment (J := J) k (m : ZMod (k + 1)) =
      J.edgeSegment (m : ZMod J.n) := by
  unfold forwardCutEdgeSegment edgeSegment
  rw [forwardCutVertex_natCast (J := J) (by omega)]
  have hsucc : (m : ZMod (k + 1)) + 1 = (m + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [hsucc, forwardCutVertex_natCast (J := J) (by omega)]
  congr 2
  rw [Nat.cast_add, Nat.cast_one]

theorem forwardCutEdgeSegment_last {k : ℕ} (_ : k < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    forwardCutEdgeSegment (J := J) k (k : ZMod (k + 1)) = segment ℝ C.Q C.P := by
  unfold forwardCutEdgeSegment
  rw [forwardCutVertex_natCast (J := J) (by omega), hQ]
  have hwrap : (k : ZMod (k + 1)) + 1 = 0 := by
    calc
      (k : ZMod (k + 1)) + 1 = ((k + 1 : ℕ) : ZMod (k + 1)) := by
        rw [Nat.cast_add, Nat.cast_one]
      _ = 0 := ZMod.natCast_self (k + 1)
  rw [hwrap]
  unfold forwardCutVertex
  rw [ZMod.val_zero]
  simp only [Nat.cast_zero]
  rw [hP]

theorem forwardCutVertex_adjacent_ne {k : ℕ} (_ : 2 ≤ k) (_ : k < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q)
    (i : ZMod (k + 1)) :
    forwardCutVertex (J := J) k i ≠ forwardCutVertex (J := J) k (i + 1) := by
  let m := i.val
  have hm : m < k + 1 := i.val_lt
  have hcast : (m : ZMod (k + 1)) = i := ZMod.natCast_zmod_val i
  rw [← hcast]
  by_cases hmk : m = k
  · rw [hmk, forwardCutVertex_natCast (J := J) (by omega), hQ]
    have hwrap : (k : ZMod (k + 1)) + 1 = 0 := by
      calc
        (k : ZMod (k + 1)) + 1 = ((k + 1 : ℕ) : ZMod (k + 1)) := by
          rw [Nat.cast_add, Nat.cast_one]
        _ = 0 := ZMod.natCast_self (k + 1)
    rw [hwrap]
    unfold forwardCutVertex
    rw [ZMod.val_zero]
    simp only [Nat.cast_zero]
    rw [hP]
    exact C.ne.symm
  · have hmlt : m < k := by omega
    rw [forwardCutVertex_natCast (J := J) (by omega)]
    have hsucc : (m : ZMod (k + 1)) + 1 = (m + 1 : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hsucc, forwardCutVertex_natCast (J := J) (by omega)]
    simpa only [Nat.cast_add, Nat.cast_one] using J.adjacent_ne (m : ZMod J.n)

theorem forwardCut_consecutive_inter {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q)
    (i : ZMod (k + 1)) :
    forwardCutEdgeSegment (J := J) k i ∩
      forwardCutEdgeSegment (J := J) k (i + 1) =
        {forwardCutVertex (J := J) k (i + 1)} := by
  let : Fact (1 < k + 1) := ⟨by omega⟩
  let m := i.val
  have hm : m < k + 1 := i.val_lt
  have hcast : (m : ZMod (k + 1)) = i := ZMod.natCast_zmod_val i
  rw [← hcast]
  by_cases hmk : m = k
  · rw [hmk, C.forwardCutEdgeSegment_last (by omega) hP hQ]
    have hwrap : (k : ZMod (k + 1)) + 1 = 0 := by
      calc
        (k : ZMod (k + 1)) + 1 = ((k + 1 : ℕ) : ZMod (k + 1)) := by
          rw [Nat.cast_add, Nat.cast_one]
        _ = 0 := ZMod.natCast_self (k + 1)
    rw [hwrap]
    unfold forwardCutEdgeSegment forwardCutVertex
    simp only [zero_add, ZMod.val_zero, ZMod.val_one]
    simp only [Nat.cast_zero, Nat.cast_one]
    rw [hP]
    have hfirst := C.chord_inter_firstEdge hk2 hk hP hQ
    unfold edgeSegment at hfirst
    simp only [zero_add] at hfirst
    rw [hP] at hfirst
    exact hfirst
  have hmlt : m < k := by omega
  by_cases hmnext : m + 1 = k
  · rw [forwardCutEdgeSegment_of_lt (J := J) hmlt]
    have hsucc : (m : ZMod (k + 1)) + 1 = (k : ZMod (k + 1)) := by
      calc
        (m : ZMod (k + 1)) + 1 = (m + 1 : ℕ) := by
          rw [Nat.cast_add, Nat.cast_one]
        _ = (k : ℕ) := by rw [hmnext]
    rw [hsucc, C.forwardCutEdgeSegment_last (by omega) hP hQ]
    rw [forwardCutVertex_natCast (J := J) (by omega), hQ]
    have hmEq : m = k - 1 := by omega
    rw [hmEq]
    exact C.edgeBeforeChord_inter_chord hk2 hk hP hQ
  · have hm2 : m + 1 < k := by omega
    rw [forwardCutEdgeSegment_of_lt (J := J) hmlt]
    have hsucc : (m : ZMod (k + 1)) + 1 = (m + 1 : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hsucc, forwardCutEdgeSegment_of_lt (J := J) hm2]
    rw [forwardCutVertex_natCast (J := J) (by omega)]
    simpa only [edgeSegment, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using J.consecutive_inter (m : ZMod J.n)

theorem forwardCut_nonadjacent_disjoint {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q)
    (i j : ZMod (k + 1)) (hij : i ≠ j) (hprev : i ≠ j + 1)
    (hnext : j ≠ i + 1) :
    forwardCutEdgeSegment (J := J) k i ∩
      forwardCutEdgeSegment (J := J) k j = ∅ := by
  let : Fact (1 < J.n) := ⟨by omega⟩
  let m := i.val
  let l := j.val
  have hm : m < k + 1 := i.val_lt
  have hl : l < k + 1 := j.val_lt
  have hi : (m : ZMod (k + 1)) = i := ZMod.natCast_zmod_val i
  have hj : (l : ZMod (k + 1)) = j := ZMod.natCast_zmod_val j
  rw [← hi, ← hj] at hij hprev hnext ⊢
  have hmle : m ≤ k := by omega
  have hlle : l ≤ k := by omega
  have hwrap : (k : ZMod (k + 1)) + 1 = 0 := by
    calc
      (k : ZMod (k + 1)) + 1 = ((k + 1 : ℕ) : ZMod (k + 1)) := by
        rw [Nat.cast_add, Nat.cast_one]
      _ = 0 := ZMod.natCast_self (k + 1)
  by_cases hmk : m = k
  · rw [hmk] at hij hprev hnext ⊢
    by_cases hlk : l = k
    · rw [hlk] at hij
      exact (hij rfl).elim
    have hllt : l < k := by omega
    by_cases hl0 : l = 0
    · rw [hl0, Nat.cast_zero] at hnext
      exact (hnext hwrap.symm).elim
    by_cases hlsucc : l + 1 = k
    · apply False.elim
      apply hprev
      calc
        (k : ZMod (k + 1)) = (l + 1 : ℕ) := by rw [hlsucc]
        _ = (l : ZMod (k + 1)) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [C.forwardCutEdgeSegment_last (by omega) hP hQ,
      forwardCutEdgeSegment_of_lt (J := J) hllt]
    exact Set.disjoint_iff_inter_eq_empty.mp
      (C.chord_disjoint_middleEdge (Nat.pos_of_ne_zero hl0) (by omega)
        (by omega) hP hQ)
  have hmlt : m < k := by omega
  by_cases hlk : l = k
  · rw [hlk] at hij hprev hnext ⊢
    by_cases hm0 : m = 0
    · rw [hm0, Nat.cast_zero] at hprev
      exact (hprev hwrap.symm).elim
    by_cases hmsucc : m + 1 = k
    · apply False.elim
      apply hnext
      calc
        (k : ZMod (k + 1)) = (m + 1 : ℕ) := by rw [hmsucc]
        _ = (m : ZMod (k + 1)) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [forwardCutEdgeSegment_of_lt (J := J) hmlt,
      C.forwardCutEdgeSegment_last (by omega) hP hQ]
    exact Set.disjoint_iff_inter_eq_empty.mp
      (C.chord_disjoint_middleEdge (Nat.pos_of_ne_zero hm0) (by omega)
        (by omega) hP hQ).symm
  have hllt : l < k := by omega
  rw [forwardCutEdgeSegment_of_lt (J := J) hmlt,
    forwardCutEdgeSegment_of_lt (J := J) hllt]
  apply J.nonadjacent_disjoint
  · intro h
    have hml := natCast_eq_natCast_of_lt (by omega : m < J.n) (by omega : l < J.n) h
    apply hij
    rw [hml]
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : m < J.n), ZMod.val_add,
      ZMod.val_natCast_of_lt (by omega : l < J.n)] at hv
    have hone : (1 : ZMod J.n).val = 1 := by
      rw [ZMod.val_one]
    rw [hone, Nat.mod_eq_of_lt (by omega : l + 1 < J.n)] at hv
    apply hprev
    rw [hv, Nat.cast_add, Nat.cast_one]
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : l < J.n), ZMod.val_add,
      ZMod.val_natCast_of_lt (by omega : m < J.n)] at hv
    have hone : (1 : ZMod J.n).val = 1 := by
      rw [ZMod.val_one]
    rw [hone, Nat.mod_eq_of_lt (by omega : m + 1 < J.n)] at hv
    apply hnext
    rw [hv, Nat.cast_add, Nat.cast_one]

 
def forwardCutCircle {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    PolygonalCircle where
  n := k + 1
  three_le := by omega
  vertex := forwardCutVertex (J := J) k
  adjacent_ne := C.forwardCutVertex_adjacent_ne hk2 (by omega) hP hQ
  consecutive_inter := by
    intro i
    simpa only [forwardCutEdgeSegment, add_assoc, one_add_one_eq_two] using
      C.forwardCut_consecutive_inter hk2 hk hP hQ i
  nonadjacent_disjoint := by
    intro i j hij hprev hnext
    simpa only [forwardCutEdgeSegment] using
      C.forwardCut_nonadjacent_disjoint hk2 hk hP hQ i j hij hprev hnext

 
def forwardArc (k : ℕ) : Set Plane :=
  ⋃ m : Fin k, J.edgeSegment (m.val : ZMod J.n)

theorem forwardCutCircle_carrier {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    (C.forwardCutCircle hk2 hk hP hQ).carrier =
      forwardArc (J := J) k ∪ segment ℝ C.Q C.P := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [PolygonalCircle.carrier, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    let m := i.val
    have hm : m < k + 1 := i.val_lt
    have hcast : (m : ZMod (k + 1)) = i := ZMod.natCast_zmod_val i
    rw [← hcast] at hi
    change x ∈ forwardCutEdgeSegment (J := J) k (m : ZMod (k + 1)) at hi
    by_cases hmk : m = k
    · right
      rwa [hmk, C.forwardCutEdgeSegment_last (by omega) hP hQ] at hi
    · left
      have hmlt : m < k := by omega
      simp only [forwardArc, Set.mem_iUnion]
      refine ⟨⟨m, hmlt⟩, ?_⟩
      rwa [forwardCutEdgeSegment_of_lt (J := J) hmlt] at hi
  · rintro x (hx | hx)
    · simp only [forwardArc, Set.mem_iUnion] at hx
      obtain ⟨m, hm⟩ := hx
      simp only [PolygonalCircle.carrier, Set.mem_iUnion]
      refine ⟨(m.val : ZMod (k + 1)), ?_⟩
      change x ∈ forwardCutEdgeSegment (J := J) k (m.val : ZMod (k + 1))
      rwa [forwardCutEdgeSegment_of_lt (J := J) m.isLt]
    · simp only [PolygonalCircle.carrier, Set.mem_iUnion]
      refine ⟨(k : ZMod (k + 1)), ?_⟩
      change x ∈ forwardCutEdgeSegment (J := J) k (k : ZMod (k + 1))
      rwa [C.forwardCutEdgeSegment_last (by omega) hP hQ]

theorem endpoints_mem_forwardArc {k : ℕ} (hk2 : 2 ≤ k) (_ : k < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    C.P ∈ forwardArc (J := J) k ∧ C.Q ∈ forwardArc (J := J) k := by
  constructor
  · simp only [forwardArc, Set.mem_iUnion]
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hmem : C.P ∈ J.edgeSegment 0 := by
      rw [← hP]
      exact left_mem_segment ℝ _ _
    simpa using hmem
  · simp only [forwardArc, Set.mem_iUnion]
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    change C.Q ∈ J.edgeSegment ((k - 1 : ℕ) : ZMod J.n)
    rw [← hQ]
    apply (J.vertex_mem_edgeSegment_iff (k : ZMod J.n)
      ((k - 1 : ℕ) : ZMod J.n)).mpr
    right
    calc
      (k : ZMod J.n) = ((k - 1 + 1 : ℕ) : ZMod J.n) :=
        congrArg (fun q : ℕ => (q : ZMod J.n)) (by omega)
      _ = ((k - 1 : ℕ) : ZMod J.n) + 1 := by rw [Nat.cast_add, Nat.cast_one]

theorem forwardArc_interior_nonempty {k : ℕ} (hk2 : 2 ≤ k) (_ : k < J.n)
    (hP : J.vertex 0 = C.P) (_ : J.vertex (k : ZMod J.n) = C.Q) :
    (forwardArc (J := J) k \ {C.P, C.Q}).Nonempty := by
  refine ⟨J.vertex 1, ?_, ?_⟩
  · simp only [forwardArc, Set.mem_iUnion]
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hmem : J.vertex 1 ∈ J.edgeSegment 0 := by
      unfold edgeSegment
      simpa only [zero_add] using right_mem_segment ℝ (J.vertex 0) (J.vertex 1)
    simpa using hmem
  · intro hendpoint
    rcases hendpoint with h | h
    · apply J.adjacent_ne 0
      simpa only [zero_add, hP] using h.symm
    · have hPedge : C.P ∈ J.edgeSegment 0 := by
        rw [← hP]
        exact left_mem_segment ℝ _ _
      have hQedge : C.Q ∈ J.edgeSegment 0 := by
        rw [← h]
        unfold edgeSegment
        simpa only [zero_add] using right_mem_segment ℝ (J.vertex 0) (J.vertex 1)
      exact (C.endpoint_edges_ne hPedge hQedge) rfl

theorem forwardArc_subset_carrier {k : ℕ} :
    forwardArc (J := J) k ⊆ J.carrier := by
  intro x hx
  simp only [forwardArc, Set.mem_iUnion] at hx
  obtain ⟨m, hm⟩ := hx
  exact J.edgeSegment_subset_carrier _ hm



def backwardArc (k : ℕ) : Set Plane :=
  forwardArc (J := J.rotate (k : ZMod J.n)) (J.n - k)

theorem backwardArc_subset_carrier {k : ℕ} :
    backwardArc (J := J) k ⊆ J.carrier := by
  intro x hx
  have hx' := forwardArc_subset_carrier (J := J.rotate (k : ZMod J.n)) hx
  rwa [J.rotate_carrier] at hx'

theorem rotate_edgeSegment_nat {k m : ℕ} (_ : k < J.n) (_ : m + k < J.n) :
    (J.rotate (k : ZMod J.n)).edgeSegment (m : ZMod J.n) =
      J.edgeSegment (m + k : ZMod J.n) := by
  rw [J.rotate_edgeSegment]

 
theorem forwardArc_union_backwardArc {k : ℕ} (hk : k < J.n) :
    forwardArc (J := J) k ∪ backwardArc (J := J) k = J.carrier := by
  apply Set.Subset.antisymm
  · rintro x (hx | hx)
    · exact forwardArc_subset_carrier (J := J) hx
    · exact backwardArc_subset_carrier (J := J) hx
  · intro x hx
    simp only [PolygonalCircle.carrier, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    let m := i.val
    have hm : m < J.n := i.val_lt
    have hcast : (m : ZMod J.n) = i := ZMod.natCast_zmod_val i
    rw [← hcast] at hi
    by_cases hmk : m < k
    · left
      simp only [forwardArc, Set.mem_iUnion]
      exact ⟨⟨m, hmk⟩, hi⟩
    · right
      let l := m - k
      have hl : l < J.n - k := by omega
      simp only [backwardArc, forwardArc, Set.mem_iUnion]
      refine ⟨⟨l, hl⟩, ?_⟩
      change x ∈ (J.rotate (k : ZMod J.n)).edgeSegment (l : ZMod J.n)
      have hlk : l + k = m := Nat.sub_add_cancel (Nat.le_of_not_gt hmk)
      have hedge := rotate_edgeSegment_nat (J := J) hk (by omega : l + k < J.n)
      rw [hedge]
      have hidx : (l : ZMod J.n) + (k : ZMod J.n) = (m : ZMod J.n) := by
        rw [← Nat.cast_add, hlk]
      rw [hidx]
      exact hi

 
theorem endpoints_mem_backwardArc {k : ℕ} (hkpos : 0 < k) (hk2 : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    C.P ∈ backwardArc (J := J) k ∧ C.Q ∈ backwardArc (J := J) k := by
  let R := J.rotate (k : ZMod J.n)
  let CR : R.ProperChord := C.symm.rotate (k : ZMod J.n)
  have hlen : 2 ≤ J.n - k := by omega
  have hRzero : R.vertex 0 = CR.P := by
    change J.vertex ((0 : ZMod J.n) + k) = C.Q
    simpa only [zero_add] using hQ
  have hRlast' : (J.rotate (k : ZMod J.n)).vertex
      ((J.n - k : ℕ) : ZMod J.n) = C.P := by
    change J.vertex (((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n)) = C.P
    have hsum : ((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n) = 0 := by
      calc
        ((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n) =
            ((J.n - k + k : ℕ) : ZMod J.n) := by rw [Nat.cast_add]
        _ = (J.n : ℕ) := by rw [Nat.sub_add_cancel (by omega)]
        _ = 0 := ZMod.natCast_self J.n
    rw [hsum]
    exact hP
  have hRlast : R.vertex ((J.n - k : ℕ) : ZMod R.n) = CR.Q := by
    exact hRlast'
  have hlenlt : J.n - k < R.n := by
    change J.n - k < J.n
    omega
  have hends := CR.endpoints_mem_forwardArc hlen hlenlt hRzero hRlast
  exact ⟨hends.2, hends.1⟩

theorem forwardArc_inter_chord {k : ℕ} (hk2 : 2 ≤ k) (hk : k < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    forwardArc (J := J) k ∩ segment ℝ C.P C.Q = {C.P, C.Q} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxArc, hxChord⟩
    have hxCarrier := forwardArc_subset_carrier (J := J) hxArc
    exact C.segment_inter_carrier ▸ ⟨hxChord, hxCarrier⟩
  · intro x hx
    rcases hx with rfl | rfl
    · exact ⟨(C.endpoints_mem_forwardArc hk2 hk hP hQ).1,
        left_mem_segment ℝ _ _⟩
    · exact ⟨(C.endpoints_mem_forwardArc hk2 hk hP hQ).2,
        right_mem_segment ℝ _ _⟩

theorem backwardArc_inter_chord {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    backwardArc (J := J) k ∩ segment ℝ C.P C.Q = {C.P, C.Q} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxArc, hxChord⟩
    have hxCarrier := backwardArc_subset_carrier (J := J) hxArc
    exact C.segment_inter_carrier ▸ ⟨hxChord, hxCarrier⟩
  · intro x hx
    rcases hx with rfl | rfl
    · exact ⟨(C.endpoints_mem_backwardArc (by omega) hk hP hQ).1,
        left_mem_segment ℝ _ _⟩
    · exact ⟨(C.endpoints_mem_backwardArc (by omega) hk hP hQ).2,
        right_mem_segment ℝ _ _⟩

 
theorem forwardArc_inter_backwardArc {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    forwardArc (J := J) k ∩ backwardArc (J := J) k = {C.P, C.Q} := by
  let : Fact (1 < J.n) := ⟨by omega⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hxF, hxB⟩
    simp only [forwardArc, Set.mem_iUnion] at hxF
    simp only [backwardArc, forwardArc, Set.mem_iUnion] at hxB
    obtain ⟨m, hm⟩ := hxF
    obtain ⟨l, hl⟩ := hxB
    let a := m.val
    let b := l.val + k
    have ha : a < k := m.isLt
    have hb0 : k ≤ b := by dsimp [b]; omega
    have hbn : b < J.n := by dsimp [b]; omega
    have hm' : x ∈ J.edgeSegment (a : ZMod J.n) := by
      simpa [a] using hm
    have hrot := rotate_edgeSegment_nat (J := J) (k := k) (m := l.val)
      (by omega) (by omega)
    have hlOld : x ∈ J.edgeSegment (b : ZMod J.n) := by
      have hl' : x ∈ (J.rotate (k : ZMod J.n)).edgeSegment (l.val : ZMod J.n) := by
        exact hl
      rw [hrot] at hl'
      have hidx : (l.val : ZMod J.n) + (k : ZMod J.n) = (b : ZMod J.n) := by
        dsimp [b]
        rw [Nat.cast_add]
      rwa [hidx] at hl'
    have hab : (a : ZMod J.n) ≠ (b : ZMod J.n) := by
      intro heq
      have := natCast_eq_natCast_of_lt (by omega : a < J.n) hbn heq
      omega
    have hxEnds := J.edgeSegment_inter_subset_endpoints hab ⟨hm', hlOld⟩
    rcases hxEnds with hxa | hxa
    · have hvertexB : J.vertex (a : ZMod J.n) ∈ J.edgeSegment (b : ZMod J.n) := by
        rwa [hxa] at hlOld
      rcases (J.vertex_mem_edgeSegment_iff (a : ZMod J.n)
        (b : ZMod J.n)).mp hvertexB with heq | hsucc
      · exact (hab heq).elim
      · have hv := congrArg ZMod.val hsucc
        rw [ZMod.val_natCast_of_lt (by omega : a < J.n), ZMod.val_add,
          ZMod.val_natCast_of_lt hbn, ZMod.val_one] at hv
        by_cases hblt : b + 1 < J.n
        · rw [Nat.mod_eq_of_lt hblt] at hv
          omega
        · have hblast : b + 1 = J.n := by omega
          rw [hblast, Nat.mod_self] at hv
          have ha0 : a = 0 := by omega
          left
          calc
            x = J.vertex (a : ZMod J.n) := hxa
            _ = J.vertex (0 : ZMod J.n) := by rw [ha0]; simp only [Nat.cast_zero]
            _ = C.P := hP
    · have ha1 : a + 1 < J.n := by omega
      rw [Set.mem_singleton_iff] at hxa
      have hcast : (a : ZMod J.n) + 1 = (a + 1 : ℕ) := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast] at hxa
      have hvertexB : J.vertex ((a + 1 : ℕ) : ZMod J.n) ∈
          J.edgeSegment (b : ZMod J.n) := by
        rwa [hxa] at hlOld
      rcases (J.vertex_mem_edgeSegment_iff ((a + 1 : ℕ) : ZMod J.n)
        (b : ZMod J.n)).mp hvertexB with heq | hsucc
      · have habNat := natCast_eq_natCast_of_lt ha1 hbn heq
        have haLast : a + 1 = k := by omega
        right
        calc
          x = J.vertex ((a + 1 : ℕ) : ZMod J.n) := hxa
          _ = J.vertex (k : ZMod J.n) := by rw [haLast]
          _ = C.Q := hQ
      · have hv := congrArg ZMod.val hsucc
        rw [ZMod.val_natCast_of_lt ha1, ZMod.val_add,
          ZMod.val_natCast_of_lt hbn, ZMod.val_one] at hv
        by_cases hblt : b + 1 < J.n
        · rw [Nat.mod_eq_of_lt hblt] at hv
          omega
        · have hblast : b + 1 = J.n := by omega
          rw [hblast, Nat.mod_self] at hv
          omega
  · intro x hx
    rcases hx with rfl | rfl
    · exact ⟨(C.endpoints_mem_forwardArc hk2 (by omega) hP hQ).1,
        (C.endpoints_mem_backwardArc (by omega) hk hP hQ).1⟩
    · exact ⟨(C.endpoints_mem_forwardArc hk2 (by omega) hP hQ).2,
        (C.endpoints_mem_backwardArc (by omega) hk hP hQ).2⟩

 
def backwardCutCircle {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    PolygonalCircle := by
  let R := J.rotate (k : ZMod J.n)
  let CR : R.ProperChord := C.symm.rotate (k : ZMod J.n)
  have hlen : 2 ≤ J.n - k := by omega
  have hcut : J.n - k + 1 < R.n := by
    change J.n - k + 1 < J.n
    omega
  have hRzero : R.vertex 0 = CR.P := by
    change J.vertex ((0 : ZMod J.n) + k) = C.Q
    simpa only [zero_add] using hQ
  have hRlast : R.vertex ((J.n - k : ℕ) : ZMod R.n) = CR.Q := by
    change J.vertex (((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n)) = C.P
    have hsum : ((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n) = 0 := by
      calc
        ((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n) =
            ((J.n - k + k : ℕ) : ZMod J.n) := by rw [Nat.cast_add]
        _ = (J.n : ℕ) := by rw [Nat.sub_add_cancel (by omega)]
        _ = 0 := ZMod.natCast_self J.n
    rw [hsum]
    exact hP
  exact CR.forwardCutCircle hlen hcut hRzero hRlast

theorem backwardCutCircle_carrier {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    (C.backwardCutCircle hk2 hk hP hQ).carrier =
      backwardArc (J := J) k ∪ segment ℝ C.P C.Q := by
  classical
  unfold backwardCutCircle
  dsimp only
  rw [PolygonalCircle.ProperChord.forwardCutCircle_carrier]
  simp only [backwardArc, ProperChord.symm, ProperChord.rotate]

theorem backwardArc_interior_nonempty {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < J.n)
    (hP : J.vertex 0 = C.P) (hQ : J.vertex (k : ZMod J.n) = C.Q) :
    (backwardArc (J := J) k \ {C.P, C.Q}).Nonempty := by
  let R := J.rotate (k : ZMod J.n)
  let CR : R.ProperChord := C.symm.rotate (k : ZMod J.n)
  have hlen : 2 ≤ J.n - k := by omega
  have hRzero : R.vertex 0 = CR.P := by
    change J.vertex ((0 : ZMod J.n) + k) = C.Q
    simpa only [zero_add] using hQ
  have hRlast : R.vertex ((J.n - k : ℕ) : ZMod R.n) = CR.Q := by
    change J.vertex (((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n)) = C.P
    have hsum : ((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n) = 0 := by
      calc
        ((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n) =
            ((J.n - k + k : ℕ) : ZMod J.n) := by rw [Nat.cast_add]
        _ = (J.n : ℕ) := by rw [Nat.sub_add_cancel (by omega)]
        _ = 0 := ZMod.natCast_self J.n
    rw [hsum]
    exact hP
  have hnonempty := CR.forwardArc_interior_nonempty hlen (by
    change J.n - k < J.n
    omega) hRzero hRlast
  have hCRP : CR.P = C.Q := rfl
  have hCRQ : CR.Q = C.P := rfl
  rw [hCRP, hCRQ] at hnonempty
  simpa only [backwardArc, Set.pair_comm] using hnonempty

end ProperChord

 
def SegmentCrossed (v w P : Plane) : Prop :=
  (v 1 ≤ P 1 ∧ P 1 < w 1 ∨ w 1 ≤ P 1 ∧ P 1 < v 1) ∧
    crossingX v w (P 1) < P 0

theorem edgeCrossed_iff_segmentCrossed (J : PolygonalCircle) (i : ZMod J.n) (P : Plane) :
    J.EdgeCrossed i P ↔ SegmentCrossed (J.vertex i) (J.vertex (i + 1)) P :=
  Iff.rfl

theorem crossingX_comm {v w : Plane} {y : ℝ} (h : v 1 ≠ w 1) :
    crossingX v w y = crossingX w v y := by
  unfold crossingX
  field_simp
  ring

theorem segmentCrossed_comm (v w P : Plane) :
    SegmentCrossed v w P ↔ SegmentCrossed w v P := by
  by_cases hheight : v 1 = w 1
  · unfold SegmentCrossed
    rw [hheight]
    constructor <;> rintro ⟨hband, -⟩ <;>
      rcases hband with hband | hband <;>
      exact (not_lt_of_ge hband.1 hband.2).elim
  · unfold SegmentCrossed
    rw [crossingX_comm hheight]
    tauto

open scoped Classical in
 
noncomputable def crossingCount (J : PolygonalCircle) (P : Plane) : ℕ :=
  ∑ m ∈ Finset.range J.n, if J.EdgeCrossed (m : ZMod J.n) P then 1 else 0

theorem index_eq_crossingCount_mod (J : PolygonalCircle) (P : Plane) :
    J.index P = J.crossingCount P % 2 := by
  classical
  unfold index crossingCount
  rw [Finset.card_filter]
  simp only [Finset.sum_const_zero, Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  congr 2
  apply Finset.card_bij (fun z _ => z.val)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨z.val_lt, by rwa [ZMod.natCast_zmod_val z]⟩
  · intro z _ w _ h
    exact ZMod.val_injective J.n h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨(m : ZMod J.n), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [ZMod.val_natCast_of_lt hm.1] using hm.2
    · exact ZMod.val_natCast_of_lt hm.1

theorem rotate_edgeCrossed_iff (J : PolygonalCircle) (a i : ZMod J.n) (P : Plane) :
    (J.rotate a).EdgeCrossed i P ↔ J.EdgeCrossed (i + a) P := by
  change SegmentCrossed (J.vertex (i + a)) (J.vertex ((i + 1) + a)) P ↔
    SegmentCrossed (J.vertex (i + a)) (J.vertex (i + a + 1)) P
  rw [add_right_comm i (1 : ZMod J.n) a]

namespace ProperChord

variable {J : PolygonalCircle} (C : J.ProperChord)

theorem forwardCutCircle_edgeCrossed_of_lt {k m : ℕ} (hk2 : 2 ≤ k)
    (hk : k + 1 < J.n) (hP : J.vertex 0 = C.P)
    (hQ : J.vertex (k : ZMod J.n) = C.Q) (hm : m < k) (P : Plane) :
    (C.forwardCutCircle hk2 hk hP hQ).EdgeCrossed (m : ZMod (k + 1)) P ↔
      J.EdgeCrossed (m : ZMod J.n) P := by
  erw [edgeCrossed_iff_segmentCrossed, edgeCrossed_iff_segmentCrossed]
  change SegmentCrossed (forwardCutVertex (J := J) k (m : ZMod (k + 1)))
      (forwardCutVertex (J := J) k ((m : ZMod (k + 1)) + 1)) P ↔
    SegmentCrossed (J.vertex (m : ZMod J.n)) (J.vertex ((m : ZMod J.n) + 1)) P
  rw [forwardCutVertex_natCast (J := J) (by omega)]
  have hsucc : (m : ZMod (k + 1)) + 1 = (m + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [hsucc, forwardCutVertex_natCast (J := J) (by omega)]
  rw [Nat.cast_add, Nat.cast_one]

theorem forwardCutCircle_edgeCrossed_last {k : ℕ} (hk2 : 2 ≤ k)
    (hk : k + 1 < J.n) (hP : J.vertex 0 = C.P)
    (hQ : J.vertex (k : ZMod J.n) = C.Q) (P : Plane) :
    (C.forwardCutCircle hk2 hk hP hQ).EdgeCrossed (k : ZMod (k + 1)) P ↔
      SegmentCrossed C.P C.Q P := by
  erw [edgeCrossed_iff_segmentCrossed]
  change SegmentCrossed (forwardCutVertex (J := J) k (k : ZMod (k + 1)))
      (forwardCutVertex (J := J) k ((k : ZMod (k + 1)) + 1)) P ↔
    SegmentCrossed C.P C.Q P
  rw [forwardCutVertex_natCast (J := J) (by omega), hQ]
  have hwrap : (k : ZMod (k + 1)) + 1 = 0 := by
    calc
      (k : ZMod (k + 1)) + 1 = ((k + 1 : ℕ) : ZMod (k + 1)) := by
        rw [Nat.cast_add, Nat.cast_one]
      _ = 0 := ZMod.natCast_self (k + 1)
  have hnext : forwardCutVertex (J := J) k ((k : ZMod (k + 1)) + 1) = C.P := by
    rw [hwrap]
    unfold forwardCutVertex
    rw [ZMod.val_zero]
    simpa only [Nat.cast_zero] using hP
  have hnextEq : SegmentCrossed C.Q
      (forwardCutVertex (J := J) k ((k : ZMod (k + 1)) + 1)) P =
        SegmentCrossed C.Q C.P P :=
    congrArg (fun q => SegmentCrossed C.Q q P) hnext
  constructor
  · intro h
    have h' : SegmentCrossed C.Q
        (forwardCutVertex (J := J) k ((k : ZMod (k + 1)) + 1)) P := h
    exact (segmentCrossed_comm C.Q C.P P).mp (hnextEq.mp h')
  · intro h
    have h' := (segmentCrossed_comm C.Q C.P P).mpr h
    have h'' : SegmentCrossed C.Q
        (forwardCutVertex (J := J) k ((k : ZMod (k + 1)) + 1)) P :=
      hnextEq.mpr h'
    exact h''

open scoped Classical in
theorem crossingCount_forwardCutCircle {k : ℕ} (hk2 : 2 ≤ k)
    (hk : k + 1 < J.n) (hP : J.vertex 0 = C.P)
    (hQ : J.vertex (k : ZMod J.n) = C.Q) (P : Plane) :
    (C.forwardCutCircle hk2 hk hP hQ).crossingCount P =
      (∑ m ∈ Finset.range k, if J.EdgeCrossed (m : ZMod J.n) P then 1 else 0) +
        if SegmentCrossed C.P C.Q P then 1 else 0 := by
  unfold crossingCount
  change (∑ m ∈ Finset.range (k + 1),
    if (C.forwardCutCircle hk2 hk hP hQ).EdgeCrossed (m : ZMod (k + 1)) P
      then 1 else 0) = _
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    have hmlt := Finset.mem_range.mp hm
    rw [C.forwardCutCircle_edgeCrossed_of_lt hk2 hk hP hQ hmlt]
  · rw [C.forwardCutCircle_edgeCrossed_last hk2 hk hP hQ]

open scoped Classical in
theorem crossingCount_backwardCutCircle {k : ℕ} (hk2 : 2 ≤ k)
    (hk : k + 1 < J.n) (hP : J.vertex 0 = C.P)
    (hQ : J.vertex (k : ZMod J.n) = C.Q) (P : Plane) :
    (C.backwardCutCircle hk2 hk hP hQ).crossingCount P =
      (∑ m ∈ Finset.range (J.n - k),
        if J.EdgeCrossed ((m + k : ℕ) : ZMod J.n) P then 1 else 0) +
          if SegmentCrossed C.P C.Q P then 1 else 0 := by
  let R := J.rotate (k : ZMod J.n)
  let CR : R.ProperChord := C.symm.rotate (k : ZMod J.n)
  have hlen : 2 ≤ J.n - k := by omega
  have hcut : J.n - k + 1 < R.n := by
    change J.n - k + 1 < J.n
    omega
  have hRzero : R.vertex 0 = CR.P := by
    change J.vertex ((0 : ZMod J.n) + k) = C.Q
    simpa only [zero_add] using hQ
  have hRlast : R.vertex ((J.n - k : ℕ) : ZMod R.n) = CR.Q := by
    change J.vertex (((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n)) = C.P
    have hsum : ((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n) = 0 := by
      calc
        ((J.n - k : ℕ) : ZMod J.n) + (k : ZMod J.n) =
            ((J.n - k + k : ℕ) : ZMod J.n) := by rw [Nat.cast_add]
        _ = (J.n : ℕ) := by rw [Nat.sub_add_cancel (by omega)]
        _ = 0 := ZMod.natCast_self J.n
    rw [hsum]
    exact hP
  have hcount := CR.crossingCount_forwardCutCircle hlen hcut hRzero hRlast P
  change (CR.forwardCutCircle hlen hcut hRzero hRlast).crossingCount P = _
  rw [hcount]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    have hmlt := Finset.mem_range.mp hm
    have hrotate := J.rotate_edgeCrossed_iff (k : ZMod J.n)
      (m : ZMod J.n) P
    have hidx : (m : ZMod J.n) + (k : ZMod J.n) = (m + k : ℕ) := by
      rw [Nat.cast_add]
    rw [hidx] at hrotate
    have hrotate' : R.EdgeCrossed (m : ZMod R.n) P ↔
        J.EdgeCrossed ((m + k : ℕ) : ZMod J.n) P := hrotate
    exact if_congr hrotate' rfl rfl
  · have hcomm := segmentCrossed_comm C.Q C.P P
    change (if SegmentCrossed C.Q C.P P then 1 else 0) = _
    exact if_congr hcomm rfl rfl

theorem index_parity_cutCircles {k : ℕ} (hk2 : 2 ≤ k)
    (hk : k + 1 < J.n) (hP : J.vertex 0 = C.P)
    (hQ : J.vertex (k : ZMod J.n) = C.Q) (P : Plane) :
    J.index P = ((C.forwardCutCircle hk2 hk hP hQ).index P +
      (C.backwardCutCircle hk2 hk hP hQ).index P) % 2 := by
  classical
  let A := ∑ m ∈ Finset.range k,
    if J.EdgeCrossed (m : ZMod J.n) P then 1 else 0
  let B := ∑ m ∈ Finset.range (J.n - k),
    if J.EdgeCrossed ((m + k : ℕ) : ZMod J.n) P then 1 else 0
  let e := if SegmentCrossed C.P C.Q P then 1 else 0
  have hcountJ : J.crossingCount P = A + B := by
    unfold crossingCount A B
    have hkn : k + (J.n - k) = J.n := Nat.add_sub_of_le (by omega)
    calc
      (∑ m ∈ Finset.range J.n,
          if J.EdgeCrossed (m : ZMod J.n) P then 1 else 0) =
          ∑ m ∈ Finset.range (k + (J.n - k)),
            if J.EdgeCrossed (m : ZMod J.n) P then 1 else 0 := by rw [hkn]
      _ = (∑ m ∈ Finset.range k,
          if J.EdgeCrossed (m : ZMod J.n) P then 1 else 0) +
          ∑ m ∈ Finset.range (J.n - k),
            if J.EdgeCrossed ((k + m : ℕ) : ZMod J.n) P then 1 else 0 := by
              exact Finset.sum_range_add _ _ _
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro m hm
        rw [Nat.add_comm]
  have hcountF := C.crossingCount_forwardCutCircle hk2 hk hP hQ P
  have hcountB := C.crossingCount_backwardCutCircle hk2 hk hP hQ P
  rw [J.index_eq_crossingCount_mod,
    (C.forwardCutCircle hk2 hk hP hQ).index_eq_crossingCount_mod,
    (C.backwardCutCircle hk2 hk hP hQ).index_eq_crossingCount_mod,
    hcountJ, hcountF, hcountB]
  change (A + B) % 2 = ((A + e) % 2 + (B + e) % 2) % 2
  dsimp [e]
  by_cases hcross : SegmentCrossed C.P C.Q P <;> simp [hcross] ; omega

end ProperChord

end PolygonalCircle



structure PolygonalTheta where
   
  P : Plane
   
  Q : Plane
   
  B1 : Set Plane
   
  B2 : Set Plane
   
  B3 : Set Plane
   
  J12 : PolygonalCircle
   
  J13 : PolygonalCircle
   
  J23 : PolygonalCircle
  P_mem_B1 : P ∈ B1
  Q_mem_B1 : Q ∈ B1
  P_mem_B2 : P ∈ B2
  Q_mem_B2 : Q ∈ B2
  P_mem_B3 : P ∈ B3
  Q_mem_B3 : Q ∈ B3
  B1_inter_B2 : B1 ∩ B2 = {P, Q}
  B1_inter_B3 : B1 ∩ B3 = {P, Q}
  B2_inter_B3 : B2 ∩ B3 = {P, Q}
  carrier12 : J12.carrier = B1 ∪ B2
  carrier13 : J13.carrier = B1 ∪ B3
  carrier23 : J23.carrier = B2 ∪ B3
  chord_subset : B3 ⊆ {P, Q} ∪ J12.interiorRegion
  B1_interior_nonempty : (B1 \ {P, Q}).Nonempty
  B2_interior_nonempty : (B2 \ {P, Q}).Nonempty
  chord_interior_nonempty : (B3 \ {P, Q}).Nonempty
  index_parity : ∀ x, x ∉ J12.carrier → x ∉ J13.carrier → x ∉ J23.carrier →
    J12.index x = (J13.index x + J23.index x) % 2

namespace PolygonalCircle.ProperChord

variable {J : PolygonalCircle} (C : J.ProperChord)



theorem exists_polygonalTheta :
    ∃ G : PolygonalTheta,
      G.J12.carrier = J.carrier ∧ G.P = C.P ∧ G.Q = C.Q ∧ G.B3 = segment ℝ C.P C.Q := by
  obtain ⟨J', k, hk2, hk, hcarrier, hP, hQ, C', hC'P, hC'Q⟩ :=
    C.exists_vertex_normalization
  have hP' : J'.vertex 0 = C'.P := hP.trans hC'P.symm
  have hQ' : J'.vertex (k : ZMod J'.n) = C'.Q := hQ.trans hC'Q.symm
  let J13 := C'.forwardCutCircle hk2 hk hP' hQ'
  let J23 := C'.backwardCutCircle hk2 hk hP' hQ'
  let B1 := forwardArc (J := J') k
  let B2 := backwardArc (J := J') k
  let B3 := segment ℝ C'.P C'.Q
  let G : PolygonalTheta :=
    { P := C'.P
      Q := C'.Q
      B1 := B1
      B2 := B2
      B3 := B3
      J12 := J'
      J13 := J13
      J23 := J23
      P_mem_B1 := (C'.endpoints_mem_forwardArc hk2 (by omega) hP' hQ').1
      Q_mem_B1 := (C'.endpoints_mem_forwardArc hk2 (by omega) hP' hQ').2
      P_mem_B2 := (C'.endpoints_mem_backwardArc (by omega) hk hP' hQ').1
      Q_mem_B2 := (C'.endpoints_mem_backwardArc (by omega) hk hP' hQ').2
      P_mem_B3 := left_mem_segment ℝ _ _
      Q_mem_B3 := right_mem_segment ℝ _ _
      B1_inter_B2 := C'.forwardArc_inter_backwardArc hk2 hk hP' hQ'
      B1_inter_B3 := C'.forwardArc_inter_chord hk2 (by omega) hP' hQ'
      B2_inter_B3 := C'.backwardArc_inter_chord hk2 hk hP' hQ'
      carrier12 := by
        dsimp [B1, B2]
        exact (forwardArc_union_backwardArc (J := J') (by omega)).symm
      carrier13 := by
        dsimp [J13, B1, B3]
        rw [C'.forwardCutCircle_carrier hk2 hk hP' hQ', segment_symm]
      carrier23 := by
        dsimp [J23, B2, B3]
        exact C'.backwardCutCircle_carrier hk2 hk hP' hQ'
      chord_subset := by
        intro x hx
        by_cases hxEnds : x ∈ ({C'.P, C'.Q} : Set Plane)
        · exact Or.inl hxEnds
        · exact Or.inr (C'.interior_subset ⟨hx, hxEnds⟩)
      B1_interior_nonempty := C'.forwardArc_interior_nonempty hk2 (by omega) hP' hQ'
      B2_interior_nonempty := C'.backwardArc_interior_nonempty hk2 hk hP' hQ'
      chord_interior_nonempty := C'.interior_nonempty
      index_parity := by
        intro x _ _ _
        exact C'.index_parity_cutCircles hk2 hk hP' hQ' x }
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · exact hcarrier
  · exact hC'P
  · exact hC'Q
  · dsimp [G, B3]
    rw [hC'P, hC'Q]

end PolygonalCircle.ProperChord


structure PolygonalTheta.MeshCrosscut (G : PolygonalTheta) (M : TriangleMesh) where
  support_eq : M.toPlaneComplex.support = G.J12.closedRegion
   
  chordEdge : Finset M.Vertex
  chordEdge_mem : chordEdge ∈ M.edges
  chordVertices : M.position '' (chordEdge : Set M.Vertex) = {G.P, G.Q}
  chordCarrier : convexHull ℝ (M.position '' (chordEdge : Set M.Vertex)) = G.B3

namespace PolygonalTheta

variable (G : PolygonalTheta)

theorem endpoints_subset_carrier12 : ({G.P, G.Q} : Set Plane) ⊆ G.J12.carrier := by
  rw [G.carrier12]
  intro x hx
  rcases hx with (rfl | rfl) <;> simp [G.P_mem_B1, G.Q_mem_B1]

theorem exterior12_disjoint_B3 : Disjoint G.J12.exteriorRegion G.B3 := by
  rw [Set.disjoint_left]
  intro x hxExterior hxB3
  rcases G.chord_subset hxB3 with hxEndpoint | hxInterior
  · have hxCarrier := G.endpoints_subset_carrier12 hxEndpoint
    have hxCompl : x ∈ G.J12.carrierᶜ := by
      rw [← G.J12.interior_union_exterior]
      exact Or.inr hxExterior
    exact hxCompl hxCarrier
  · exact Set.disjoint_left.mp G.J12.disjoint_interior_exterior hxInterior hxExterior

theorem exterior12_subset_exterior13 :
    G.J12.exteriorRegion ⊆ G.J13.exteriorRegion := by
  have hsubsetCompl : G.J12.exteriorRegion ⊆ G.J13.carrierᶜ := by
    intro x hx
    rw [G.carrier13]
    intro hxCarrier
    rcases hxCarrier with hxB1 | hxB3
    · have hxJ12 : x ∈ G.J12.carrier := by rw [G.carrier12]; exact Or.inl hxB1
      have hxCompl : x ∈ G.J12.carrierᶜ := by
        rw [← G.J12.interior_union_exterior]
        exact Or.inr hx
      exact hxCompl hxJ12
    · exact Set.disjoint_left.mp G.exterior12_disjoint_B3 hx hxB3
  have hsubsetUnion : G.J12.exteriorRegion ⊆
      G.J13.interiorRegion ∪ G.J13.exteriorRegion := by
    rw [G.J13.interior_union_exterior]
    exact hsubsetCompl
  by_contra hnot
  have hwitness : ∃ x ∈ G.J12.exteriorRegion, x ∈ G.J13.interiorRegion := by
    obtain ⟨x, hx12, hxNot13⟩ := Set.not_subset.mp hnot
    rcases hsubsetUnion hx12 with hx13 | hx13
    · exact ⟨x, hx12, hx13⟩
    · exact (hxNot13 hx13).elim
  have hallInterior : G.J12.exteriorRegion ⊆ G.J13.interiorRegion :=
    G.J12.isConnected_exteriorRegion.isPreconnected.subset_left_of_subset_union
      G.J13.isOpen_interiorRegion G.J13.isOpen_exteriorRegion
      G.J13.disjoint_interior_exterior hsubsetUnion hwitness
  exact G.J12.not_isBounded_exteriorRegion
    (G.J13.isBounded_interiorRegion.subset hallInterior)

theorem B2_diff_endpoints_subset_exterior13 :
    G.B2 \ {G.P, G.Q} ⊆ G.J13.exteriorRegion := by
  intro x hx
  have hxFrontier12 : x ∈ frontier G.J12.exteriorRegion := by
    rw [G.J12.frontier_exteriorRegion, G.carrier12]
    exact Or.inr hx.1
  have hxClosure12 : x ∈ closure G.J12.exteriorRegion := frontier_subset_closure hxFrontier12
  have hxClosure13 : x ∈ closure G.J13.exteriorRegion :=
    closure_mono G.exterior12_subset_exterior13 hxClosure12
  have hxNotCarrier13 : x ∉ G.J13.carrier := by
    rw [G.carrier13]
    rintro (hxB1 | hxB3)
    · have : x ∈ G.B1 ∩ G.B2 := ⟨hxB1, hx.1⟩
      rw [G.B1_inter_B2] at this
      exact hx.2 this
    · have : x ∈ G.B2 ∩ G.B3 := ⟨hx.1, hxB3⟩
      rw [G.B2_inter_B3] at this
      exact hx.2 this
  rw [closure_eq_self_union_frontier, G.J13.frontier_exteriorRegion] at hxClosure13
  exact hxClosure13.resolve_right hxNotCarrier13

theorem interior13_subset_interior12 :
    G.J13.interiorRegion ⊆ G.J12.interiorRegion := by
  have hsubsetCompl : G.J13.interiorRegion ⊆ G.J12.carrierᶜ := by
    intro x hx13
    rw [G.carrier12]
    rintro (hxB1 | hxB2)
    · have hxCarrier13 : x ∈ G.J13.carrier := by rw [G.carrier13]; exact Or.inl hxB1
      have hxCompl13 : x ∈ G.J13.carrierᶜ := by
        rw [← G.J13.interior_union_exterior]
        exact Or.inl hx13
      exact hxCompl13 hxCarrier13
    · by_cases hxEndpoint : x ∈ ({G.P, G.Q} : Set Plane)
      · have hxB1 : x ∈ G.B1 := by
          rcases hxEndpoint with (rfl | rfl)
          · exact G.P_mem_B1
          · exact G.Q_mem_B1
        have hxCarrier13 : x ∈ G.J13.carrier := by rw [G.carrier13]; exact Or.inl hxB1
        have hxCompl13 : x ∈ G.J13.carrierᶜ := by
          rw [← G.J13.interior_union_exterior]
          exact Or.inl hx13
        exact hxCompl13 hxCarrier13
      · have hxExterior13 := G.B2_diff_endpoints_subset_exterior13 ⟨hxB2, hxEndpoint⟩
        exact Set.disjoint_left.mp G.J13.disjoint_interior_exterior hx13 hxExterior13
  have hsubsetUnion : G.J13.interiorRegion ⊆
      G.J12.interiorRegion ∪ G.J12.exteriorRegion := by
    rw [G.J12.interior_union_exterior]
    exact hsubsetCompl
  obtain ⟨y, hyB3, hyEndpoint⟩ := G.chord_interior_nonempty
  have hyInside12 : y ∈ G.J12.interiorRegion :=
    (G.chord_subset hyB3).resolve_left hyEndpoint
  have hyFrontier13 : y ∈ frontier G.J13.interiorRegion := by
    rw [G.J13.frontier_interiorRegion, G.carrier13]
    exact Or.inr hyB3
  have hyClosure : y ∈ closure
      (G.J12.interiorRegion ∩ G.J13.interiorRegion) :=
    G.J12.isOpen_interiorRegion.inter_closure
      ⟨hyInside12, frontier_subset_closure hyFrontier13⟩
  obtain ⟨z, hz12, hz13⟩ := Set.Nonempty.of_closure ⟨y, hyClosure⟩
  exact G.J13.isConnected_interiorRegion.isPreconnected.subset_left_of_subset_union
    G.J12.isOpen_interiorRegion G.J12.isOpen_exteriorRegion
    G.J12.disjoint_interior_exterior hsubsetUnion ⟨z, hz13, hz12⟩

 
def swap12 : PolygonalTheta where
  P := G.P
  Q := G.Q
  B1 := G.B2
  B2 := G.B1
  B3 := G.B3
  J12 := G.J12
  J13 := G.J23
  J23 := G.J13
  P_mem_B1 := G.P_mem_B2
  Q_mem_B1 := G.Q_mem_B2
  P_mem_B2 := G.P_mem_B1
  Q_mem_B2 := G.Q_mem_B1
  P_mem_B3 := G.P_mem_B3
  Q_mem_B3 := G.Q_mem_B3
  B1_inter_B2 := by rw [Set.inter_comm, G.B1_inter_B2]
  B1_inter_B3 := G.B2_inter_B3
  B2_inter_B3 := G.B1_inter_B3
  carrier12 := by rw [G.carrier12, Set.union_comm]
  carrier13 := G.carrier23
  carrier23 := G.carrier13
  chord_subset := G.chord_subset
  B1_interior_nonempty := G.B2_interior_nonempty
  B2_interior_nonempty := G.B1_interior_nonempty
  chord_interior_nonempty := G.chord_interior_nonempty
  index_parity := by
    intro x hx12 hx23 hx13
    rw [Nat.add_comm]
    exact G.index_parity x hx12 hx13 hx23


theorem B1_diff_endpoints_subset_exterior23 :
    G.B1 \ {G.P, G.Q} ⊆ G.J23.exteriorRegion :=
  (G.swap12).B2_diff_endpoints_subset_exterior13

theorem interior23_subset_interior12 :
    G.J23.interiorRegion ⊆ G.J12.interiorRegion :=
  (G.swap12).interior13_subset_interior12

 
theorem interior13_subset_exterior23 :
    G.J13.interiorRegion ⊆ G.J23.exteriorRegion := by
  have hsubsetCompl : G.J13.interiorRegion ⊆ G.J23.carrierᶜ := by
    intro x hx13
    rw [G.carrier23]
    rintro (hxB2 | hxB3)
    · by_cases hxEndpoint : x ∈ ({G.P, G.Q} : Set Plane)
      · have hxB1 : x ∈ G.B1 := by
          rcases hxEndpoint with (rfl | rfl)
          · exact G.P_mem_B1
          · exact G.Q_mem_B1
        have hxCarrier13 : x ∈ G.J13.carrier := by rw [G.carrier13]; exact Or.inl hxB1
        have hxCompl13 : x ∈ G.J13.carrierᶜ := by
          rw [← G.J13.interior_union_exterior]
          exact Or.inl hx13
        exact hxCompl13 hxCarrier13
      · have hxExterior13 := G.B2_diff_endpoints_subset_exterior13 ⟨hxB2, hxEndpoint⟩
        exact Set.disjoint_left.mp G.J13.disjoint_interior_exterior hx13 hxExterior13
    · have hxCarrier13 : x ∈ G.J13.carrier := by rw [G.carrier13]; exact Or.inr hxB3
      have hxCompl13 : x ∈ G.J13.carrierᶜ := by
        rw [← G.J13.interior_union_exterior]
        exact Or.inl hx13
      exact hxCompl13 hxCarrier13
  have hsubsetUnion : G.J13.interiorRegion ⊆
      G.J23.interiorRegion ∪ G.J23.exteriorRegion := by
    rw [G.J23.interior_union_exterior]
    exact hsubsetCompl
  obtain ⟨y, hyB1, hyEndpoint⟩ := G.B1_interior_nonempty
  have hyExterior23 := G.B1_diff_endpoints_subset_exterior23 ⟨hyB1, hyEndpoint⟩
  have hyFrontier13 : y ∈ frontier G.J13.interiorRegion := by
    rw [G.J13.frontier_interiorRegion, G.carrier13]
    exact Or.inl hyB1
  have hyClosure : y ∈ closure
      (G.J23.exteriorRegion ∩ G.J13.interiorRegion) :=
    G.J23.isOpen_exteriorRegion.inter_closure
      ⟨hyExterior23, frontier_subset_closure hyFrontier13⟩
  obtain ⟨z, hz23, hz13⟩ := Set.Nonempty.of_closure ⟨y, hyClosure⟩
  exact G.J13.isConnected_interiorRegion.isPreconnected.subset_right_of_subset_union
    G.J23.isOpen_interiorRegion G.J23.isOpen_exteriorRegion
    G.J23.disjoint_interior_exterior hsubsetUnion ⟨z, hz13, hz23⟩

theorem interior23_subset_exterior13 :
    G.J23.interiorRegion ⊆ G.J13.exteriorRegion :=
  (G.swap12).interior13_subset_exterior23

 
theorem disjoint_interior13_interior23 :
    Disjoint G.J13.interiorRegion G.J23.interiorRegion := by
  have hsubsetCompl : G.J13.interiorRegion ⊆ G.J23.carrierᶜ := by
    intro x hx13
    rw [G.carrier23]
    rintro (hxB2 | hxB3)
    · by_cases hxEndpoint : x ∈ ({G.P, G.Q} : Set Plane)
      · have hxB1 : x ∈ G.B1 := by
          rcases hxEndpoint with (rfl | rfl)
          · exact G.P_mem_B1
          · exact G.Q_mem_B1
        have hxCarrier13 : x ∈ G.J13.carrier := by rw [G.carrier13]; exact Or.inl hxB1
        have hxCompl13 : x ∈ G.J13.carrierᶜ := by
          rw [← G.J13.interior_union_exterior]
          exact Or.inl hx13
        exact hxCompl13 hxCarrier13
      · have hxExterior13 := G.B2_diff_endpoints_subset_exterior13 ⟨hxB2, hxEndpoint⟩
        exact Set.disjoint_left.mp G.J13.disjoint_interior_exterior hx13 hxExterior13
    · have hxCarrier13 : x ∈ G.J13.carrier := by rw [G.carrier13]; exact Or.inr hxB3
      have hxCompl13 : x ∈ G.J13.carrierᶜ := by
        rw [← G.J13.interior_union_exterior]
        exact Or.inl hx13
      exact hxCompl13 hxCarrier13
  have hsubsetUnion : G.J13.interiorRegion ⊆
      G.J23.interiorRegion ∪ G.J23.exteriorRegion := by
    rw [G.J23.interior_union_exterior]
    exact hsubsetCompl
  obtain ⟨y, hyB1, hyEndpoint⟩ := G.B1_interior_nonempty
  have hyExterior23 := G.B1_diff_endpoints_subset_exterior23 ⟨hyB1, hyEndpoint⟩
  have hyFrontier13 : y ∈ frontier G.J13.interiorRegion := by
    rw [G.J13.frontier_interiorRegion, G.carrier13]
    exact Or.inl hyB1
  have hyClosure : y ∈ closure
      (G.J23.exteriorRegion ∩ G.J13.interiorRegion) :=
    G.J23.isOpen_exteriorRegion.inter_closure
      ⟨hyExterior23, frontier_subset_closure hyFrontier13⟩
  obtain ⟨z, hz23, hz13⟩ := Set.Nonempty.of_closure ⟨y, hyClosure⟩
  have hallExterior : G.J13.interiorRegion ⊆ G.J23.exteriorRegion :=
    G.J13.isConnected_interiorRegion.isPreconnected.subset_right_of_subset_union
      G.J23.isOpen_interiorRegion G.J23.isOpen_exteriorRegion
      G.J23.disjoint_interior_exterior hsubsetUnion ⟨z, hz13, hz23⟩
  exact Set.disjoint_left.mpr fun x hx13 hx23 =>
    Set.disjoint_left.mp G.J23.disjoint_interior_exterior hx23 (hallExterior hx13)

 
theorem closedRegion13_inter_closedRegion23 :
    G.J13.closedRegion ∩ G.J23.closedRegion = G.B3 := by
  rw [G.J13.closedRegion_eq_union, G.J23.closedRegion_eq_union,
    G.carrier13, G.carrier23]
  ext x
  constructor
  · rintro ⟨hx13, hx23⟩
    rcases hx13 with hxInt13 | hxB1 | hxB3
    · have hxExt23 := G.interior13_subset_exterior23 hxInt13
      rcases hx23 with hxInt23 | hxCarrier23
      · exact False.elim <|
          Set.disjoint_left.mp G.J23.disjoint_interior_exterior hxInt23 hxExt23
      · have hxCompl : x ∈ G.J23.carrierᶜ := by
          rw [← G.J23.interior_union_exterior]
          exact Or.inr hxExt23
        have hxCarrier23' : x ∈ G.J23.carrier := by
          rw [G.carrier23]
          exact hxCarrier23
        exact False.elim (hxCompl hxCarrier23')
    · rcases hx23 with hxInt23 | hxB2 | hxB3
      · have hxExt13 := G.interior23_subset_exterior13 hxInt23
        have hxCarrier13 : x ∈ G.J13.carrier := by rw [G.carrier13]; exact Or.inl hxB1
        have hxCompl : x ∈ G.J13.carrierᶜ := by
          rw [← G.J13.interior_union_exterior]
          exact Or.inr hxExt13
        exact False.elim (hxCompl hxCarrier13)
      · have hxEndpoint : x ∈ ({G.P, G.Q} : Set Plane) := by
          rw [← G.B1_inter_B2]
          exact ⟨hxB1, hxB2⟩
        rcases hxEndpoint with (rfl | rfl)
        · exact G.P_mem_B3
        · exact G.Q_mem_B3
      · exact hxB3
    · exact hxB3
  · intro hxB3
    exact ⟨Or.inr (Or.inr hxB3), Or.inr (Or.inr hxB3)⟩

theorem interior12_diff_chord_subset :
    G.J12.interiorRegion \ G.B3 ⊆ G.J13.interiorRegion ∪ G.J23.interiorRegion := by
  intro x hx
  have hxNotB1 : x ∉ G.B1 := by
    intro hxB1
    have hxCarrier : x ∈ G.J12.carrier := by rw [G.carrier12]; exact Or.inl hxB1
    have hxCompl : x ∈ G.J12.carrierᶜ := by
      rw [← G.J12.interior_union_exterior]
      exact Or.inl hx.1
    exact hxCompl hxCarrier
  have hxNotB2 : x ∉ G.B2 := by
    intro hxB2
    have hxCarrier : x ∈ G.J12.carrier := by rw [G.carrier12]; exact Or.inr hxB2
    have hxCompl : x ∈ G.J12.carrierᶜ := by
      rw [← G.J12.interior_union_exterior]
      exact Or.inl hx.1
    exact hxCompl hxCarrier
  have hxNot13 : x ∉ G.J13.carrier := by
    rw [G.carrier13]
    rintro (hxB1 | hxB3)
    · exact hxNotB1 hxB1
    · exact hx.2 hxB3
  have hxNot23 : x ∉ G.J23.carrier := by
    rw [G.carrier23]
    rintro (hxB2 | hxB3)
    · exact hxNotB2 hxB2
    · exact hx.2 hxB3
  have hxNot12 : x ∉ G.J12.carrier := by
    rw [G.carrier12]
    rintro (hxB1 | hxB2)
    · exact hxNotB1 hxB1
    · exact hxNotB2 hxB2
  have hxSplit13 : x ∈ G.J13.interiorRegion ∪ G.J13.exteriorRegion := by
    rw [G.J13.interior_union_exterior]
    exact hxNot13
  have hxSplit23 : x ∈ G.J23.interiorRegion ∪ G.J23.exteriorRegion := by
    rw [G.J23.interior_union_exterior]
    exact hxNot23
  rcases hxSplit13 with hx13 | hx13
  · exact Or.inl hx13
  rcases hxSplit23 with hx23 | hx23
  · exact Or.inr hx23
  exfalso
  have hindex12 : G.J12.index x = 1 := by
    have hm : x ∈ G.J12.indexRegion 1 := by
      rw [← G.J12.interiorRegion_eq_indexRegion_one]
      exact hx.1
    exact hm.2
  have hindex13 : G.J13.index x = 0 := by
    have hm : x ∈ G.J13.indexRegion 0 := by
      rw [← G.J13.exteriorRegion_eq_indexRegion_zero]
      exact hx13
    exact hm.2
  have hindex23 : G.J23.index x = 0 := by
    have hm : x ∈ G.J23.indexRegion 0 := by
      rw [← G.J23.exteriorRegion_eq_indexRegion_zero]
      exact hx23
    exact hm.2
  have hparity := G.index_parity x hxNot12 hxNot13 hxNot23
  rw [hindex12, hindex13, hindex23] at hparity
  norm_num at hparity



theorem closedRegion_eq_union :
    G.J12.closedRegion = G.J13.closedRegion ∪ G.J23.closedRegion := by
  rw [G.J12.closedRegion_eq_union, G.J13.closedRegion_eq_union,
    G.J23.closedRegion_eq_union]
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with hxInterior | hxCarrier
    · by_cases hxB3 : x ∈ G.B3
      · left
        exact Or.inr (by rw [G.carrier13]; exact Or.inr hxB3)
      · rcases G.interior12_diff_chord_subset ⟨hxInterior, hxB3⟩ with hx13 | hx23
        · exact Or.inl (Or.inl hx13)
        · exact Or.inr (Or.inl hx23)
    · rw [G.carrier12] at hxCarrier
      rcases hxCarrier with hxB1 | hxB2
      · exact Or.inl (Or.inr (by rw [G.carrier13]; exact Or.inl hxB1))
      · exact Or.inr (Or.inr (by rw [G.carrier23]; exact Or.inl hxB2))
  · intro x
    rintro (hx13 | hx23)
    · rcases hx13 with hxInterior | hxCarrier
      · exact Or.inl (G.interior13_subset_interior12 hxInterior)
      · rw [G.carrier13] at hxCarrier
        rcases hxCarrier with hxB1 | hxB3
        · exact Or.inr (by rw [G.carrier12]; exact Or.inl hxB1)
        · rcases G.chord_subset hxB3 with hxEndpoint | hxInterior
          · exact Or.inr (G.endpoints_subset_carrier12 hxEndpoint)
          · exact Or.inl hxInterior
    · rcases hx23 with hxInterior | hxCarrier
      · exact Or.inl (G.interior23_subset_interior12 hxInterior)
      · rw [G.carrier23] at hxCarrier
        rcases hxCarrier with hxB2 | hxB3
        · exact Or.inr (by rw [G.carrier12]; exact Or.inr hxB2)
        · rcases G.chord_subset hxB3 with hxEndpoint | hxInterior
          · exact Or.inr (G.endpoints_subset_carrier12 hxEndpoint)
          · exact Or.inl hxInterior

namespace MeshCrosscut

variable {G : PolygonalTheta} {M : TriangleMesh} (C : G.MeshCrosscut M)

 
noncomputable def swap12 (C : G.MeshCrosscut M) : G.swap12.MeshCrosscut M where
  support_eq := C.support_eq
  chordEdge := C.chordEdge
  chordEdge_mem := C.chordEdge_mem
  chordVertices := C.chordVertices
  chordCarrier := C.chordCarrier

 
theorem triangle_interior_side (C : G.MeshCrosscut M) (T : M.Triangle) :
    interior (M.triangleCarrier T.1) ⊆ G.J13.interiorRegion ∨
      interior (M.triangleCarrier T.1) ⊆ G.J23.interiorRegion := by
  have htriangleSupport : M.triangleCarrier T.1 ⊆ M.toPlaneComplex.support := by
    rw [M.toPlaneComplex_support]
    exact Set.subset_iUnion_of_subset T.1
      (Set.subset_iUnion_of_subset T.2 subset_rfl)
  have hinside12 : interior (M.triangleCarrier T.1) ⊆ G.J12.interiorRegion := by
    rw [← G.J12.interior_closedRegion,
      ← PolygonalTheta.MeshCrosscut.support_eq C]
    exact interior_mono htriangleSupport
  have hdisjointChord :
      Disjoint (interior (M.triangleCarrier T.1)) G.B3 := by
    rw [← PolygonalTheta.MeshCrosscut.chordCarrier C]
    exact M.disjoint_interior_triangleCarrier_edgeCarrier T
      (PolygonalTheta.MeshCrosscut.chordEdge_mem C)
  have hsplit : interior (M.triangleCarrier T.1) ⊆
      G.J13.interiorRegion ∪ G.J23.interiorRegion := by
    intro p hp
    exact G.interior12_diff_chord_subset
      ⟨hinside12 hp, fun hpChord => Set.disjoint_left.mp hdisjointChord hp hpChord⟩
  obtain ⟨p, hp⟩ := M.interior_triangleCarrier_nonempty T
  rcases hsplit hp with hp13 | hp23
  · exact Or.inl <|
      (convex_convexHull ℝ _).interior.isPreconnected.subset_left_of_subset_union
        G.J13.isOpen_interiorRegion G.J23.isOpen_interiorRegion
        G.disjoint_interior13_interior23 hsplit ⟨p, hp, hp13⟩
  · exact Or.inr <|
      (convex_convexHull ℝ _).interior.isPreconnected.subset_right_of_subset_union
        G.J13.isOpen_interiorRegion G.J23.isOpen_interiorRegion
        G.disjoint_interior13_interior23 hsplit ⟨p, hp, hp23⟩

 
noncomputable def side13Mesh (_ : G.MeshCrosscut M) : TriangleMesh := by
  classical
  exact M.restrictTriangles fun t =>
    (interior (M.triangleCarrier t) ∩ G.J13.interiorRegion).Nonempty

 
noncomputable def side23Mesh (_ : G.MeshCrosscut M) : TriangleMesh := by
  classical
  exact M.restrictTriangles fun t =>
    (interior (M.triangleCarrier t) ∩ G.J23.interiorRegion).Nonempty

@[simp] theorem swap12_side13Mesh : C.swap12.side13Mesh = C.side23Mesh := rfl

@[simp] theorem swap12_side23Mesh : C.swap12.side23Mesh = C.side13Mesh := rfl

private theorem triangleCarrier_subset_side13 {t : Finset M.Vertex}
    (ht : t ∈ C.side13Mesh.triangles) :
    M.triangleCarrier t ⊆ G.J13.closedRegion := by
  classical
  have htM : t ∈ M.triangles :=
    (M.mem_restrictTriangles_triangles fun u =>
      (interior (M.triangleCarrier u) ∩ G.J13.interiorRegion).Nonempty).mp ht |>.1
  have hmeet : (interior (M.triangleCarrier t) ∩ G.J13.interiorRegion).Nonempty :=
    (M.mem_restrictTriangles_triangles fun u =>
      (interior (M.triangleCarrier u) ∩ G.J13.interiorRegion).Nonempty).mp ht |>.2
  let T : M.Triangle := ⟨t, htM⟩
  have hside : interior (M.triangleCarrier t) ⊆ G.J13.interiorRegion := by
    rcases triangle_interior_side C T with h13 | h23
    · exact h13
    · obtain ⟨p, hpT, hp13⟩ := hmeet
      exact False.elim <| Set.disjoint_left.mp G.disjoint_interior13_interior23
        hp13 (h23 hpT)
  rw [← M.closure_interior_triangleCarrier T, PolygonalCircle.closedRegion]
  exact closure_mono hside

private theorem triangleCarrier_subset_side23 {t : Finset M.Vertex}
    (ht : t ∈ C.side23Mesh.triangles) :
    M.triangleCarrier t ⊆ G.J23.closedRegion := by
  classical
  have htM : t ∈ M.triangles :=
    (M.mem_restrictTriangles_triangles fun u =>
      (interior (M.triangleCarrier u) ∩ G.J23.interiorRegion).Nonempty).mp ht |>.1
  have hmeet : (interior (M.triangleCarrier t) ∩ G.J23.interiorRegion).Nonempty :=
    (M.mem_restrictTriangles_triangles fun u =>
      (interior (M.triangleCarrier u) ∩ G.J23.interiorRegion).Nonempty).mp ht |>.2
  let T : M.Triangle := ⟨t, htM⟩
  have hside : interior (M.triangleCarrier t) ⊆ G.J23.interiorRegion := by
    rcases triangle_interior_side C T with h13 | h23
    · obtain ⟨p, hpT, hp23⟩ := hmeet
      exact False.elim <| Set.disjoint_left.mp G.disjoint_interior13_interior23
        (h13 hpT) hp23
    · exact h23
  rw [← M.closure_interior_triangleCarrier T, PolygonalCircle.closedRegion]
  exact closure_mono hside

 
theorem side13Mesh_support :
    C.side13Mesh.toPlaneComplex.support = G.J13.closedRegion := by
  classical
  apply Set.Subset.antisymm
  · rw [TriangleMesh.toPlaneComplex_support]
    intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨t, ht, hpt⟩ := hp
    exact C.triangleCarrier_subset_side13 ht hpt
  · rw [PolygonalCircle.closedRegion]
    apply closure_minimal _ C.side13Mesh.toPlaneComplex.isCompact_support.isClosed
    intro p hp13
    have hp12 : p ∈ G.J12.closedRegion := by
      rw [G.closedRegion_eq_union]
      exact Or.inl (by rw [G.J13.closedRegion_eq_union]; exact Or.inl hp13)
    have hpSupport : p ∈ M.toPlaneComplex.support := by
      rwa [PolygonalTheta.MeshCrosscut.support_eq C]
    rw [M.toPlaneComplex_support] at hpSupport
    simp only [Set.mem_iUnion] at hpSupport
    obtain ⟨t, ht, hpt⟩ := hpSupport
    let T : M.Triangle := ⟨t, ht⟩
    have hpClosure : p ∈ closure (interior (M.triangleCarrier t)) := by
      rw [M.closure_interior_triangleCarrier T]
      exact hpt
    have hpInterClosure : p ∈ closure
        (G.J13.interiorRegion ∩ interior (M.triangleCarrier t)) :=
      G.J13.isOpen_interiorRegion.inter_closure ⟨hp13, hpClosure⟩
    have hmeet :
        (interior (M.triangleCarrier t) ∩ G.J13.interiorRegion).Nonempty := by
      obtain ⟨q, hq13, hqt⟩ := Set.Nonempty.of_closure ⟨p, hpInterClosure⟩
      exact ⟨q, hqt, hq13⟩
    rw [TriangleMesh.toPlaneComplex_support]
    exact Set.mem_iUnion_of_mem t <| Set.mem_iUnion_of_mem
      ((M.mem_restrictTriangles_triangles fun u =>
        (interior (M.triangleCarrier u) ∩ G.J13.interiorRegion).Nonempty).mpr
          ⟨ht, hmeet⟩) hpt

 
theorem side23Mesh_support :
    C.side23Mesh.toPlaneComplex.support = G.J23.closedRegion := by
  classical
  apply Set.Subset.antisymm
  · rw [TriangleMesh.toPlaneComplex_support]
    intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨t, ht, hpt⟩ := hp
    exact C.triangleCarrier_subset_side23 ht hpt
  · rw [PolygonalCircle.closedRegion]
    apply closure_minimal _ C.side23Mesh.toPlaneComplex.isCompact_support.isClosed
    intro p hp23
    have hp12 : p ∈ G.J12.closedRegion := by
      rw [G.closedRegion_eq_union]
      exact Or.inr (by rw [G.J23.closedRegion_eq_union]; exact Or.inl hp23)
    have hpSupport : p ∈ M.toPlaneComplex.support := by
      rwa [PolygonalTheta.MeshCrosscut.support_eq C]
    rw [M.toPlaneComplex_support] at hpSupport
    simp only [Set.mem_iUnion] at hpSupport
    obtain ⟨t, ht, hpt⟩ := hpSupport
    let T : M.Triangle := ⟨t, ht⟩
    have hpClosure : p ∈ closure (interior (M.triangleCarrier t)) := by
      rw [M.closure_interior_triangleCarrier T]
      exact hpt
    have hpInterClosure : p ∈ closure
        (G.J23.interiorRegion ∩ interior (M.triangleCarrier t)) :=
      G.J23.isOpen_interiorRegion.inter_closure ⟨hp23, hpClosure⟩
    have hmeet :
        (interior (M.triangleCarrier t) ∩ G.J23.interiorRegion).Nonempty := by
      obtain ⟨q, hq23, hqt⟩ := Set.Nonempty.of_closure ⟨p, hpInterClosure⟩
      exact ⟨q, hqt, hq23⟩
    rw [TriangleMesh.toPlaneComplex_support]
    exact Set.mem_iUnion_of_mem t <| Set.mem_iUnion_of_mem
      ((M.mem_restrictTriangles_triangles fun u =>
        (interior (M.triangleCarrier u) ∩ G.J23.interiorRegion).Nonempty).mpr
          ⟨ht, hmeet⟩) hpt

theorem mem_side13Mesh_triangles_iff {t : Finset M.Vertex} :
    t ∈ C.side13Mesh.triangles ↔ t ∈ M.triangles ∧
      interior (M.triangleCarrier t) ⊆ G.J13.interiorRegion := by
  classical
  change t ∈ (M.restrictTriangles fun u =>
    (interior (M.triangleCarrier u) ∩ G.J13.interiorRegion).Nonempty).triangles ↔ _
  rw [M.mem_restrictTriangles_triangles]
  constructor
  · rintro ⟨ht, hmeet⟩
    let T : M.Triangle := ⟨t, ht⟩
    refine ⟨ht, ?_⟩
    rcases triangle_interior_side C T with h13 | h23
    · exact h13
    · obtain ⟨p, hpT, hp13⟩ := hmeet
      exact False.elim <| Set.disjoint_left.mp G.disjoint_interior13_interior23
        hp13 (h23 hpT)
  · rintro ⟨ht, hside⟩
    obtain ⟨p, hp⟩ := M.interior_triangleCarrier_nonempty ⟨t, ht⟩
    exact ⟨ht, p, hp, hside hp⟩

theorem mem_side23Mesh_triangles_iff {t : Finset M.Vertex} :
    t ∈ C.side23Mesh.triangles ↔ t ∈ M.triangles ∧
      interior (M.triangleCarrier t) ⊆ G.J23.interiorRegion := by
  classical
  change t ∈ (M.restrictTriangles fun u =>
    (interior (M.triangleCarrier u) ∩ G.J23.interiorRegion).Nonempty).triangles ↔ _
  rw [M.mem_restrictTriangles_triangles]
  constructor
  · rintro ⟨ht, hmeet⟩
    let T : M.Triangle := ⟨t, ht⟩
    refine ⟨ht, ?_⟩
    rcases triangle_interior_side C T with h13 | h23
    · obtain ⟨p, hpT, hp23⟩ := hmeet
      exact False.elim <| Set.disjoint_left.mp G.disjoint_interior13_interior23
        (h13 hpT) hp23
    · exact h23
  · rintro ⟨ht, hside⟩
    obtain ⟨p, hp⟩ := M.interior_triangleCarrier_nonempty ⟨t, ht⟩
    exact ⟨ht, p, hp, hside hp⟩

 
theorem side_triangles_union :
    C.side13Mesh.triangles ∪ C.side23Mesh.triangles = M.triangles := by
  classical
  ext t
  constructor
  · intro ht
    rcases Finset.mem_union.mp ht with ht13 | ht23
    · exact (C.mem_side13Mesh_triangles_iff.mp ht13).1
    · exact (C.mem_side23Mesh_triangles_iff.mp ht23).1
  · intro ht
    let T : M.Triangle := ⟨t, ht⟩
    rcases triangle_interior_side C T with h13 | h23
    · exact Finset.mem_union_left _ <| C.mem_side13Mesh_triangles_iff.mpr ⟨ht, h13⟩
    · exact Finset.mem_union_right _ <| C.mem_side23Mesh_triangles_iff.mpr ⟨ht, h23⟩

 
theorem disjoint_side_triangles :
    Disjoint C.side13Mesh.triangles C.side23Mesh.triangles := by
  classical
  erw [Finset.disjoint_left]
  intro t ht13 ht23
  have h13 := (C.mem_side13Mesh_triangles_iff.mp ht13).2
  have h23 := (C.mem_side23Mesh_triangles_iff.mp ht23).2
  obtain ⟨p, hp⟩ := M.interior_triangleCarrier_nonempty
    ⟨t, (C.mem_side13Mesh_triangles_iff.mp ht13).1⟩
  exact Set.disjoint_left.mp G.disjoint_interior13_interior23 (h13 hp) (h23 hp)

theorem side13_triangles_nonempty : C.side13Mesh.triangles.Nonempty := by
  obtain ⟨p, hp⟩ := G.J13.isConnected_interiorRegion.nonempty
  have hpSupport : p ∈ C.side13Mesh.toPlaneComplex.support := by
    rw [C.side13Mesh_support, G.J13.closedRegion_eq_union]
    exact Or.inl hp
  rw [TriangleMesh.toPlaneComplex_support] at hpSupport
  simp only [Set.mem_iUnion] at hpSupport
  obtain ⟨t, ht, -⟩ := hpSupport
  exact ⟨t, ht⟩

theorem side23_triangles_nonempty : C.side23Mesh.triangles.Nonempty := by
  obtain ⟨p, hp⟩ := G.J23.isConnected_interiorRegion.nonempty
  have hpSupport : p ∈ C.side23Mesh.toPlaneComplex.support := by
    rw [C.side23Mesh_support, G.J23.closedRegion_eq_union]
    exact Or.inl hp
  rw [TriangleMesh.toPlaneComplex_support] at hpSupport
  simp only [Set.mem_iUnion] at hpSupport
  obtain ⟨t, ht, -⟩ := hpSupport
  exact ⟨t, ht⟩

 
theorem card_side13_triangles_lt :
    C.side13Mesh.triangles.card < M.triangles.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro t ht
    exact (C.mem_side13Mesh_triangles_iff.mp ht).1
  · intro heq
    obtain ⟨t, ht23⟩ := C.side23_triangles_nonempty
    have htM := (C.mem_side23Mesh_triangles_iff.mp ht23).1
    have ht13 : t ∈ C.side13Mesh.triangles := by rwa [heq]
    exact Finset.disjoint_left.mp C.disjoint_side_triangles ht13 ht23

theorem card_side23_triangles_lt :
    C.side23Mesh.triangles.card < M.triangles.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro t ht
    exact (C.mem_side23Mesh_triangles_iff.mp ht).1
  · intro heq
    obtain ⟨t, ht13⟩ := C.side13_triangles_nonempty
    have htM := (C.mem_side13Mesh_triangles_iff.mp ht13).1
    have ht23 : t ∈ C.side23Mesh.triangles := by rwa [heq]
    exact Finset.disjoint_left.mp C.disjoint_side_triangles ht13 ht23

end MeshCrosscut

end PolygonalTheta

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: DifferentialGeometry.External.ClassificationOfSurfaces.Moise.PolygonalSchoenflies -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/


namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

 
theorem TriangleMesh.isTriangle_support_of_card_triangles_eq_one (M : TriangleMesh)
    (hcard : M.triangles.card = 1) : IsTriangle M.toPlaneComplex.support := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard
  have htmem : t ∈ M.triangles := by rw [ht]; simp
  let T : M.Triangle := ⟨t, htmem⟩
  refine ⟨M.position ∘ M.orderedVertex T, M.orderedVertex_affineIndependent T, ?_⟩
  rw [M.toPlaneComplex_support, ht]
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  rw [Set.range_comp, M.range_orderedVertex T]


inductive TriangleMesh.AmbientShellingIn (U : Set Plane) : TriangleMesh → Prop
  | single (M : TriangleMesh) (hcard : M.triangles.card = 1) : M.AmbientShellingIn U
  | remove (M : TriangleMesh) (t : Finset M.Vertex) (ht : t ∈ M.triangles)
      (g : Plane ≃ₜ Plane) (hfix : Set.EqOn g id Uᶜ)
      (hfrontier : g '' frontier M.toPlaneComplex.support =
        frontier (M.eraseTriangle t).toPlaneComplex.support)
      (tail : (M.eraseTriangle t).AmbientShellingIn U) : M.AmbientShellingIn U



inductive TriangleMesh.PLAmbientShellingIn (U : Set Plane) : TriangleMesh → Prop
  | single (M : TriangleMesh) (hcard : M.triangles.card = 1) : M.PLAmbientShellingIn U
  | remove (M : TriangleMesh) (t : Finset M.Vertex) (ht : t ∈ M.triangles)
      (g : Plane ≃ₜ Plane) (hpl : FinitePLHomeomorphOn g M.toPlaneComplex.support)
      (hfix : Set.EqOn g id Uᶜ)
      (hsupport : g '' M.toPlaneComplex.support =
        (M.eraseTriangle t).toPlaneComplex.support)
      (hfrontier : g '' frontier M.toPlaneComplex.support =
        frontier (M.eraseTriangle t).toPlaneComplex.support)
      (tail : (M.eraseTriangle t).PLAmbientShellingIn U) : M.PLAmbientShellingIn U


noncomputable def triangleAffineHomeomorph (p q : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) : Plane ≃ₜ Plane where
  toEquiv := triangleAffineEquiv p q hp hq
  continuous_toFun := (triangleAffineEquiv p q hp hq).toAffineMap.continuous_of_finiteDimensional
  continuous_invFun :=
    (triangleAffineEquiv p q hp hq).symm.toAffineMap.continuous_of_finiteDimensional


theorem PolygonalCircle.edgeSegment_inter_eq_shared_vertices
    (J : PolygonalCircle) (i j : ZMod J.n) :
    J.edgeSegment i ∩ J.edgeSegment j =
      convexHull ℝ (J.vertex ''
        ((({i, i + 1} : Finset (ZMod J.n)) ∩ {j, j + 1} :
          Finset (ZMod J.n)) : Set (ZMod J.n))) := by
  have hpairCarrier (k : ZMod J.n) :
      convexHull ℝ (J.vertex '' (({k, k + 1} : Finset (ZMod J.n)) :
        Set (ZMod J.n))) = J.edgeSegment k := by
    rw [PolygonalCircle.edgeSegment, ← convexHull_pair]
    congr 1
    ext x
    simp [eq_comm]
  have hsucc (k : ZMod J.n) : k ≠ k + 1 := by
    intro hk
    exact J.adjacent_ne k (congrArg J.vertex hk)
  have htwo (k : ZMod J.n) : k ≠ k + 2 := by
    intro hk
    have hx : J.vertex k ∈ J.edgeSegment k ∩ J.edgeSegment (k + 1) := by
      constructor
      · exact left_mem_segment ℝ _ _
      · rw [PolygonalCircle.edgeSegment,
          show k + 1 + 1 = k + 2 by ring, ← hk]
        exact right_mem_segment ℝ _ _
    have hinter : J.edgeSegment k ∩ J.edgeSegment (k + 1) =
        {J.vertex (k + 1)} := by
      simpa only [PolygonalCircle.edgeSegment, add_assoc, one_add_one_eq_two] using
        J.consecutive_inter k
    rw [hinter] at hx
    exact J.adjacent_ne k (Set.mem_singleton_iff.mp hx)
  have hadjacent (k : ZMod J.n) :
      ({k, k + 1} : Finset (ZMod J.n)) ∩ {k + 1, k + 2} = {k + 1} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(h | h), (h' | h')⟩
      · subst x
        exact (hsucc k h').elim
      · subst x
        exact (htwo k (by simpa [add_assoc] using h')).elim
      · subst x
        rfl
      · subst x
        rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  by_cases hij : i = j
  · subst j
    rw [Finset.inter_self, hpairCarrier]
    simp
  by_cases hnext : j = i + 1
  · subst j
    have hfin :
        ({i, i + 1} : Finset (ZMod J.n)) ∩ {i + 1, i + 1 + 1} = {i + 1} := by
      simpa only [add_assoc, one_add_one_eq_two] using hadjacent i
    change J.edgeSegment i ∩ J.edgeSegment (i + 1) = _
    rw [hfin, show convexHull ℝ (J.vertex '' (({i + 1} :
      Finset (ZMod J.n)) : Set (ZMod J.n))) = {J.vertex (i + 1)} by simp]
    simpa only [PolygonalCircle.edgeSegment, add_assoc, one_add_one_eq_two] using
      J.consecutive_inter i
  by_cases hprev : i = j + 1
  · have h := J.consecutive_inter j
    rw [Set.inter_comm] at h
    have hfin :
        ({j + 1, j + 1 + 1} : Finset (ZMod J.n)) ∩ {j, j + 1} = {j + 1} := by
      rw [Finset.inter_comm]
      simpa only [add_assoc, one_add_one_eq_two] using hadjacent j
    rw [hprev]
    change J.edgeSegment (j + 1) ∩ J.edgeSegment j = _
    rw [hfin, show convexHull ℝ (J.vertex '' (({j + 1} :
      Finset (ZMod J.n)) : Set (ZMod J.n))) = {J.vertex (j + 1)} by simp]
    simpa only [PolygonalCircle.edgeSegment, add_assoc, one_add_one_eq_two] using h
  · have hdis := J.nonadjacent_disjoint i j hij hprev hnext
    have hdis' :
        segment ℝ (J.vertex i) (J.vertex (i + 1)) ∩
          segment ℝ (J.vertex j) (J.vertex (j + 1)) = ∅ :=
      hdis
    have hinter :
        ({i, i + 1} : Finset (ZMod J.n)) ∩ {j, j + 1} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl), (h | h)⟩
        · exact (hij h).elim
        · exact (hprev h).elim
        · exact (hnext h.symm).elim
        · exact (hij (add_right_cancel h)).elim
      · intro hx
        simp at hx
    change segment ℝ (J.vertex i) (J.vertex (i + 1)) ∩
      segment ℝ (J.vertex j) (J.vertex (j + 1)) = _
    rw [hdis', hinter]
    simp

 
noncomputable def PolygonalCircle.edgeFaces (J : PolygonalCircle) :
    Finset (Finset (ZMod J.n)) := by
  classical
  exact (Finset.univ : Finset (ZMod J.n)).biUnion fun i =>
    ({i, i + 1} : Finset (ZMod J.n)).powerset.filter (·.Nonempty)

theorem PolygonalCircle.mem_edgeFaces_iff (J : PolygonalCircle)
    {s : Finset (ZMod J.n)} :
    s ∈ J.edgeFaces ↔ s.Nonempty ∧ ∃ i, s ⊆ {i, i + 1} := by
  classical
  simp [PolygonalCircle.edgeFaces, and_comm]

 
noncomputable def PolygonalCircle.edgeComplex (J : PolygonalCircle) : PlaneComplex where
  Vertex := ZMod J.n
  position := J.vertex
  position_injective := J.vertex_injective
  simplexes := J.edgeFaces
  nonempty_of_mem := fun s hs => (J.mem_edgeFaces_iff.mp hs).1
  card_le_three := by
    intro s hs
    obtain ⟨-, i, hsi⟩ := J.mem_edgeFaces_iff.mp hs
    have hp : ({i, i + 1} : Finset (ZMod J.n)).card ≤ 2 := by
      rcases (Finset.card_pair_eq_one_or_two (a := i) (b := i + 1)) with h | h <;> omega
    exact (Finset.card_le_card hsi).trans hp |>.trans (by omega)
  down_closed := by
    intro s hs t hts ht
    obtain ⟨-, i, hsi⟩ := J.mem_edgeFaces_iff.mp hs
    exact J.mem_edgeFaces_iff.mpr ⟨ht, i, hts.trans hsi⟩
  affineIndependent := by
    intro s hs
    let A : Finset Plane := s.image J.vertex
    have hAcard : A.card ≤ 2 := by
      exact Finset.card_image_le.trans (by
        obtain ⟨-, i, hsi⟩ := J.mem_edgeFaces_iff.mp hs
        have hp : ({i, i + 1} : Finset (ZMod J.n)).card ≤ 2 := by
          rcases (Finset.card_pair_eq_one_or_two (a := i) (b := i + 1)) with h | h <;>
            omega
        exact (Finset.card_le_card hsi).trans hp)
    let e : s ↪ A :=
      { toFun := fun v =>
          ⟨J.vertex v, Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩
        inj' := by
          intro v w hvw
          apply Subtype.ext
          exact J.vertex_injective (congrArg Subtype.val hvw) }
    exact (affineIndependent_finset_of_card_le_two A hAcard).comp_embedding e
  face_inter := by
    intro s hs t ht
    have vertex_mem_of_mem_carrier
        {u : Finset (ZMod J.n)} (hu : u ∈ J.edgeFaces)
        {v : ZMod J.n}
        (hv : J.vertex v ∈ convexHull ℝ (J.vertex '' (u : Set (ZMod J.n)))) :
        v ∈ u := by
      obtain ⟨hune, i, hui⟩ := J.mem_edgeFaces_iff.mp hu
      have hupos : 0 < u.card := Finset.card_pos.mpr hune
      have hpairle : ({i, i + 1} : Finset (ZMod J.n)).card ≤ 2 := by
        rcases (Finset.card_pair_eq_one_or_two (a := i) (b := i + 1)) with h | h <;>
          omega
      have hule : u.card ≤ 2 := (Finset.card_le_card hui).trans hpairle
      rcases (show u.card = 1 ∨ u.card = 2 by omega) with huone | hutwo
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp huone
        have hvw : J.vertex v = J.vertex w := by simpa using hv
        simp [J.vertex_injective hvw]
      · have hueq : u = {i, i + 1} := by
          apply Finset.eq_of_subset_of_card_le hui
          have := Finset.card_le_card hui
          omega
        rw [hueq] at hv ⊢
        have hpair : convexHull ℝ (J.vertex '' (({i, i + 1} :
            Finset (ZMod J.n)) : Set (ZMod J.n))) = J.edgeSegment i := by
          rw [PolygonalCircle.edgeSegment, ← convexHull_pair]
          congr 1
          ext x
          simp [eq_comm]
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (J.vertex_mem_edgeSegment_iff v i).mp (by
            rw [← hpair]
            exact hv)
    have hspos : 0 < s.card := Finset.card_pos.mpr (J.mem_edgeFaces_iff.mp hs).1
    have htpos : 0 < t.card := Finset.card_pos.mpr (J.mem_edgeFaces_iff.mp ht).1
    have hsle : s.card ≤ 2 := by
      obtain ⟨-, i, hsi⟩ := J.mem_edgeFaces_iff.mp hs
      have hp : ({i, i + 1} : Finset (ZMod J.n)).card ≤ 2 := by
        rcases (Finset.card_pair_eq_one_or_two (a := i) (b := i + 1)) with h | h <;>
          omega
      exact (Finset.card_le_card hsi).trans hp
    have htle : t.card ≤ 2 := by
      obtain ⟨-, i, hti⟩ := J.mem_edgeFaces_iff.mp ht
      have hp : ({i, i + 1} : Finset (ZMod J.n)).card ≤ 2 := by
        rcases (Finset.card_pair_eq_one_or_two (a := i) (b := i + 1)) with h | h <;>
          omega
      exact (Finset.card_le_card hti).trans hp
    rcases (show s.card = 1 ∨ s.card = 2 by omega) with hsone | hstwo
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsone
      apply Set.Subset.antisymm
      · intro x hx
        have hxv : x = J.vertex v := by simpa using hx.1
        subst x
        have hvt := vertex_mem_of_mem_carrier ht hx.2
        exact subset_convexHull ℝ _ ⟨v, by simpa using hvt, rfl⟩
      · intro x hx
        exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hx,
          convexHull_mono (Set.image_mono Finset.inter_subset_right) hx⟩
    · rcases (show t.card = 1 ∨ t.card = 2 by omega) with htone | httwo
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp htone
        apply Set.Subset.antisymm
        · intro x hx
          have hxv : x = J.vertex v := by simpa using hx.2
          subst x
          have hvs := vertex_mem_of_mem_carrier hs hx.1
          exact subset_convexHull ℝ _ ⟨v, by simpa using hvs, rfl⟩
        · intro x hx
          exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hx,
            convexHull_mono (Set.image_mono Finset.inter_subset_right) hx⟩
      · obtain ⟨-, i, hsi⟩ := J.mem_edgeFaces_iff.mp hs
        obtain ⟨-, j, htj⟩ := J.mem_edgeFaces_iff.mp ht
        have hseq : s = {i, i + 1} := by
          apply Finset.eq_of_subset_of_card_le hsi
          rw [Finset.card_pair (by
            intro hi
            exact J.adjacent_ne i (congrArg J.vertex hi))]
          exact hstwo.ge
        have hteq : t = {j, j + 1} := by
          apply Finset.eq_of_subset_of_card_le htj
          rw [Finset.card_pair (by
            intro hj
            exact J.adjacent_ne j (congrArg J.vertex hj))]
          exact httwo.ge
        subst s
        subst t
        rw [show convexHull ℝ (J.vertex '' (({i, i + 1} :
          Finset (ZMod J.n)) : Set (ZMod J.n))) = J.edgeSegment i by
            rw [PolygonalCircle.edgeSegment, ← convexHull_pair]
            congr 1
            ext x
            simp [eq_comm]]
        rw [show convexHull ℝ (J.vertex '' (({j, j + 1} :
          Finset (ZMod J.n)) : Set (ZMod J.n))) = J.edgeSegment j by
            rw [PolygonalCircle.edgeSegment, ← convexHull_pair]
            congr 1
            ext x
            simp [eq_comm]]
        exact J.edgeSegment_inter_eq_shared_vertices i j


theorem PolygonalCircle.carrier_subset_closure_sdiff_finite (J : PolygonalCircle)
    {F : Set Plane} (hF : F.Finite) :
    J.carrier ⊆ closure (J.carrier \ F) := by
  intro p hp
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
  let a := J.vertex i
  let b := J.vertex (i + 1)
  have hab : a ≠ b := J.adjacent_ne i
  let line : ℝ → Plane := AffineMap.lineMap a b
  let bad : Set ℝ := line ⁻¹' F
  have hbadFinite : bad.Finite := by
    apply hF.preimage (AffineMap.lineMap_injective ℝ hab).injOn
  have hdense : Dense badᶜ := hbadFinite.countable.dense_compl ℝ
  let good : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ badᶜ
  have hIooGood : Set.Ioo (0 : ℝ) 1 ⊆ closure good :=
    hdense.open_subset_closure_inter isOpen_Ioo
  have hgoodImage : line '' good ⊆ J.carrier \ F := by
    rintro q ⟨c, hc, rfl⟩
    refine ⟨J.edgeSegment_subset_carrier i ?_, hc.2⟩
    exact lineMap_mem_segment ℝ a b ⟨hc.1.1.le, hc.1.2.le⟩
  rw [PolygonalCircle.edgeSegment, segment_eq_image_lineMap] at hpi
  obtain ⟨c, hc, rfl⟩ := hpi
  have hcClosureIoo : c ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact hc
  have hcClosureGood : c ∈ closure good := by
    have : c ∈ closure (closure good) := closure_mono hIooGood hcClosureIoo
    simpa using this
  have hmemClosureImage : line c ∈ closure (line '' good) :=
    image_closure_subset_closure_image AffineMap.lineMap_continuous
      ⟨c, hcClosureGood, rfl⟩
  exact closure_mono hgoodImage hmemClosureImage



theorem TriangleMesh.boundaryCarrier_eq_frontier_of_polygonalDisk
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion) :
    M.boundaryCarrier = frontier M.toPlaneComplex.support := by
  apply Set.Subset.antisymm M.boundaryCarrier_subset_frontier
  intro p hpFrontier
  have hpCarrier : p ∈ J.carrier := by
    rw [← J.frontier_closedRegion, ← hsupport]
    exact hpFrontier
  have hpClosure := J.carrier_subset_closure_sdiff_finite
    (Set.finite_range M.position) hpCarrier
  have hsub : J.carrier \ Set.range M.position ⊆ M.boundaryCarrier := by
    rintro q ⟨hqCarrier, hqNotVertex⟩
    have hqFrontier : q ∈ frontier M.toPlaneComplex.support := by
      rw [hsupport, J.frontier_closedRegion]
      exact hqCarrier
    have hqv : ∀ v : M.Vertex, q ≠ M.position v := by
      intro v hq
      exact hqNotVertex ⟨v, hq.symm⟩
    obtain ⟨e, he, hqe⟩ :=
      (M.mem_frontier_iff_exists_boundaryEdge_of_nonvertex hqv).mp hqFrontier
    simp only [TriangleMesh.boundaryCarrier, Set.mem_iUnion]
    exact ⟨e, M.mem_allBoundaryEdges_iff.mpr he, hqe⟩
  have hpBoundaryClosure : p ∈ closure M.boundaryCarrier := closure_mono hsub hpClosure
  rwa [M.isCompact_boundaryCarrier.isClosed.closure_eq] at hpBoundaryClosure


private theorem coordinate_mem_Icc_of_mem_segment {p q r : Plane}
    (hr : r ∈ segment ℝ p q) : min (p 0) (q 0) ≤ r 0 ∧ r 0 ≤ max (p 0) (q 0) := by
  rw [segment_eq_image_lineMap] at hr
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hr
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases le_total (p 0) (q 0) with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq]
    constructor
    · calc
        p 0 = (1 - t) * p 0 + t * p 0 := by ring
        _ ≤ (1 - t) * p 0 + t * q 0 := by gcongr
    · calc
        (1 - t) * p 0 + t * q 0 ≤ (1 - t) * q 0 + t * q 0 := by gcongr
        _ = q 0 := by ring
  · rw [min_eq_right hqp, max_eq_left hqp]
    constructor
    · calc
        q 0 = (1 - t) * q 0 + t * q 0 := by ring
        _ ≤ (1 - t) * p 0 + t * q 0 := by gcongr
    · calc
        (1 - t) * p 0 + t * q 0 ≤ (1 - t) * p 0 + t * p 0 := by gcongr
        _ = p 0 := by ring



theorem PolygonalCircle.edgeSegment_subset_normalized_baseHalf_or_disjoint
    (J : PolygonalCircle)
    (hbase : segment ℝ (planePoint (-1) 0) (planePoint 1 0) ⊆ J.carrier)
    (hleft : J.IsVertexPoint (planePoint (-1) 0))
    (hcenter : J.IsVertexPoint (planePoint 0 0))
    (hright : J.IsVertexPoint (planePoint 1 0)) (i : ZMod J.n) :
    J.edgeSegment i ⊆ segment ℝ (planePoint (-1) 0) (planePoint 0 0) ∨
      J.edgeSegment i ⊆ segment ℝ (planePoint 0 0) (planePoint 1 0) ∨
      Disjoint (J.edgeSegment i)
        (openSegment ℝ (planePoint (-1) 0) (planePoint 1 0)) := by
  by_cases hmeet : (J.edgeSegment i ∩
      openSegment ℝ (planePoint (-1) 0) (planePoint 1 0)).Nonempty
  swap
  · exact Or.inr <| Or.inr <| by
      rw [Set.disjoint_iff_inter_eq_empty]
      exact Set.not_nonempty_iff_eq_empty.mp hmeet
  obtain ⟨x, hxEdge, hxBase⟩ := hmeet
  have hPQ : planePoint (-1) 0 ≠ planePoint 1 0 := by
    intro h
    have := congrArg (fun p : Plane => p 0) h
    norm_num [planePoint] at this
  have haxis := J.edge_endpoints_on_axis_of_inter_openBase hPQ
    (by simp [planePoint]) (by simp [planePoint]) hbase hxEdge hxBase
  let a := J.vertex i
  let b := J.vertex (i + 1)
  have hab : a ≠ b := J.adjacent_ne i
  have hxCoord : -1 < x 0 ∧ x 0 < 1 := by
    rw [openSegment_eq_image_lineMap] at hxBase
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hxBase
    simp [AffineMap.lineMap_apply_module, planePoint]
    constructor <;> linarith
  have hxLine : x ∈ segment ℝ a b := hxEdge
  have special_endpoint {P : Plane} (hP : J.IsVertexPoint P)
      (hPmem : P ∈ segment ℝ a b) : P = a ∨ P = b := by
    simpa [a, b] using (hP.mem_edgeSegment_iff i).mp hPmem
  have endpointBounds (z w : Plane) (hz0 : z 1 = 0) (hw0 : w 1 = 0)
      (hx : x ∈ segment ℝ z w)
      (hspecial : ∀ {P : Plane}, J.IsVertexPoint P → P ∈ segment ℝ z w →
        P = z ∨ P = w) : -1 ≤ z 0 ∧ z 0 ≤ 1 := by
    constructor
    · by_contra hz
      have hzlt : z 0 < -1 := lt_of_not_ge hz
      have hwgt : -1 < w 0 := by
        have hb := coordinate_mem_Icc_of_mem_segment hx
        by_contra hw
        have hwle : w 0 ≤ -1 := le_of_not_gt hw
        rcases le_total (z 0) (w 0) with hzw' | hwz'
        · rw [min_eq_left hzw', max_eq_right hzw'] at hb
          linarith
        · rw [min_eq_right hwz', max_eq_left hwz'] at hb
          linarith
      have hleftMem : planePoint (-1) 0 ∈ segment ℝ z w := by
        apply mem_segment_of_horizontal
        · simpa [planePoint] using hz0
        · simpa [planePoint] using hw0
        · simpa [planePoint] using hzlt.le
        · simpa [planePoint] using hwgt.le
      have hleftEnd := hspecial hleft hleftMem
      rcases hleftEnd with hzEq | hwEq
      · have := congrArg (fun p : Plane => p 0) hzEq
        simp [planePoint] at this
        linarith
      · have hwCoord : w 0 = -1 := by
          have := congrArg (fun p : Plane => p 0) hwEq
          simpa [planePoint] using this.symm
        have hb := coordinate_mem_Icc_of_mem_segment hx
        rcases le_total (z 0) (w 0) with hzw' | hwz'
        · rw [min_eq_left hzw', max_eq_right hzw', hwCoord] at hb
          linarith
        · rw [min_eq_right hwz', max_eq_left hwz', hwCoord] at hb
          linarith
    · by_contra hz
      have hzgt : 1 < z 0 := lt_of_not_ge hz
      have hwlt : w 0 < 1 := by
        have hb := coordinate_mem_Icc_of_mem_segment hx
        by_contra hw
        have hwge : 1 ≤ w 0 := le_of_not_gt hw
        rcases le_total (z 0) (w 0) with hzw' | hwz'
        · rw [min_eq_left hzw', max_eq_right hzw'] at hb
          linarith
        · rw [min_eq_right hwz', max_eq_left hwz'] at hb
          linarith
      have hrightMem : planePoint 1 0 ∈ segment ℝ z w := by
        rw [segment_symm]
        apply mem_segment_of_horizontal
        · simpa [planePoint] using hw0
        · simpa [planePoint] using hz0
        · simpa [planePoint] using hwlt.le
        · simpa [planePoint] using hzgt.le
      have hrightEnd := hspecial hright hrightMem
      rcases hrightEnd with hzEq | hwEq
      · have := congrArg (fun p : Plane => p 0) hzEq
        simp [planePoint] at this
        linarith
      · have hwCoord : w 0 = 1 := by
          have := congrArg (fun p : Plane => p 0) hwEq
          simpa [planePoint] using this.symm
        have hb := coordinate_mem_Icc_of_mem_segment hx
        rcases le_total (z 0) (w 0) with hzw' | hwz'
        · rw [min_eq_left hzw', max_eq_right hzw', hwCoord] at hb
          linarith
        · rw [min_eq_right hwz', max_eq_left hwz', hwCoord] at hb
          linarith
  have haBounds := endpointBounds a b haxis.1 haxis.2 hxLine
    (fun hP hPmem => special_endpoint hP hPmem)
  have hbBounds := endpointBounds b a haxis.2 haxis.1 (by rwa [segment_symm])
    (fun hP hPmem => (special_endpoint hP (by rwa [segment_symm] at hPmem)).symm)
  have segment_subset_of_bounds {u v : Plane} (hu0 : u 1 = 0) (hv0 : v 1 = 0)
      (hulo : -1 ≤ u 0) (hvhi : v 0 ≤ 0) (huv : u 0 ≤ v 0) :
      segment ℝ u v ⊆ segment ℝ (planePoint (-1) 0) (planePoint 0 0) := by
    intro p hp
    have hpAxis : p 1 = 0 := by
      rw [segment_eq_image_lineMap] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      simp [AffineMap.lineMap_apply_module, hu0, hv0]
    have hpCoord : -1 ≤ p 0 ∧ p 0 ≤ 0 := by
      have hpBetween := coordinate_mem_Icc_of_mem_segment hp
      rw [min_eq_left huv, max_eq_right huv] at hpBetween
      exact ⟨hulo.trans hpBetween.1, hpBetween.2.trans hvhi⟩
    apply mem_segment_of_horizontal
    · simpa [planePoint] using hpAxis.symm
    · simpa [planePoint] using hpAxis.symm
    · simpa [planePoint] using hpCoord.1
    · simpa [planePoint] using hpCoord.2
  have right_subset_of_bounds {u v : Plane} (hu0 : u 1 = 0) (hv0 : v 1 = 0)
      (hu0c : 0 ≤ u 0) (hvhi : v 0 ≤ 1) (huv : u 0 ≤ v 0) :
      segment ℝ u v ⊆ segment ℝ (planePoint 0 0) (planePoint 1 0) := by
    intro p hp
    have hpAxis : p 1 = 0 := by
      rw [segment_eq_image_lineMap] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      simp [AffineMap.lineMap_apply_module, hu0, hv0]
    have hpCoord : 0 ≤ p 0 ∧ p 0 ≤ 1 := by
      have hpBetween := coordinate_mem_Icc_of_mem_segment hp
      rw [min_eq_left huv, max_eq_right huv] at hpBetween
      exact ⟨hu0c.trans hpBetween.1, hpBetween.2.trans hvhi⟩
    apply mem_segment_of_horizontal
    · simpa [planePoint] using hpAxis.symm
    · simpa [planePoint] using hpAxis.symm
    · simpa [planePoint] using hpCoord.1
    · simpa [planePoint] using hpCoord.2
  by_cases ha0 : a 0 ≤ 0
  · by_cases hb0 : b 0 ≤ 0
    · left
      change segment ℝ a b ⊆ _
      rcases le_total (a 0) (b 0) with hab0 | hba0
      · exact segment_subset_of_bounds haxis.1 haxis.2 haBounds.1 hb0 hab0
      · rw [segment_symm]
        exact segment_subset_of_bounds haxis.2 haxis.1 hbBounds.1 ha0 hba0
    · have hbpos : 0 < b 0 := lt_of_not_ge hb0
      have hcenterMem : planePoint 0 0 ∈ segment ℝ a b :=
        mem_segment_of_horizontal haxis.1 (by simpa [planePoint] using haxis.2)
          (by simpa [planePoint] using ha0) (by simpa [planePoint] using hbpos.le)
      rcases (hcenter.mem_edgeSegment_iff i).mp hcenterMem with haEq | hbEq
      · right; left
        change segment ℝ a b ⊆ _
        have haCoord : a 0 = 0 := by
          have := congrArg (fun p : Plane => p 0) haEq
          simpa [planePoint] using this.symm
        exact right_subset_of_bounds haxis.1 haxis.2 haCoord.ge hbBounds.2
          (by linarith)
      · have := congrArg (fun p : Plane => p 0) hbEq
        simp [planePoint] at this
        linarith
  · have hapos : 0 < a 0 := lt_of_not_ge ha0
    by_cases hb0 : b 0 ≤ 0
    · have hcenterMem : planePoint 0 0 ∈ segment ℝ a b := by
        rw [segment_symm]
        exact mem_segment_of_horizontal haxis.2 (by simpa [planePoint] using haxis.1)
          (by simpa [planePoint] using hb0) (by simpa [planePoint] using hapos.le)
      rcases (hcenter.mem_edgeSegment_iff i).mp hcenterMem with haEq | hbEq
      · have := congrArg (fun p : Plane => p 0) haEq
        simp [planePoint] at this
        linarith
      · right; left
        change segment ℝ a b ⊆ _
        have hbCoord : b 0 = 0 := by
          have := congrArg (fun p : Plane => p 0) hbEq
          simpa [planePoint] using this.symm
        rw [segment_symm]
        exact right_subset_of_bounds haxis.2 haxis.1 hbCoord.ge haBounds.2
          (by linarith)
    · right; left
      change segment ℝ a b ⊆ _
      rcases le_total (a 0) (b 0) with hab0 | hba0
      · exact right_subset_of_bounds haxis.1 haxis.2 hapos.le hbBounds.2 hab0
      · rw [segment_symm]
        exact right_subset_of_bounds haxis.2 haxis.1 (lt_of_not_ge hb0).le
          haBounds.2 hba0


theorem PolygonalCircle.exists_thinKite_image
    (K : PolygonalCircle) (δ : ℝ) (hδ : 0 < δ)
    (hbase : segment ℝ (planePoint (-1) 0) (planePoint 1 0) ⊆ K.carrier)
    (hleft : K.IsVertexPoint (planePoint (-1) 0))
    (hcenter : K.IsVertexPoint (planePoint 0 0))
    (hright : K.IsVertexPoint (planePoint 1 0))
    (htrace : K.carrier ∩ convexHull ℝ (Set.range kiteTrianglePosition) =
      segment ℝ (planePoint (-1) 0) (planePoint 1 0))
    (hfix : Set.EqOn (thinKiteAmbientHomeomorph δ hδ) id
      (K.carrier \ convexHull ℝ (Set.range kiteTrianglePosition))) :
    ∃ K' : PolygonalCircle,
      K'.carrier = thinKiteAmbientHomeomorph δ hδ '' K.carrier := by
  let h := thinKiteAmbientHomeomorph δ hδ
  have hleftFix : h (planePoint (-1) 0) = planePoint (-1) 0 := by
    have hm := thinKiteAmbientHomeomorph_leftSpoke δ hδ 0 (by simp)
    simpa [h, AffineMap.lineMap_apply_module] using hm
  have hrightFix : h (planePoint 1 0) = planePoint 1 0 := by
    have hm := thinKiteAmbientHomeomorph_rightSpoke δ hδ 0 (by simp)
    simpa [h, AffineMap.lineMap_apply_module] using hm
  have hedge : ∀ i : ZMod K.n,
      h '' K.edgeSegment i = segment ℝ (h (K.vertex i)) (h (K.vertex (i + 1))) := by
    intro i
    rcases K.edgeSegment_subset_normalized_baseHalf_or_disjoint
        hbase hleft hcenter hright i with hleftEdge | hrightEdge | hdisjoint
    · exact thinKiteAmbientHomeomorph_image_segment_of_endpoints_mem_leftSpoke
        δ hδ (hleftEdge (left_mem_segment ℝ _ _))
          (hleftEdge (right_mem_segment ℝ _ _))
    · exact thinKiteAmbientHomeomorph_image_segment_of_endpoints_mem_rightSpoke
        δ hδ (hrightEdge (left_mem_segment ℝ _ _))
          (hrightEdge (right_mem_segment ℝ _ _))
    · have heq : Set.EqOn h id (K.edgeSegment i) := by
        intro p hp
        by_cases hpTriangle : p ∈ convexHull ℝ (Set.range kiteTrianglePosition)
        · have hpBase : p ∈
              segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
            rw [← htrace]
            exact ⟨K.edgeSegment_subset_carrier i hp, hpTriangle⟩
          have hpNotOpen : p ∉
              openSegment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
            exact fun hpOpen => Set.disjoint_left.mp hdisjoint hp hpOpen
          have hpEndpoint : p = planePoint (-1) 0 ∨ p = planePoint 1 0 := by
            rw [← insert_endpoints_openSegment] at hpBase
            simp only [Set.mem_insert_iff] at hpBase
            rcases hpBase with hpLeft | hpRight | hpOpen
            · exact Or.inl hpLeft
            · exact Or.inr hpRight
            · exact False.elim (hpNotOpen hpOpen)
          rcases hpEndpoint with rfl | rfl
          · exact hleftFix
          · exact hrightFix
        · exact hfix ⟨K.edgeSegment_subset_carrier i hp, hpTriangle⟩
      have himage : h '' K.edgeSegment i = K.edgeSegment i := by
        apply Set.Subset.antisymm
        · rintro p ⟨q, hq, rfl⟩
          rw [heq hq]
          exact hq
        · intro p hp
          exact ⟨p, hp, by simpa using heq hp⟩
      rw [himage, heq (left_mem_segment ℝ _ _),
        heq (right_mem_segment ℝ _ _)]
      rfl
  exact ⟨K.mapHomeomorph h hedge, K.mapHomeomorph_carrier h hedge⟩

private theorem exists_pos_uniform_fintype {I : Type*} [Finite I] [Nonempty I]
    (P : I → ℝ → Prop)
    (hP : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → P i δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ δ : ℝ, 0 < δ → δ < ε → P i δ := by
  classical
  let := Fintype.ofFinite I
  let values : Finset ℝ := Finset.univ.image fun i => Classical.choose (hP i)
  have hvalues : values.Nonempty := by
    let i : I := Classical.choice inferInstance
    exact ⟨Classical.choose (hP i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let ε := values.min' hvalues
  have hε : 0 < ε := by
    have hmem : ε ∈ values := Finset.min'_mem values hvalues
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    rw [← hi]
    exact (Classical.choose_spec (hP i)).1
  refine ⟨ε, hε, ?_⟩
  intro i δ hδ hδε
  apply (Classical.choose_spec (hP i)).2 δ hδ
  exact hδε.trans_le (Finset.min'_le values
    (Classical.choose (hP i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))



theorem PolygonalCircle.exists_thinKite_fixing_outside_triangle
    (K : PolygonalCircle)
    (hleft : K.IsVertexPoint (planePoint (-1) 0))
    (hcenter : K.IsVertexPoint (planePoint 0 0))
    (hright : K.IsVertexPoint (planePoint 1 0))
    (htrace : K.carrier ∩ convexHull ℝ (Set.range kiteTrianglePosition) =
      segment ℝ (planePoint (-1) 0) (planePoint 1 0))
    (W : Set Plane) (hW : IsOpen W)
    (htriangleW : convexHull ℝ (Set.range kiteTrianglePosition) ⊆ W) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, thinKitePatch δ ⊆ W ∧
      Set.EqOn (thinKiteAmbientHomeomorph δ hδ) id
        (K.carrier \ convexHull ℝ (Set.range kiteTrianglePosition)) := by
  classical
  let openBase := openSegment ℝ (planePoint (-1) 0) (planePoint 1 0)
  let endpoints : Set Plane := {planePoint (-1) 0, planePoint 1 0}
  have hbaseTriangle : segment ℝ (planePoint (-1) 0) (planePoint 1 0) ⊆
      convexHull ℝ (Set.range kiteTrianglePosition) := by
    apply (convex_convexHull ℝ _).segment_subset
    · exact subset_convexHull ℝ _ ⟨0, by simp [kiteTrianglePosition]⟩
    · exact subset_convexHull ℝ _ ⟨1, by simp [kiteTrianglePosition]⟩
  let P : ZMod K.n → ℝ → Prop := fun i δ =>
    Disjoint (K.edgeSegment i) openBase →
      thinKitePatch δ ∩ K.edgeSegment i ⊆ endpoints
  have hlocal : ∀ i, ∃ ε : ℝ, 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → δ < ε → P i δ := by
    intro i
    by_cases hdisjoint : Disjoint (K.edgeSegment i) openBase
    swap
    · exact ⟨1, by norm_num, fun _ _ _ hd => False.elim (hdisjoint hd)⟩
    have hinter : K.edgeSegment i ∩
        convexHull ℝ (Set.range kiteTrianglePosition) ⊆ endpoints := by
      rintro p ⟨hpEdge, hpTriangle⟩
      have hpBase : p ∈ segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
        rw [← htrace]
        exact ⟨K.edgeSegment_subset_carrier i hpEdge, hpTriangle⟩
      have hpNotOpen : p ∉ openBase := fun hpOpen =>
        Set.disjoint_left.mp hdisjoint hpEdge hpOpen
      rw [← insert_endpoints_openSegment] at hpBase
      simp only [Set.mem_insert_iff] at hpBase
      rcases hpBase with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr hp
      · exact False.elim (hpNotOpen hp)
    have hleftEndpoint : planePoint (-1) 0 ∈ K.edgeSegment i →
        K.vertex i = planePoint (-1) 0 ∨ K.vertex (i + 1) = planePoint (-1) 0 := by
      intro hp
      rcases (hleft.mem_edgeSegment_iff i).mp hp with hp | hp
      · exact Or.inl hp.symm
      · exact Or.inr hp.symm
    have hrightEndpoint : planePoint 1 0 ∈ K.edgeSegment i →
        K.vertex i = planePoint 1 0 ∨ K.vertex (i + 1) = planePoint 1 0 := by
      intro hp
      rcases (hright.mem_edgeSegment_iff i).mp hp with hp | hp
      · exact Or.inl hp.symm
      · exact Or.inr hp.symm
    have hnotBoth : ¬(planePoint (-1) 0 ∈ K.edgeSegment i ∧
        planePoint 1 0 ∈ K.edgeSegment i) := by
      rintro ⟨hL, hR⟩
      have hcenterBase : planePoint 0 0 ∈ openBase := by
        change planePoint 0 0 ∈
          openSegment ℝ (planePoint (-1) 0) (planePoint 1 0)
        rw [openSegment_eq_image_lineMap]
        refine ⟨(1 : ℝ) / 2, by norm_num, ?_⟩
        ext j
        fin_cases j <;> simp [AffineMap.lineMap_apply_module, planePoint] ; norm_num
      have hcenterEdge : planePoint 0 0 ∈ K.edgeSegment i :=
        (convex_segment (𝕜 := ℝ) (K.vertex i) (K.vertex (i + 1))).segment_subset
          hL hR (openSegment_subset_segment ℝ _ _ hcenterBase)
      exact Set.disjoint_left.mp hdisjoint hcenterEdge hcenterBase
    obtain ⟨ε, hε, havoid⟩ :=
      exists_thinKitePatch_inter_segment_subset_baseEndpoints
        (K.adjacent_ne i) hinter hleftEndpoint hrightEndpoint hnotBoth
    exact ⟨ε, hε, fun δ hδ hδε _ => havoid δ hδ hδε⟩
  obtain ⟨εA, hεA, havoid⟩ := exists_pos_uniform_fintype P hlocal
  obtain ⟨εW, hεW, hpatchW⟩ :=
    exists_thinKitePatch_subset_open_normalized W hW htriangleW
  let δ := min εA εW / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδA : δ < εA := by
    dsimp [δ]
    nlinarith [min_le_left εA εW, lt_min hεA hεW]
  have hδW : δ < εW := by
    dsimp [δ]
    nlinarith [min_le_right εA εW, lt_min hεA hεW]
  refine ⟨δ, hδ, hpatchW δ hδ hδW, ?_⟩
  intro p hp
  obtain ⟨i, hpEdge⟩ := Set.mem_iUnion.mp hp.1
  have hdisjoint : Disjoint (K.edgeSegment i) openBase := by
    rcases K.edgeSegment_subset_normalized_baseHalf_or_disjoint
        (by
          intro q hq
          have : q ∈ K.carrier ∩
              convexHull ℝ (Set.range kiteTrianglePosition) := by
            rw [htrace]
            exact hq
          exact this.1)
        hleft hcenter hright i with hL | hR | hd
    · apply False.elim
      apply hp.2
      apply hbaseTriangle
      rw [baseSegment_eq_spokes]
      exact Or.inl (hL hpEdge)
    · apply False.elim
      apply hp.2
      apply hbaseTriangle
      rw [baseSegment_eq_spokes]
      right
      rw [segment_symm]
      exact hR hpEdge
    · exact hd
  apply thinKiteAmbientHomeomorph_eqOn_compl δ hδ
  intro hpPatch
  have hpEndpoint := havoid i δ hδ hδA hdisjoint ⟨hpPatch, hpEdge⟩
  rcases hpEndpoint with hpLeft | hpRight
  · apply hp.2
    rw [hpLeft]
    exact subset_convexHull ℝ _ ⟨0, by simp [kiteTrianglePosition]⟩
  · apply hp.2
    rw [hpRight]
    exact subset_convexHull ℝ _ ⟨1, by simp [kiteTrianglePosition]⟩


theorem TriangleMesh.exists_edgeNeighbor_of_polygonalDisk (M : TriangleMesh)
    (J : PolygonalCircle) (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T : M.Triangle) (hmore : 1 < M.triangles.card) :
    ∃ U : M.Triangle, T.1 ≠ U.1 ∧ M.AreEdgeNeighbors T.1 U.1 := by
  by_contra hexists
  have hNoNeighbor {u : Finset M.Vertex} (hu : u ∈ M.triangles) (hne : T.1 ≠ u) :
      ¬M.AreEdgeNeighbors T.1 u := by
    intro hneighbor
    exact hexists ⟨⟨u, hu⟩, hne, hneighbor⟩
  have hAllBoundary : ∀ e ∈ M.triangleEdges T.1, M.IsBoundaryEdge e := by
    intro e he
    have heData := Finset.mem_powersetCard.mp he
    have heEdges : e ∈ M.edges := by
      apply Finset.mem_biUnion.mpr
      exact ⟨T.1, T.2, Finset.mem_powersetCard.mpr heData⟩
    have hincident : M.incidentTriangles e = {T.1} := by
      ext u
      constructor
      · intro hu
        have huData := M.mem_incidentTriangles_iff.mp hu
        rw [Finset.mem_singleton]
        by_contra hne
        exact hNoNeighbor huData.1 (fun h => hne h.symm)
          ⟨e, heData.2, heData.1, huData.2⟩
      · intro hu
        rw [Finset.mem_singleton] at hu
        subst u
        exact M.mem_incidentTriangles_iff.mpr ⟨T.2, heData.1⟩
    exact ⟨heEdges, by rw [hincident]; simp⟩
  have hfrontierTriangle : frontier (M.triangleCarrier T.1) ⊆
      frontier M.toPlaneComplex.support := by
    intro p hp
    obtain ⟨e, hecard, heT, hpEdge⟩ := M.exists_edge_of_mem_frontier_triangle T.2 hp
    have heTriangle : e ∈ M.triangleEdges T.1 :=
      Finset.mem_powersetCard.mpr ⟨heT, hecard⟩
    exact M.boundaryEdgeCarrier_subset_frontier (hAllBoundary e heTriangle) hpEdge
  have hfrontierCarrier : frontier (M.triangleCarrier T.1) ⊆ J.carrier := by
    rw [← J.frontier_closedRegion, ← hsupport]
    exact hfrontierTriangle
  have htriangleSubset : M.triangleCarrier T.1 ⊆ M.toPlaneComplex.support := by
    rw [M.toPlaneComplex_support]
    exact Set.subset_iUnion_of_subset T.1
      (Set.subset_iUnion_of_subset T.2 (by rfl))
  have hInteriorSubset : interior (M.triangleCarrier T.1) ⊆ J.interiorRegion := by
    rw [← J.interior_closedRegion, ← hsupport]
    exact interior_mono htriangleSubset
  have hCarrierClosed : IsClosed (M.triangleCarrier T.1) :=
    (T.1.finite_toSet.image M.position).isClosed_convexHull ℝ
  have hcover : J.interiorRegion ⊆
      interior (M.triangleCarrier T.1) ∪ (M.triangleCarrier T.1)ᶜ := by
    intro p hp
    by_cases hpT : p ∈ M.triangleCarrier T.1
    · left
      exact (mem_interior_iff_notMem_frontier hpT).mpr fun hpFrontier =>
        (show p ∈ J.carrierᶜ by
          rw [← J.interior_union_exterior]
          exact Or.inl hp) (hfrontierCarrier hpFrontier)
    · exact Or.inr hpT
  have hdisjoint : Disjoint (interior (M.triangleCarrier T.1))
      (M.triangleCarrier T.1)ᶜ := by
    rw [Set.disjoint_left]
    intro p hpInterior hpCompl
    exact hpCompl (interior_subset hpInterior)
  obtain ⟨p, hpT⟩ := M.interior_triangleCarrier_nonempty T
  have hpInside := hInteriorSubset hpT
  have hallInside : J.interiorRegion ⊆ interior (M.triangleCarrier T.1) :=
    J.isConnected_interiorRegion.isPreconnected.subset_left_of_subset_union
      isOpen_interior hCarrierClosed.isOpen_compl hdisjoint hcover ⟨p, hpInside, hpT⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hmore
  let u := if haT : a = T.1 then b else a
  have hu : u ∈ M.triangles := by
    dsimp [u]
    split_ifs with haT
    · exact hb
    · exact ha
  have hune : T.1 ≠ u := by
    dsimp [u]
    split_ifs with haT
    · exact fun h => hab (haT.trans h)
    · exact fun h => haT h.symm
  let U : M.Triangle := ⟨u, hu⟩
  obtain ⟨q, hqU⟩ := M.interior_triangleCarrier_nonempty U
  have hUCarrierSubset : M.triangleCarrier U.1 ⊆ M.toPlaneComplex.support := by
    rw [M.toPlaneComplex_support]
    exact Set.subset_iUnion_of_subset U.1
      (Set.subset_iUnion_of_subset U.2 (by rfl))
  have hqInside : q ∈ J.interiorRegion := by
    rw [← J.interior_closedRegion, ← hsupport]
    exact interior_mono hUCarrierSubset hqU
  exact Set.disjoint_left.mp (M.disjoint_interior_triangleCarrier hune)
    (hallInside hqInside) hqU



theorem TriangleMesh.exists_carrier_not_mem_triangleCarrier_of_polygonalDisk
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T : M.Triangle) (hmore : 1 < M.triangles.card) :
    ∃ p ∈ J.carrier, p ∉ M.triangleCarrier T.1 := by
  obtain ⟨U, hTU, -⟩ := M.exists_edgeNeighbor_of_polygonalDisk J hsupport T hmore
  have hsupportNotSubset :
      ¬M.toPlaneComplex.support ⊆ M.triangleCarrier T.1 := by
    intro hall
    have hUCarrierSubset : M.triangleCarrier U.1 ⊆ M.toPlaneComplex.support := by
      rw [M.toPlaneComplex_support]
      exact Set.subset_iUnion_of_subset U.1
        (Set.subset_iUnion_of_subset U.2 (by rfl))
    have hUInteriorSubset :
        interior (M.triangleCarrier U.1) ⊆ M.triangleCarrier T.1 :=
      interior_subset.trans (hUCarrierSubset.trans hall)
    have hUInteriorSubsetInterior :
        interior (M.triangleCarrier U.1) ⊆ interior (M.triangleCarrier T.1) :=
      interior_maximal hUInteriorSubset isOpen_interior
    obtain ⟨p, hpU⟩ := M.interior_triangleCarrier_nonempty U
    exact Set.disjoint_left.mp (M.disjoint_interior_triangleCarrier hTU)
      (hUInteriorSubsetInterior hpU) hpU
  obtain ⟨p, hpSupport, hpT⟩ := Set.not_subset.mp hsupportNotSubset
  have hTClosed : IsClosed (M.triangleCarrier T.1) :=
    (T.1.finite_toSet.image M.position).isClosed_convexHull ℝ
  obtain ⟨f, u, hfT, hufp⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (M.position '' (T.1 : Set M.Vertex))) hTClosed hpT
  obtain ⟨q, hqSupport, hqMax⟩ :=
    M.toPlaneComplex.isCompact_support.exists_isMaxOn
      ⟨p, hpSupport⟩ f.continuous.continuousOn
  have hqT : q ∉ M.triangleCarrier T.1 := by
    intro hqT
    have := hfT q hqT
    have hpq := hqMax hpSupport
    change f p ≤ f q at hpq
    linarith
  have hfne : f ≠ 0 := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [M.card_triangle T.1 T.2]; omega)
    have hvT : M.position v ∈ M.triangleCarrier T.1 :=
      subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    intro hfzero
    have hleft := hfT (M.position v) hvT
    rw [hfzero] at hleft hufp
    simp only [zero_apply] at hleft hufp
    linarith
  have hqFrontier : q ∈ frontier M.toPlaneComplex.support := by
    apply (mem_frontier_iff_notMem_interior hqSupport).mpr
    intro hqInterior
    obtain ⟨y, hy⟩ : ∃ y : Plane, f y ≠ 0 := by
      by_contra h
      push Not at h
      apply hfne
      ext y
      simpa using h y
    let d : Plane := if 0 < f y then y else -y
    have hfd : 0 < f d := by
      dsimp [d]
      split_ifs with hypos
      · exact hypos
      · simp only [map_neg, Left.neg_pos_iff]
        exact lt_of_le_of_ne (le_of_not_gt hypos) hy
    have hdne : d ≠ 0 := by
      intro hd
      rw [hd] at hfd
      simp at hfd
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hqInterior)
    let δ : ℝ := ε / (2 * ‖d‖)
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    let z : Plane := q + δ • d
    have hzBall : z ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖q + δ • d - q‖ < ε
      rw [add_sub_cancel_left]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      dsimp [δ]
      have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hdne
      field_simp
      linarith
    have hzSupport : z ∈ M.toPlaneComplex.support := hball hzBall
    have hzGreater : f q < f z := by
      dsimp [z]
      rw [map_add, map_smul]
      change f q < f q + δ * f d
      nlinarith
    exact (not_lt_of_ge (hqMax hzSupport)) hzGreater
  refine ⟨q, ?_, hqT⟩
  rw [hsupport, J.frontier_closedRegion] at hqFrontier
  exact hqFrontier



theorem TriangleMesh.exists_freeTriangle_with_neighbor_of_polygonalDisk
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (hmore : 1 < M.triangles.card) :
    ∃ T U : M.Triangle, M.IsFreeTriangle T.1 ∧ T.1 ≠ U.1 ∧
      M.AreEdgeNeighbors T.1 U.1 := by
  have hne : M.triangles.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t, htFree⟩ := M.exists_free_triangle_of_triangles_nonempty hne
  let T : M.Triangle := ⟨t, htFree.1⟩
  obtain ⟨U, hTU, hneighbor⟩ :=
    M.exists_edgeNeighbor_of_polygonalDisk J hsupport T hmore
  exact ⟨T, U, htFree, hTU, hneighbor⟩



theorem TriangleMesh.exists_two_freeTriangles_of_polygonalDisk
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (hmore : 1 < M.triangles.card) :
    ∃ T U : M.Triangle,
      T.1 ≠ U.1 ∧ M.IsFreeTriangle T.1 ∧ M.IsFreeTriangle U.1 := by
  obtain ⟨T, -, hTfree, -, -⟩ :=
    M.exists_freeTriangle_with_neighbor_of_polygonalDisk J hsupport hmore
  obtain ⟨q, hqCarrier, hqT⟩ :=
    M.exists_carrier_not_mem_triangleCarrier_of_polygonalDisk J hsupport T hmore
  have hqClosure : q ∈ closure (J.carrier \ Set.range M.position) :=
    J.carrier_subset_closure_sdiff_finite (Set.finite_range M.position) hqCarrier
  have hTClosed : IsClosed (M.triangleCarrier T.1) :=
    (T.1.finite_toSet.image M.position).isClosed_convexHull ℝ
  obtain ⟨r, hrT, hrCarrier, hrNotVertex⟩ :=
    (mem_closure_iff.mp hqClosure) (M.triangleCarrier T.1)ᶜ
      hTClosed.isOpen_compl hqT
  have hrFrontier : r ∈ frontier M.toPlaneComplex.support := by
    rw [hsupport, J.frontier_closedRegion]
    exact hrCarrier
  have hrv : ∀ v : M.Vertex, r ≠ M.position v := by
    intro v hrv
    apply hrNotVertex
    exact ⟨v, hrv.symm⟩
  obtain ⟨u, hu, e, heBoundary, heu, hre⟩ :=
    M.exists_boundaryEdge_through_frontier_point hrFrontier hrv
  let U : M.Triangle := ⟨u, hu⟩
  have hTU : T.1 ≠ U.1 := by
    intro h
    apply hrT
    apply convexHull_mono (Set.image_mono ?_) hre
    intro v hv
    rw [h]
    exact heu hv
  exact ⟨T, U, hTU, hTfree, hu, e, heBoundary, heu⟩


theorem TriangleMesh.cuttingDiagonals_interior_of_polygonalDisk
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T : M.Triangle) {a b v : M.Vertex}
    (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (htriangle : T.1 = {a, b, v})
    (hboundary : M.boundaryEdges T.1 = {{a, b}}) :
    (convexHull ℝ (M.position '' (({a, v} : Finset M.Vertex) : Set M.Vertex)) \
        (M.position '' (({a, v} : Finset M.Vertex) : Set M.Vertex)) ⊆ J.interiorRegion) ∧
      (convexHull ℝ (M.position '' (({b, v} : Finset M.Vertex) : Set M.Vertex)) \
        (M.position '' (({b, v} : Finset M.Vertex) : Set M.Vertex)) ⊆ J.interiorRegion) := by
  have havCard : ({a, v} : Finset M.Vertex).card = 2 := by simp [Ne.symm hva]
  have hbvCard : ({b, v} : Finset M.Vertex).card = 2 := by simp [Ne.symm hvb]
  have havT : ({a, v} : Finset M.Vertex) ⊆ T.1 := by
    rw [htriangle]
    simp
  have hbvT : ({b, v} : Finset M.Vertex) ⊆ T.1 := by
    rw [htriangle]
    simp
  have havNotBoundary : ¬M.IsBoundaryEdge {a, v} := by
    intro havBoundary
    have havMem : ({a, v} : Finset M.Vertex) ∈ M.boundaryEdges T.1 :=
      M.mem_boundaryEdges_iff.mpr ⟨havT, havCard, havBoundary⟩
    rw [hboundary, Finset.mem_singleton] at havMem
    have hs : ({a, v} : Set M.Vertex) = {a, b} := by
      simpa using congrArg (fun e : Finset M.Vertex => (e : Set M.Vertex)) havMem
    rw [Set.pair_eq_pair_iff] at hs
    exact hs.elim (fun h => hvb h.2) (fun h => hab h.1)
  have hbvNotBoundary : ¬M.IsBoundaryEdge {b, v} := by
    intro hbvBoundary
    have hbvMem : ({b, v} : Finset M.Vertex) ∈ M.boundaryEdges T.1 :=
      M.mem_boundaryEdges_iff.mpr ⟨hbvT, hbvCard, hbvBoundary⟩
    rw [hboundary, Finset.mem_singleton] at hbvMem
    have hs : ({b, v} : Set M.Vertex) = {a, b} := by
      simpa using congrArg (fun e : Finset M.Vertex => (e : Set M.Vertex)) hbvMem
    rw [Set.pair_eq_pair_iff] at hs
    exact hs.elim (fun h => hab h.1.symm) (fun h => hva h.2)
  constructor
  · rw [← J.interior_closedRegion, ← hsupport]
    exact M.edgeCarrier_diff_vertices_subset_interior_support
      T.2 havCard havT havNotBoundary
  · rw [← J.interior_closedRegion, ← hsupport]
    exact M.edgeCarrier_diff_vertices_subset_interior_support
      T.2 hbvCard hbvT hbvNotBoundary



theorem TriangleMesh.exists_realizedProperChords_of_badFreeTriangle
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T U : M.Triangle) (hfree : M.IsFreeTriangle T.1)
    (hne : T.1 ≠ U.1) (hneighbors : M.AreEdgeNeighbors T.1 U.1)
    (hnot : ¬M.HasNoIsolatedFrontierVertex T.1) :
    ∃ a b v : M.Vertex, ∃ Cav Cbv : J.ProperChord,
      T.1 = {a, b, v} ∧ M.boundaryEdges T.1 = {{a, b}} ∧
      Cav.P = M.position a ∧ Cav.Q = M.position v ∧
      Cbv.P = M.position b ∧ Cbv.Q = M.position v := by
  obtain ⟨a, b, v, hab, hva, hvb, htriangle, hboundary, hvFrontier⟩ :=
    M.exists_cutting_diagonal_configuration T U hfree hne hneighbors hnot
  obtain ⟨havInterior, hbvInterior⟩ :=
    M.cuttingDiagonals_interior_of_polygonalDisk J hsupport T hab hva hvb
      htriangle hboundary
  have habMem : ({a, b} : Finset M.Vertex) ∈ M.boundaryEdges T.1 := by
    rw [hboundary]
    simp
  have habBoundary := (M.mem_boundaryEdges_iff.mp habMem).2.2
  have haFrontier : M.position a ∈ frontier M.toPlaneComplex.support :=
    M.boundaryEdgeCarrier_subset_frontier habBoundary
      (subset_convexHull ℝ _ ⟨a, by simp, rfl⟩)
  have hbFrontier : M.position b ∈ frontier M.toPlaneComplex.support :=
    M.boundaryEdgeCarrier_subset_frontier habBoundary
      (subset_convexHull ℝ _ ⟨b, by simp, rfl⟩)
  have frontier_eq : frontier M.toPlaneComplex.support = J.carrier := by
    rw [hsupport, J.frontier_closedRegion]
  have havImage : M.position '' (({a, v} : Finset M.Vertex) : Set M.Vertex) =
      {M.position a, M.position v} := by
    ext p
    simp [eq_comm]
  have hbvImage : M.position '' (({b, v} : Finset M.Vertex) : Set M.Vertex) =
      {M.position b, M.position v} := by
    ext p
    simp [eq_comm]
  let Cav : J.ProperChord :=
    { P := M.position a
      Q := M.position v
      ne := M.position_injective.ne (Ne.symm hva)
      P_mem := frontier_eq ▸ haFrontier
      Q_mem := frontier_eq ▸ hvFrontier
      interior_subset := by
        rw [← convexHull_pair, ← havImage]
        exact havInterior }
  let Cbv : J.ProperChord :=
    { P := M.position b
      Q := M.position v
      ne := M.position_injective.ne (Ne.symm hvb)
      P_mem := frontier_eq ▸ hbFrontier
      Q_mem := frontier_eq ▸ hvFrontier
      interior_subset := by
        rw [← convexHull_pair, ← hbvImage]
        exact hbvInterior }
  exact ⟨a, b, v, Cav, Cbv, htriangle, hboundary, rfl, rfl, rfl, rfl⟩


theorem TriangleMesh.exists_meshCrosscut_of_badFreeTriangle
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T U : M.Triangle) (hfree : M.IsFreeTriangle T.1)
    (hne : T.1 ≠ U.1) (hneighbors : M.AreEdgeNeighbors T.1 U.1)
    (hnot : ¬M.HasNoIsolatedFrontierVertex T.1) :
    ∃ G : PolygonalTheta, Nonempty (G.MeshCrosscut M) := by
  obtain ⟨a, b, v, Cav, Cbv, htriangle, hboundary, hCavP, hCavQ, -, -⟩ :=
    M.exists_realizedProperChords_of_badFreeTriangle J hsupport T U hfree hne hneighbors hnot
  obtain ⟨G, hGcarrier, hGP, hGQ, hGB3⟩ := Cav.exists_polygonalTheta
  have hav : a ≠ v := by
    intro hav
    apply Cav.ne
    rw [hCavP, hCavQ, hav]
  have hedgeCard : ({a, v} : Finset M.Vertex).card = 2 := by
    simp [hav]
  have hedgeSubset : ({a, v} : Finset M.Vertex) ⊆ T.1 := by
    rw [htriangle]
    simp
  have hedgeMem : ({a, v} : Finset M.Vertex) ∈ M.edges := by
    apply Finset.mem_biUnion.mpr
    exact ⟨T.1, T.2, Finset.mem_powersetCard.mpr ⟨hedgeSubset, hedgeCard⟩⟩
  have hclosed : G.J12.closedRegion = J.closedRegion := by
    rw [G.J12.closedRegion_eq_union, J.closedRegion_eq_union]
    have hinter := (PolygonalCircle.regions_eq_of_carrier_eq hGcarrier).1
    rw [hinter, hGcarrier]
  have hchord : convexHull ℝ
      (M.position '' (({a, v} : Finset M.Vertex) : Set M.Vertex)) = G.B3 := by
    rw [show M.position '' (({a, v} : Finset M.Vertex) : Set M.Vertex) =
      {M.position a, M.position v} by ext p; simp [eq_comm]]
    rw [convexHull_pair, hGB3, hCavP, hCavQ]
  refine ⟨G, ⟨{
    support_eq := hsupport.trans hclosed.symm
    chordEdge := {a, v}
    chordEdge_mem := hedgeMem
    chordVertices := by
      rw [show M.position '' (({a, v} : Finset M.Vertex) : Set M.Vertex) =
        {M.position a, M.position v} by ext p; simp [eq_comm]]
      rw [hGP, hGQ, hCavP, hCavQ]
    chordCarrier := hchord }⟩⟩



noncomputable def TriangleMesh.twoEdgeFreeBaseChord
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k) :
    J.ProperChord where
  P := M.freeTriangleOrder T k 0
  Q := M.freeTriangleOrder T k 1
  ne := (M.freeTriangleOrder_affineIndependent T k).injective.ne (by decide)
  P_mem := by
    rw [← J.frontier_closedRegion, ← hsupport]
    have hp : M.freeTriangleOrder T k 0 ∈
        frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 := by
      rw [hfree]
      exact Or.inl (left_mem_segment ℝ _ _)
    exact hp.1
  Q_mem := by
    rw [← J.frontier_closedRegion, ← hsupport]
    have hq : M.freeTriangleOrder T k 1 ∈
        frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 := by
      rw [hfree]
      exact Or.inr (left_mem_segment ℝ _ _)
    exact hq.1
  interior_subset := by
    intro p hp
    have hpTriangle : p ∈ M.triangleCarrier T.1 := by
      have hpBase : p ∈ convexHull ℝ
          (M.position '' (M.freeTriangleBaseEdge T k : Set M.Vertex)) := by
        rw [M.freeTriangleBaseEdge_carrier T k]
        exact hp.1
      exact convexHull_mono (Set.image_mono (M.freeTriangleBaseEdge_subset T k)) hpBase
    have hpNotApex : p ∉
        segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
          segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) :=
      fun hpApex => Set.disjoint_left.mp
        (M.freeTriangleBase_diff_endpoints_disjoint_apexEdges T k) hp hpApex
    have hpNotCarrier : p ∉ J.carrier := by
      intro hpCarrier
      have hpFrontier : p ∈ frontier M.toPlaneComplex.support := by
        rw [hsupport, J.frontier_closedRegion]
        exact hpCarrier
      exact hpNotApex (hfree ▸ ⟨hpFrontier, hpTriangle⟩)
    have hpClosed : p ∈ J.closedRegion := by
      rw [← hsupport, M.toPlaneComplex_support]
      exact Set.mem_iUnion_of_mem T.1
        (Set.mem_iUnion_of_mem T.2 hpTriangle)
    rw [J.closedRegion_eq_union] at hpClosed
    exact hpClosed.resolve_right hpNotCarrier

 
theorem TriangleMesh.exists_meshCrosscut_of_twoEdgeFreeTriangle
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k) :
    ∃ G : PolygonalTheta, ∃ C : G.MeshCrosscut M,
      C.chordEdge = M.freeTriangleBaseEdge T k := by
  let C := M.twoEdgeFreeBaseChord J hsupport T k hfree
  obtain ⟨G, hGcarrier, hGP, hGQ, hGB3⟩ := C.exists_polygonalTheta
  have hclosed : G.J12.closedRegion = J.closedRegion := by
    rw [G.J12.closedRegion_eq_union, J.closedRegion_eq_union]
    have hinter := (PolygonalCircle.regions_eq_of_carrier_eq hGcarrier).1
    rw [hinter, hGcarrier]
  refine ⟨G, {
    support_eq := hsupport.trans hclosed.symm
    chordEdge := M.freeTriangleBaseEdge T k
    chordEdge_mem := M.freeTriangleBaseEdge_mem_edges T k
    chordVertices := by
      rw [M.image_freeTriangleBaseEdge T k, hGP, hGQ]
      rfl
    chordCarrier := by
      rw [M.freeTriangleBaseEdge_carrier T k, hGB3]
      rfl }, rfl⟩

 
theorem TriangleMesh.isBoundaryEdge_freeTriangleBaseEdge_of_oneEdgeFree
    (M : TriangleMesh) (T : M.Triangle) (k : Fin 3)
    (hfree : M.IsOneEdgeFreeTriangle T k) :
    M.IsBoundaryEdge (M.freeTriangleBaseEdge T k) := by
  let e := M.freeTriangleBaseEdge T k
  obtain ⟨p, hpEdge, hpv⟩ := M.exists_nonvertex_mem_edgeCarrier
    (M.freeTriangleBaseEdge_card T k)
  have hpBase : p ∈ segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 1) := by
    rwa [← M.freeTriangleBaseEdge_carrier T k]
  have hpTrace : p ∈ frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 := by
    rw [hfree]
    exact hpBase
  obtain ⟨d, hdBoundary, hpd⟩ :=
    (M.mem_frontier_iff_exists_boundaryEdge_of_nonvertex hpv).mp hpTrace.1
  have hed : e = d := M.edge_eq_of_nonvertex_mem_edgeCarriers
    (M.freeTriangleBaseEdge_mem_edges T k) hdBoundary.1 hpEdge hpd hpv
  change M.IsBoundaryEdge e
  rw [hed]
  exact hdBoundary

private theorem TriangleMesh.not_isBoundaryEdge_freeTriangleApexEdge0_of_oneEdgeFree
    (M : TriangleMesh) (T : M.Triangle) (k : Fin 3)
    (hfree : M.IsOneEdgeFreeTriangle T k) :
    ¬M.IsBoundaryEdge (M.freeTriangleApexEdge0 T k) := by
  intro hedgeBoundary
  obtain ⟨p, hpEdge, hpv⟩ := M.exists_nonvertex_mem_edgeCarrier
    (M.freeTriangleApexEdge0_card T k)
  have hpApex : p ∈ segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 2) := by
    rwa [← M.freeTriangleApexEdge0_carrier T k]
  have hpFrontier := M.mem_frontier_of_mem_boundaryEdge hedgeBoundary hpEdge hpv
  have hpTriangle : p ∈ M.triangleCarrier T.1 :=
    convexHull_mono (Set.image_mono (M.freeTriangleApexEdge0_subset T k)) hpEdge
  have hpBase : p ∈ segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 1) := hfree ▸ ⟨hpFrontier, hpTriangle⟩
  have hpEnds : p ∉ ({M.freeTriangleOrder T k 0,
      M.freeTriangleOrder T k 1} : Set Plane) := by
    rintro (hp0 | hp1)
    · exact hpv (M.orderedVertex T ((Equiv.swap 2 k) 0)) hp0
    · exact hpv (M.orderedVertex T ((Equiv.swap 2 k) 1)) hp1
  exact Set.disjoint_left.mp
    (M.freeTriangleBase_diff_endpoints_disjoint_apexEdges T k)
    ⟨hpBase, hpEnds⟩ (Or.inl hpApex)

private theorem TriangleMesh.not_isBoundaryEdge_freeTriangleApexEdge1_of_oneEdgeFree
    (M : TriangleMesh) (T : M.Triangle) (k : Fin 3)
    (hfree : M.IsOneEdgeFreeTriangle T k) :
    ¬M.IsBoundaryEdge (M.freeTriangleApexEdge1 T k) := by
  intro hedgeBoundary
  obtain ⟨p, hpEdge, hpv⟩ := M.exists_nonvertex_mem_edgeCarrier
    (M.freeTriangleApexEdge1_card T k)
  have hpApex : p ∈ segment ℝ (M.freeTriangleOrder T k 1)
      (M.freeTriangleOrder T k 2) := by
    rwa [← M.freeTriangleApexEdge1_carrier T k]
  have hpFrontier := M.mem_frontier_of_mem_boundaryEdge hedgeBoundary hpEdge hpv
  have hpTriangle : p ∈ M.triangleCarrier T.1 :=
    convexHull_mono (Set.image_mono (M.freeTriangleApexEdge1_subset T k)) hpEdge
  have hpBase : p ∈ segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 1) := hfree ▸ ⟨hpFrontier, hpTriangle⟩
  have hpEnds : p ∉ ({M.freeTriangleOrder T k 0,
      M.freeTriangleOrder T k 1} : Set Plane) := by
    rintro (hp0 | hp1)
    · exact hpv (M.orderedVertex T ((Equiv.swap 2 k) 0)) hp0
    · exact hpv (M.orderedVertex T ((Equiv.swap 2 k) 1)) hp1
  exact Set.disjoint_left.mp
    (M.freeTriangleBase_diff_endpoints_disjoint_apexEdges T k)
    ⟨hpBase, hpEnds⟩ (Or.inr hpApex)

 
theorem TriangleMesh.edgeCarrier_subset_eraseTriangle_support_of_not_boundary
    (M : TriangleMesh) (T : M.Triangle) {e : Finset M.Vertex}
    (hecard : e.card = 2) (heT : e ⊆ T.1) (heNotBoundary : ¬M.IsBoundaryEdge e) :
    convexHull ℝ (M.position '' (e : Set M.Vertex)) ⊆
      (M.eraseTriangle T.1).toPlaneComplex.support := by
  have hcard := M.card_incidentTriangles_eq_two_of_not_boundary
    T.2 hecard heT heNotBoundary
  have hTmem : T.1 ∈ M.incidentTriangles e :=
    M.mem_incidentTriangles_iff.mpr ⟨T.2, heT⟩
  have hother : ∃ u ∈ M.incidentTriangles e, u ≠ T.1 := by
    by_contra h
    push Not at h
    have hsingle : M.incidentTriangles e = {T.1} := by
      ext u
      constructor
      · exact fun hu => Finset.mem_singleton.mpr (h u hu)
      · intro hu
        rw [Finset.mem_singleton.mp hu]
        exact hTmem
    rw [hsingle] at hcard
    simp at hcard
  obtain ⟨u, hu, huT⟩ := hother
  have huData := M.mem_incidentTriangles_iff.mp hu
  rw [TriangleMesh.toPlaneComplex_support]
  exact Set.subset_iUnion_of_subset u <| Set.subset_iUnion_of_subset
    (Finset.mem_erase.mpr ⟨huT, huData.1⟩)
      (convexHull_mono (Set.image_mono huData.2))



theorem TriangleMesh.eraseTriangle_support_inter_triangleCarrier_of_oneEdgeFree
    (M : TriangleMesh) (T : M.Triangle) (k : Fin 3)
    (hfree : M.IsOneEdgeFreeTriangle T k) :
    (M.eraseTriangle T.1).toPlaneComplex.support ∩ M.triangleCarrier T.1 =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
        segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) := by
  let e0 := M.freeTriangleApexEdge0 T k
  let e1 := M.freeTriangleApexEdge1 T k
  have hbaseBoundary := M.isBoundaryEdge_freeTriangleBaseEdge_of_oneEdgeFree T k hfree
  have he0Not := M.not_isBoundaryEdge_freeTriangleApexEdge0_of_oneEdgeFree T k hfree
  have he1Not := M.not_isBoundaryEdge_freeTriangleApexEdge1_of_oneEdgeFree T k hfree
  apply Set.Subset.antisymm
  · rintro p ⟨hpErase, hpT⟩
    rw [TriangleMesh.toPlaneComplex_support] at hpErase
    simp only [TriangleMesh.eraseTriangle_triangles, Set.mem_iUnion] at hpErase
    obtain ⟨u, hu, hpU⟩ := hpErase
    have huData := Finset.mem_erase.mp hu
    let U : M.Triangle := ⟨u, huData.2⟩
    let e : Finset M.Vertex := T.1 ∩ U.1
    have hpInter : p ∈ convexHull ℝ (M.position '' (e : Set M.Vertex)) := by
      rw [show e = T.1 ∩ U.1 by rfl, ← M.triangle_inter T.1 T.2 U.1 U.2]
      exact ⟨hpT, hpU⟩
    have heCardLe : e.card ≤ 2 := by
      have hesub : e ⊆ T.1 := by
        intro v hv
        exact Finset.inter_subset_left hv
      have hle : e.card ≤ T.1.card := Finset.card_le_card hesub
      rw [M.card_triangle T.1 T.2] at hle
      by_contra h
      have heCard : e.card = 3 := by omega
      have heT : e = T.1 := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_left (by rw [heCard, M.card_triangle T.1 T.2])
      have hsub : T.1 ⊆ U.1 := by
        rw [← heT]
        exact Finset.inter_subset_right
      have hTU : T.1 = U.1 := Finset.eq_of_subset_of_card_le hsub (by
        rw [M.card_triangle T.1 T.2, M.card_triangle U.1 U.2])
      exact huData.1 hTU.symm
    have heNonempty : e.Nonempty := by
      by_contra h
      have heEmpty := Finset.not_nonempty_iff_eq_empty.mp h
      rw [heEmpty] at hpInter
      simp at hpInter
    have heCardCases : e.card = 1 ∨ e.card = 2 := by
      have hpos := Finset.card_pos.mpr heNonempty
      omega
    rcases heCardCases with heCard | heCard
    · obtain ⟨v, heq⟩ := Finset.card_eq_one.mp heCard
      have hpv : p = M.position v := by
        rw [heq] at hpInter
        simpa using hpInter
      have hvT : v ∈ T.1 := by
        have hvE : v ∈ e := by rw [heq]; simp
        exact Finset.inter_subset_left hvE
      rw [hpv]
      exact M.triangleVertex_mem_freeTriangleApexEdges T k hvT
    · have heTriangle : e ∈ M.triangleEdges T.1 :=
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, heCard⟩
      have heNotBoundary : ¬M.IsBoundaryEdge e := by
        intro heBoundary
        have hTinc : T.1 ∈ M.incidentTriangles e :=
          M.mem_incidentTriangles_iff.mpr ⟨T.2, Finset.inter_subset_left⟩
        have hUinc : U.1 ∈ M.incidentTriangles e :=
          M.mem_incidentTriangles_iff.mpr ⟨U.2, Finset.inter_subset_right⟩
        have htwo : 1 < (M.incidentTriangles e).card :=
          Finset.one_lt_card.mpr ⟨T.1, hTinc, U.1, hUinc, huData.1.symm⟩
        rw [heBoundary.2] at htwo
        omega
      rw [M.triangleEdges_eq_freeTriangleEdges T k] at heTriangle
      simp only [Finset.mem_insert, Finset.mem_singleton] at heTriangle
      rcases heTriangle with heBase | he0 | he1
      · exact False.elim <| heNotBoundary (heBase ▸ hbaseBoundary)
      · left
        rw [← M.freeTriangleApexEdge0_carrier T k, ← he0]
        exact hpInter
      · right
        rw [← M.freeTriangleApexEdge1_carrier T k, ← he1]
        exact hpInter
  · rintro p (hp0 | hp1)
    · have hpEdge : p ∈ convexHull ℝ
          (M.position '' (M.freeTriangleApexEdge0 T k : Set M.Vertex)) := by
        rwa [M.freeTriangleApexEdge0_carrier T k]
      exact ⟨M.edgeCarrier_subset_eraseTriangle_support_of_not_boundary T
          (M.freeTriangleApexEdge0_card T k)
          (M.freeTriangleApexEdge0_subset T k) he0Not hpEdge,
        convexHull_mono (Set.image_mono (M.freeTriangleApexEdge0_subset T k)) hpEdge⟩
    · have hpEdge : p ∈ convexHull ℝ
          (M.position '' (M.freeTriangleApexEdge1 T k : Set M.Vertex)) := by
        rwa [M.freeTriangleApexEdge1_carrier T k]
      exact ⟨M.edgeCarrier_subset_eraseTriangle_support_of_not_boundary T
          (M.freeTriangleApexEdge1_card T k)
          (M.freeTriangleApexEdge1_subset T k) he1Not hpEdge,
        convexHull_mono (Set.image_mono (M.freeTriangleApexEdge1_subset T k)) hpEdge⟩

 
theorem TriangleMesh.frontier_eraseTriangle_support_of_oneEdgeFree
    (M : TriangleMesh) (T : M.Triangle) (k : Fin 3)
    (hfree : M.IsOneEdgeFreeTriangle T k) :
    frontier (M.eraseTriangle T.1).toPlaneComplex.support =
      (frontier M.toPlaneComplex.support \ M.triangleCarrier T.1) ∪
        (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
          segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) := by
  rw [M.frontier_eraseTriangle_support T,
    M.eraseTriangle_support_inter_triangleCarrier_of_oneEdgeFree T k hfree]

 
theorem TriangleMesh.frontier_eq_outside_triangle_union_base_of_oneEdgeFree
    (M : TriangleMesh) (T : M.Triangle) (k : Fin 3)
    (hfree : M.IsOneEdgeFreeTriangle T k) :
    frontier M.toPlaneComplex.support =
      (frontier M.toPlaneComplex.support \ M.triangleCarrier T.1) ∪
        segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
  apply Set.Subset.antisymm
  · intro p hp
    by_cases hpT : p ∈ M.triangleCarrier T.1
    · exact Or.inr (hfree ▸ ⟨hp, hpT⟩)
    · exact Or.inl ⟨hp, hpT⟩
  · rintro p (hp | hp)
    · exact hp.1
    · exact (hfree.symm ▸ hp).1



theorem TriangleMesh.frontier_eq_outside_triangle_union_apex_of_twoEdgeFree
    (M : TriangleMesh) (T : M.Triangle) (k : Fin 3)
    (hfree : M.IsTwoEdgeFreeTriangle T k) :
    frontier M.toPlaneComplex.support =
      (frontier M.toPlaneComplex.support \ M.triangleCarrier T.1) ∪
        (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
          segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) := by
  apply Set.Subset.antisymm
  · intro p hp
    by_cases hpT : p ∈ M.triangleCarrier T.1
    · exact Or.inr (hfree ▸ ⟨hp, hpT⟩)
    · exact Or.inl ⟨hp, hpT⟩
  · rintro p (hp | hp)
    · exact hp.1
    · exact (hfree.symm ▸ hp).1



theorem TriangleMesh.image_frontier_eq_eraseTriangle_frontier_of_oneEdgeFree
    (M : TriangleMesh) (T : M.Triangle) (k : Fin 3)
    (hfree : M.IsOneEdgeFreeTriangle T k) (g : Plane ≃ₜ Plane)
    (hfix : Set.EqOn g id
      (frontier M.toPlaneComplex.support \ M.triangleCarrier T.1))
    (hmove : g '' segment ℝ (M.freeTriangleOrder T k 0)
        (M.freeTriangleOrder T k 1) =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
        segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) :
    g '' frontier M.toPlaneComplex.support =
      frontier (M.eraseTriangle T.1).toPlaneComplex.support := by
  rw [M.frontier_eq_outside_triangle_union_base_of_oneEdgeFree T k hfree,
    Set.image_union, hmove,
    M.frontier_eraseTriangle_support_of_oneEdgeFree T k hfree]
  congr 1
  apply Set.Subset.antisymm
  · rintro p ⟨q, hq, rfl⟩
    rw [hfix hq]
    exact hq
  · intro p hp
    exact ⟨p, hp, hfix hp⟩


namespace PolygonalTheta.MeshCrosscut

variable {G : PolygonalTheta} {M : TriangleMesh} (C : G.MeshCrosscut M)



theorem side13Mesh_support_eq_triangleCarrier_of_twoEdgeFree
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k)
    (hbase : G.B3 = segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 1))
    (hT13 : T.1 ∈ C.side13Mesh.triangles) :
    C.side13Mesh.toPlaneComplex.support = M.triangleCarrier T.1 := by
  have htriangleSubset : M.triangleCarrier T.1 ⊆
      C.side13Mesh.toPlaneComplex.support := by
    rw [TriangleMesh.toPlaneComplex_support]
    exact Set.subset_iUnion_of_subset T.1
      (Set.subset_iUnion_of_subset hT13 subset_rfl)
  have hsideInterior : G.J13.interiorRegion ⊆
      interior (M.triangleCarrier T.1) := by
    have hcover : G.J13.interiorRegion ⊆
        interior (M.triangleCarrier T.1) ∪ (M.triangleCarrier T.1)ᶜ := by
      intro p hp13
      by_cases hpT : p ∈ M.triangleCarrier T.1
      · left
        apply (mem_interior_iff_notMem_frontier hpT).mpr
        intro hpFrontier
        rcases M.frontier_triangleCarrier_subset_freeTriangleEdges T k hpFrontier with
          hpBase | hpApex
        · have hpB3 : p ∈ G.B3 := by rwa [hbase]
          have hpCarrier13 : p ∈ G.J13.carrier := by
            rw [G.carrier13]
            exact Or.inr hpB3
          have hpCompl13 : p ∈ G.J13.carrierᶜ := by
            rw [← G.J13.interior_union_exterior]
            exact Or.inl hp13
          exact hpCompl13 hpCarrier13
        · have hpOld : p ∈ frontier M.toPlaneComplex.support :=
            (hfree.symm ▸ hpApex).1
          have hpCarrier12 : p ∈ G.J12.carrier := by
            rwa [C.support_eq, G.J12.frontier_closedRegion] at hpOld
          have hpInterior12 := G.interior13_subset_interior12 hp13
          have hpCompl12 : p ∈ G.J12.carrierᶜ := by
            rw [← G.J12.interior_union_exterior]
            exact Or.inl hpInterior12
          exact hpCompl12 hpCarrier12
      · exact Or.inr hpT
    have hclosed : IsClosed (M.triangleCarrier T.1) :=
      (T.1.finite_toSet.image M.position).isClosed_convexHull ℝ
    have hdisjoint : Disjoint (interior (M.triangleCarrier T.1))
        (M.triangleCarrier T.1)ᶜ := by
      exact Set.disjoint_left.mpr fun _ hp hpc => hpc (interior_subset hp)
    obtain ⟨p, hpT⟩ := M.interior_triangleCarrier_nonempty T
    have hp13 := (C.mem_side13Mesh_triangles_iff.mp hT13).2 hpT
    exact G.J13.isConnected_interiorRegion.isPreconnected.subset_left_of_subset_union
      isOpen_interior hclosed.isOpen_compl hdisjoint hcover ⟨p, hp13, hpT⟩
  apply Set.Subset.antisymm
  · rw [C.side13Mesh_support, PolygonalCircle.closedRegion,
      ← M.closure_interior_triangleCarrier T]
    exact closure_mono hsideInterior
  · exact htriangleSubset

 
theorem side23Mesh_support_eq_triangleCarrier_of_twoEdgeFree
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k)
    (hbase : G.B3 = segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 1))
    (hT23 : T.1 ∈ C.side23Mesh.triangles) :
    C.side23Mesh.toPlaneComplex.support = M.triangleCarrier T.1 := by
  exact C.swap12.side13Mesh_support_eq_triangleCarrier_of_twoEdgeFree
    (G := G.swap12) T k hfree hbase hT23

 
theorem side13Mesh_triangles_eq_singleton_of_twoEdgeFree
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k)
    (hbase : G.B3 = segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 1))
    (hT13 : T.1 ∈ C.side13Mesh.triangles) :
    C.side13Mesh.triangles = {T.1} := by
  classical
  change (C.side13Mesh.triangles : Finset (Finset M.Vertex)) =
    ({T.1} : Finset (Finset M.Vertex))
  have hsupport := C.side13Mesh_support_eq_triangleCarrier_of_twoEdgeFree
    T k hfree hbase hT13
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hT13, ?_⟩
  intro u hu
  have huM := (C.mem_side13Mesh_triangles_iff.mp hu).1
  let U : M.Triangle := ⟨u, huM⟩
  obtain ⟨p, hpU⟩ := M.interior_triangleCarrier_nonempty U
  have hpSide : p ∈ C.side13Mesh.toPlaneComplex.support := by
    rw [TriangleMesh.toPlaneComplex_support]
    exact Set.mem_iUnion_of_mem u
      (Set.mem_iUnion_of_mem hu (interior_subset hpU))
  have hpTCarrier : p ∈ M.triangleCarrier T.1 := by rwa [hsupport] at hpSide
  have hpTInterior : p ∈ interior (M.triangleCarrier T.1) :=
    interior_mono (by
      intro q hq
      have hqSide : q ∈ C.side13Mesh.toPlaneComplex.support := by
        rw [TriangleMesh.toPlaneComplex_support]
        exact Set.mem_iUnion_of_mem u (Set.mem_iUnion_of_mem hu hq)
      rwa [hsupport] at hqSide) hpU
  exact M.eq_of_interior_triangleCarrier_inter_nonempty T U
    ⟨p, hpTInterior, hpU⟩ |>.symm



theorem side23Mesh_support_eq_eraseTriangle_of_twoEdgeFree
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k)
    (hbase : G.B3 = segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 1))
    (hT13 : T.1 ∈ C.side13Mesh.triangles) :
    C.side23Mesh.toPlaneComplex.support =
      (M.eraseTriangle T.1).toPlaneComplex.support := by
  have hsingle := C.side13Mesh_triangles_eq_singleton_of_twoEdgeFree
    T k hfree hbase hT13
  have htriangles : C.side23Mesh.triangles = M.triangles.erase T.1 := by
    ext u
    constructor
    · intro hu23
      have huM := (C.mem_side23Mesh_triangles_iff.mp hu23).1
      apply Finset.mem_erase.mpr
      refine ⟨?_, huM⟩
      intro huT
      have hT23 : T.1 ∈ C.side23Mesh.triangles := huT ▸ hu23
      exact Finset.disjoint_left.mp C.disjoint_side_triangles hT13 hT23
    · intro hu
      have huData := Finset.mem_erase.mp hu
      have huUnion : u ∈ C.side13Mesh.triangles ∪ C.side23Mesh.triangles := by
        rw [C.side_triangles_union]
        exact huData.2
      rcases Finset.mem_union.mp huUnion with hu13 | hu23
      · have huT : u = T.1 := by
          rw [hsingle] at hu13
          exact Finset.mem_singleton.mp hu13
        exact False.elim (huData.1 huT)
      · exact hu23
  rw [TriangleMesh.toPlaneComplex_support, TriangleMesh.toPlaneComplex_support,
    TriangleMesh.eraseTriangle_triangles, htriangles]
  rfl

 
theorem side13Mesh_support_eq_eraseTriangle_of_twoEdgeFree
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k)
    (hbase : G.B3 = segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 1))
    (hT23 : T.1 ∈ C.side23Mesh.triangles) :
    C.side13Mesh.toPlaneComplex.support =
      (M.eraseTriangle T.1).toPlaneComplex.support := by
  have h := C.swap12.side23Mesh_support_eq_eraseTriangle_of_twoEdgeFree
    (G := G.swap12) T k hfree hbase hT23
  exact h


theorem frontier_inter_triangleCarrier_side13 {t : Finset M.Vertex}
    (ht : t ∈ C.side13Mesh.triangles) (hchord : ¬C.chordEdge ⊆ t) :
    frontier M.toPlaneComplex.support ∩ M.triangleCarrier t =
      frontier C.side13Mesh.toPlaneComplex.support ∩
        C.side13Mesh.triangleCarrier t := by
  have htM := (C.mem_side13Mesh_triangles_iff.mp ht).1
  have htriangleSubset : M.triangleCarrier t ⊆ G.J13.closedRegion := by
    rw [← C.side13Mesh_support]
    rw [TriangleMesh.toPlaneComplex_support]
    exact Set.subset_iUnion_of_subset t
      (Set.subset_iUnion_of_subset ht (by rfl))
  have hedgeCard : C.chordEdge.card = 2 :=
    M.card_of_mem_edges C.chordEdge_mem
  have htFace : t ∈ M.toPlaneComplex.simplexes :=
    M.mem_faces_iff.mpr ⟨Finset.card_pos.mp (by rw [M.card_triangle t htM]; omega),
      t, htM, subset_rfl⟩
  have hedgeFace : C.chordEdge ∈ M.toPlaneComplex.simplexes := by
    obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp C.chordEdge_mem
    have heuData := Finset.mem_powersetCard.mp heu
    exact M.mem_faces_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hedgeCard]; omega), u, hu, heuData.1⟩
  have hface := M.toPlaneComplex.face_inter t htFace C.chordEdge hedgeFace
  change M.triangleCarrier t ∩
      convexHull ℝ (M.position '' (C.chordEdge : Set M.Vertex)) =
        convexHull ℝ (M.position '' ((t ∩ C.chordEdge : Finset M.Vertex) : Set M.Vertex))
    at hface
  have hinterCard : (t ∩ C.chordEdge).card ≤ 1 := by
    have hle := Finset.card_le_card
      (Finset.inter_subset_right : t ∩ C.chordEdge ⊆ C.chordEdge)
    rw [hedgeCard] at hle
    by_contra hnot
    have hcard : (t ∩ C.chordEdge).card = 2 := by omega
    have heq : t ∩ C.chordEdge = C.chordEdge :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard, hedgeCard])
    apply hchord
    intro v hv
    have : v ∈ t ∩ C.chordEdge := by rw [heq]; exact hv
    exact (Finset.mem_inter.mp this).1
  have hchordMeet : M.triangleCarrier t ∩ G.B3 ⊆ {G.P, G.Q} := by
    intro x hx
    have hxCommon : x ∈ convexHull ℝ
        (M.position '' ((t ∩ C.chordEdge : Finset M.Vertex) : Set M.Vertex)) := by
      rw [← hface, C.chordCarrier]
      exact hx
    obtain hempty | hne := (t ∩ C.chordEdge).eq_empty_or_nonempty
    · rw [hempty] at hxCommon
      simp at hxCommon
    · obtain ⟨v, hv⟩ := hne
      have hsingleton : t ∩ C.chordEdge = {v} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hv, fun w hw => ?_⟩
        by_contra hwv
        have hpairs : ({v, w} : Finset M.Vertex) ⊆ t ∩ C.chordEdge := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hvw : v ≠ w := Ne.symm hwv
        have htwo : ({v, w} : Finset M.Vertex).card = 2 := by simp [hvw]
        have := Finset.card_le_card hpairs
        rw [htwo] at this
        omega
      rw [hsingleton] at hxCommon
      have hxv : x = M.position v := by simpa using hxCommon
      rw [hxv]
      have hvEdge : v ∈ C.chordEdge := (Finset.mem_inter.mp hv).2
      rw [← C.chordVertices]
      exact ⟨v, hvEdge, rfl⟩
  rw [C.support_eq, C.side13Mesh_support,
    G.J12.frontier_closedRegion, G.J13.frontier_closedRegion]
  rw [G.carrier12, G.carrier13]
  ext x
  constructor
  · rintro ⟨hxBoundary, hxTriangle⟩
    refine ⟨?_, hxTriangle⟩
    rcases hxBoundary with hxB1 | hxB2
    · exact Or.inl hxB1
    · by_cases hxEndpoint : x ∈ ({G.P, G.Q} : Set Plane)
      · left
        rcases hxEndpoint with (rfl | rfl)
        · exact G.P_mem_B1
        · exact G.Q_mem_B1
      · have hxExterior := G.B2_diff_endpoints_subset_exterior13 ⟨hxB2, hxEndpoint⟩
        have hxClosed := htriangleSubset hxTriangle
        rw [G.J13.closedRegion_eq_union] at hxClosed
        rcases hxClosed with hxInterior | hxCarrier
        · exact False.elim <|
            Set.disjoint_left.mp G.J13.disjoint_interior_exterior hxInterior hxExterior
        · have hxCompl : x ∈ G.J13.carrierᶜ := by
            rw [← G.J13.interior_union_exterior]
            exact Or.inr hxExterior
          exact False.elim (hxCompl hxCarrier)
  · rintro ⟨hxBoundary, hxTriangle⟩
    refine ⟨?_, hxTriangle⟩
    rcases hxBoundary with hxB1 | hxB3
    · exact Or.inl hxB1
    · have hxEndpoint := hchordMeet ⟨hxTriangle, hxB3⟩
      left
      rcases hxEndpoint with (rfl | rfl)
      · exact G.P_mem_B1
      · exact G.Q_mem_B1

 
theorem frontier_inter_triangleCarrier_side23 {t : Finset M.Vertex}
    (ht : t ∈ C.side23Mesh.triangles) (hchord : ¬C.chordEdge ⊆ t) :
    frontier M.toPlaneComplex.support ∩ M.triangleCarrier t =
      frontier C.side23Mesh.toPlaneComplex.support ∩
        C.side23Mesh.triangleCarrier t := by
  have ht' : t ∈ C.swap12.side13Mesh.triangles := by
    change t ∈ C.side23Mesh.triangles
    exact ht
  have h := C.swap12.frontier_inter_triangleCarrier_side13
    (G := G.swap12) (M := M) (t := t) ht' hchord
  simpa using h



theorem isGeometricallyFreeTriangle_of_side13
    (T : C.side13Mesh.Triangle)
    (hfree : C.side13Mesh.IsGeometricallyFreeTriangle T)
    (hchord : ¬C.chordEdge ⊆ T.1) :
    M.IsGeometricallyFreeTriangle
      ⟨T.1, (C.mem_side13Mesh_triangles_iff.mp T.2).1⟩ := by
  obtain ⟨k, hfree | hfree⟩ := hfree
  · refine ⟨k, Or.inl ?_⟩
    rw [TriangleMesh.IsOneEdgeFreeTriangle]
    rw [C.frontier_inter_triangleCarrier_side13 T.2 hchord]
    exact hfree
  · refine ⟨k, Or.inr ?_⟩
    rw [TriangleMesh.IsTwoEdgeFreeTriangle]
    rw [C.frontier_inter_triangleCarrier_side13 T.2 hchord]
    exact hfree

 
theorem isGeometricallyFreeTriangle_of_side23
    (T : C.side23Mesh.Triangle)
    (hfree : C.side23Mesh.IsGeometricallyFreeTriangle T)
    (hchord : ¬C.chordEdge ⊆ T.1) :
    M.IsGeometricallyFreeTriangle
      ⟨T.1, (C.mem_side23Mesh_triangles_iff.mp T.2).1⟩ := by
  obtain ⟨k, hfree | hfree⟩ := hfree
  · refine ⟨k, Or.inl ?_⟩
    rw [TriangleMesh.IsOneEdgeFreeTriangle]
    rw [C.frontier_inter_triangleCarrier_side23 T.2 hchord]
    exact hfree
  · refine ⟨k, Or.inr ?_⟩
    rw [TriangleMesh.IsTwoEdgeFreeTriangle]
    rw [C.frontier_inter_triangleCarrier_side23 T.2 hchord]
    exact hfree

 
theorem exists_side13_triangle_chordEdge_subset :
    ∃ T : C.side13Mesh.Triangle, C.chordEdge ⊆ T.1 := by
  have hedgeCard := M.card_of_mem_edges C.chordEdge_mem
  obtain ⟨p, hpEdge, hpv⟩ := M.exists_nonvertex_mem_edgeCarrier hedgeCard
  have hpB3 : p ∈ G.B3 := by rwa [← C.chordCarrier]
  have hpSupport : p ∈ C.side13Mesh.toPlaneComplex.support := by
    rw [C.side13Mesh_support, G.J13.closedRegion_eq_union, G.carrier13]
    exact Or.inr (Or.inr hpB3)
  rw [TriangleMesh.toPlaneComplex_support] at hpSupport
  simp only [Set.mem_iUnion] at hpSupport
  obtain ⟨t, ht, hpt⟩ := hpSupport
  have htM := (C.mem_side13Mesh_triangles_iff.mp ht).1
  obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp C.chordEdge_mem
  have hesData := Finset.mem_powersetCard.mp hes
  have het : C.chordEdge ⊆ t :=
    M.edge_subset_of_nonvertex_mem_triangleCarrier hedgeCard hesData.1 hs htM
      hpEdge hpt hpv
  exact ⟨⟨t, ht⟩, het⟩

 
theorem exists_side23_triangle_chordEdge_subset :
    ∃ T : C.side23Mesh.Triangle, C.chordEdge ⊆ T.1 := by
  have hedgeCard := M.card_of_mem_edges C.chordEdge_mem
  obtain ⟨p, hpEdge, hpv⟩ := M.exists_nonvertex_mem_edgeCarrier hedgeCard
  have hpB3 : p ∈ G.B3 := by rwa [← C.chordCarrier]
  have hpSupport : p ∈ C.side23Mesh.toPlaneComplex.support := by
    rw [C.side23Mesh_support, G.J23.closedRegion_eq_union, G.carrier23]
    exact Or.inr (Or.inr hpB3)
  rw [TriangleMesh.toPlaneComplex_support] at hpSupport
  simp only [Set.mem_iUnion] at hpSupport
  obtain ⟨t, ht, hpt⟩ := hpSupport
  have htM := (C.mem_side23Mesh_triangles_iff.mp ht).1
  obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp C.chordEdge_mem
  have hesData := Finset.mem_powersetCard.mp hes
  have het : C.chordEdge ⊆ t :=
    M.edge_subset_of_nonvertex_mem_triangleCarrier hedgeCard hesData.1 hs htM
      hpEdge hpt hpv
  exact ⟨⟨t, ht⟩, het⟩

 
theorem side13_triangle_eq_of_chordEdge_subset
    (T U : C.side13Mesh.Triangle)
    (hT : C.chordEdge ⊆ T.1) (hU : C.chordEdge ⊆ U.1) : T.1 = U.1 := by
  by_contra hTU
  obtain ⟨V, hV⟩ := C.exists_side23_triangle_chordEdge_subset
  have hTM := (C.mem_side13Mesh_triangles_iff.mp T.2).1
  have hUM := (C.mem_side13Mesh_triangles_iff.mp U.2).1
  have hVM := (C.mem_side23Mesh_triangles_iff.mp V.2).1
  have hTi : T.1 ∈ M.incidentTriangles C.chordEdge :=
    M.mem_incidentTriangles_iff.mpr ⟨hTM, hT⟩
  have hUi : U.1 ∈ M.incidentTriangles C.chordEdge :=
    M.mem_incidentTriangles_iff.mpr ⟨hUM, hU⟩
  have hVi : V.1 ∈ M.incidentTriangles C.chordEdge :=
    M.mem_incidentTriangles_iff.mpr ⟨hVM, hV⟩
  have hVT : V.1 ≠ T.1 := by
    intro h
    have hT13 : (T.1 : Finset M.Vertex) ∈ C.side13Mesh.triangles := T.2
    have hV13 : (V.1 : Finset M.Vertex) ∈ C.side13Mesh.triangles := h.symm ▸ hT13
    have hV23 : (V.1 : Finset M.Vertex) ∈ C.side23Mesh.triangles := V.2
    exact Finset.disjoint_left.mp C.disjoint_side_triangles hV13 hV23
  have hUV := M.incidentTriangle_eq_of_ne
    (M.card_of_mem_edges C.chordEdge_mem) hTi hUi hVi (Ne.symm hTU) hVT
  have hV23 : (V.1 : Finset M.Vertex) ∈ C.side23Mesh.triangles := V.2
  have hU23 : (U.1 : Finset M.Vertex) ∈ C.side23Mesh.triangles := hUV.symm ▸ hV23
  have hU13 : (U.1 : Finset M.Vertex) ∈ C.side13Mesh.triangles := U.2
  exact Finset.disjoint_left.mp C.disjoint_side_triangles hU13 hU23

 
theorem side23_triangle_eq_of_chordEdge_subset
    (T U : C.side23Mesh.Triangle)
    (hT : C.chordEdge ⊆ T.1) (hU : C.chordEdge ⊆ U.1) : T.1 = U.1 := by
  have hT' : T.1 ∈ C.swap12.side13Mesh.triangles := by
    change T.1 ∈ C.side23Mesh.triangles
    exact T.2
  have hU' : U.1 ∈ C.swap12.side13Mesh.triangles := by
    change U.1 ∈ C.side23Mesh.triangles
    exact U.2
  let T' : C.swap12.side13Mesh.Triangle := ⟨T.1, hT'⟩
  let U' : C.swap12.side13Mesh.Triangle := ⟨U.1, hU'⟩
  exact C.swap12.side13_triangle_eq_of_chordEdge_subset
    (G := G.swap12) (M := M) T' U' hT hU



theorem exists_geometricallyFreeTriangle_of_side13_card_one
    (hcard : C.side13Mesh.triangles.card = 1) :
    ∃ T : C.side13Mesh.Triangle,
      M.IsGeometricallyFreeTriangle
        ⟨T.1, (C.mem_side13Mesh_triangles_iff.mp T.2).1⟩ := by
  obtain ⟨T, hchordT⟩ := C.exists_side13_triangle_chordEdge_subset
  have hedgeCard := M.card_of_mem_edges C.chordEdge_mem
  have hchordNotBoundary : ¬M.IsBoundaryEdge C.chordEdge := by
    intro hboundary
    obtain ⟨x, hxB3, hxEndpoint⟩ := G.chord_interior_nonempty
    have hxInterior12 : x ∈ G.J12.interiorRegion :=
      (G.chord_subset hxB3).resolve_left hxEndpoint
    have hxInteriorSupport : x ∈ interior M.toPlaneComplex.support := by
      rw [C.support_eq, G.J12.interior_closedRegion]
      exact hxInterior12
    have hxFrontierSupport : x ∈ frontier M.toPlaneComplex.support :=
      M.boundaryEdgeCarrier_subset_frontier hboundary (by rwa [C.chordCarrier])
    exact Set.disjoint_left.mp disjoint_interior_frontier
      hxInteriorSupport hxFrontierSupport
  have hTM := (C.mem_side13Mesh_triangles_iff.mp T.2).1
  have hboundary :
      M.boundaryEdges T.1 = (M.triangleEdges T.1).erase C.chordEdge := by
    ext d
    erw [M.mem_boundaryEdges_iff, Finset.mem_erase]
    constructor
    · rintro ⟨hdT, hdcard, hdBoundary⟩
      refine ⟨?_, Finset.mem_powersetCard.mpr ⟨hdT, hdcard⟩⟩
      intro hde
      exact hchordNotBoundary (hde ▸ hdBoundary)
    · rintro ⟨hdne, hdTriangle⟩
      have hdData := Finset.mem_powersetCard.mp hdTriangle
      have hdEdge : d ∈ M.edges := by
        apply Finset.mem_biUnion.mpr
        exact ⟨T.1, hTM, hdTriangle⟩
      refine ⟨hdData.1, hdData.2, hdEdge, ?_⟩
      by_contra hdNotBoundary
      have hdNotBoundary' : ¬M.IsBoundaryEdge d :=
        fun h => hdNotBoundary h.2
      have hincidentCard := M.card_incidentTriangles_eq_two_of_not_boundary
        hTM hdData.2 hdData.1 hdNotBoundary'
      have hTi : T.1 ∈ M.incidentTriangles d :=
        M.mem_incidentTriangles_iff.mpr ⟨hTM, hdData.1⟩
      have hother : ∃ u ∈ M.incidentTriangles d, u ≠ T.1 := by
        by_contra h
        push Not at h
        have hsingleton : M.incidentTriangles d = {T.1} := by
          ext u
          constructor
          · exact fun hu => Finset.mem_singleton.mpr (h u hu)
          · intro hu
            rw [Finset.mem_singleton.mp hu]
            exact hTi
        have hone : (M.incidentTriangles d).card = 1 := by
          calc
            (M.incidentTriangles d).card =
                ({(T.1 : Finset M.Vertex)} : Finset (Finset M.Vertex)).card :=
              congrArg Finset.card hsingleton
            _ = 1 := Finset.card_singleton _
        omega
      obtain ⟨u, hui, huT⟩ := hother
      have huData := M.mem_incidentTriangles_iff.mp hui
      let U : M.Triangle := ⟨u, huData.1⟩
      have hu23 : u ∈ C.side23Mesh.triangles := by
        rcases C.triangle_interior_side U with hu13 | hu23
        · have hu13Mem : (u : Finset M.Vertex) ∈ C.side13Mesh.triangles :=
            C.mem_side13Mesh_triangles_iff.mpr ⟨huData.1, hu13⟩
          have huEq : u = T.1 := by
            by_contra hne
            have htwo : 1 < C.side13Mesh.triangles.card :=
              Finset.one_lt_card.mpr ⟨T.1, T.2, u, hu13Mem, Ne.symm hne⟩
            omega
          exact False.elim (huT huEq)
        · exact C.mem_side23Mesh_triangles_iff.mpr ⟨huData.1, hu23⟩
      obtain ⟨p, hpD, hpv⟩ := M.exists_nonvertex_mem_edgeCarrier hdData.2
      have hp13 : p ∈ G.J13.closedRegion := by
        rw [← C.side13Mesh_support, TriangleMesh.toPlaneComplex_support]
        exact Set.mem_iUnion_of_mem T.1 <|
          Set.mem_iUnion_of_mem T.2 <| convexHull_mono (Set.image_mono hdData.1) hpD
      have hp23 : p ∈ G.J23.closedRegion := by
        rw [← C.side23Mesh_support, TriangleMesh.toPlaneComplex_support]
        exact Set.mem_iUnion_of_mem u <|
          Set.mem_iUnion_of_mem hu23 <| convexHull_mono (Set.image_mono huData.2) hpD
      have hpB3 : p ∈ G.B3 := by
        rw [← G.closedRegion13_inter_closedRegion23]
        exact ⟨hp13, hp23⟩
      have hde : d = C.chordEdge :=
        M.edge_eq_of_nonvertex_mem_edgeCarriers hdEdge C.chordEdge_mem
          hpD (by rwa [C.chordCarrier]) hpv
      exact hdne hde
  have hboundaryCard : (M.boundaryEdges T.1).card = 2 := by
    rw [hboundary, Finset.card_erase_of_mem]
    · rw [M.card_triangleEdges hTM]
    · exact Finset.mem_powersetCard.mpr ⟨hchordT, hedgeCard⟩
  have hnoIsolated :=
    M.hasNoIsolatedFrontierVertex_of_boundaryEdges_card_two
      ⟨T.1, hTM⟩ hboundaryCard
  exact ⟨T, M.isGeometricallyFreeTriangle_of_boundaryEdges_card_two
    ⟨T.1, hTM⟩ hnoIsolated hboundaryCard⟩

 
theorem exists_geometricallyFreeTriangle_of_side23_card_one
    (hcard : C.side23Mesh.triangles.card = 1) :
    ∃ T : C.side23Mesh.Triangle,
      M.IsGeometricallyFreeTriangle
        ⟨T.1, (C.mem_side23Mesh_triangles_iff.mp T.2).1⟩ := by
  have hcard' : C.swap12.side13Mesh.triangles.card = 1 := by
    change C.side23Mesh.triangles.card = 1
    exact hcard
  obtain ⟨T, hT⟩ := C.swap12.exists_geometricallyFreeTriangle_of_side13_card_one
    (G := G.swap12) (M := M) hcard'
  have hT23 : T.1 ∈ C.side23Mesh.triangles := by
    have hT' := T.2
    change T.1 ∈ C.side23Mesh.triangles at hT'
    exact hT'
  exact ⟨⟨T.1, hT23⟩, hT⟩

end PolygonalTheta.MeshCrosscut



theorem TriangleMesh.exists_polygonalDisk_eraseTriangle_of_twoEdgeFree
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k) :
    ∃ J' : PolygonalCircle,
      (M.eraseTriangle T.1).toPlaneComplex.support = J'.closedRegion ∧
        J'.closedRegion ∩ M.triangleCarrier T.1 =
          segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
  obtain ⟨G, C, hCedge⟩ :=
    M.exists_meshCrosscut_of_twoEdgeFreeTriangle J hsupport T k hfree
  have hbase : G.B3 = segment ℝ (M.freeTriangleOrder T k 0)
      (M.freeTriangleOrder T k 1) := by
    calc
      G.B3 = convexHull ℝ
          (M.position '' (M.freeTriangleBaseEdge T k : Set M.Vertex)) :=
        by rw [← hCedge]; exact C.chordCarrier.symm
      _ = segment ℝ (M.freeTriangleOrder T k 0)
          (M.freeTriangleOrder T k 1) := M.freeTriangleBaseEdge_carrier T k
  rcases C.triangle_interior_side T with hT13 | hT23
  · have hmem : T.1 ∈ C.side13Mesh.triangles :=
      C.mem_side13Mesh_triangles_iff.mpr ⟨T.2, hT13⟩
    have hremaining := (C.side23Mesh_support_eq_eraseTriangle_of_twoEdgeFree
      T k hfree hbase hmem).symm.trans C.side23Mesh_support
    have htriangle : M.triangleCarrier T.1 = G.J13.closedRegion :=
      (C.side13Mesh_support_eq_triangleCarrier_of_twoEdgeFree
        T k hfree hbase hmem).symm.trans C.side13Mesh_support
    refine ⟨G.J23, hremaining, ?_⟩
    rw [htriangle, Set.inter_comm, G.closedRegion13_inter_closedRegion23, hbase]
  · have hmem : T.1 ∈ C.side23Mesh.triangles :=
      C.mem_side23Mesh_triangles_iff.mpr ⟨T.2, hT23⟩
    have hremaining := (C.side13Mesh_support_eq_eraseTriangle_of_twoEdgeFree
      T k hfree hbase hmem).symm.trans C.side13Mesh_support
    have htriangle : M.triangleCarrier T.1 = G.J23.closedRegion :=
      (C.side23Mesh_support_eq_triangleCarrier_of_twoEdgeFree
        T k hfree hbase hmem).symm.trans C.side23Mesh_support
    refine ⟨G.J13, hremaining, ?_⟩
    rw [htriangle, G.closedRegion13_inter_closedRegion23, hbase]



theorem TriangleMesh.exists_two_geometricallyFreeTriangles_of_polygonalDisk
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (hmore : 1 < M.triangles.card) :
    ∃ T U : M.Triangle, T.1 ≠ U.1 ∧
      M.IsGeometricallyFreeTriangle T ∧ M.IsGeometricallyFreeTriangle U := by
  classical
  induction hcardM : M.triangles.card using Nat.strong_induction_on generalizing M J with
  | h n ih =>
    obtain ⟨T, U, hTU, hTfree, hUfree⟩ :=
      M.exists_two_freeTriangles_of_polygonalDisk J hsupport hmore
    obtain ⟨NT, hTNT, hTneighbor⟩ :=
      M.exists_edgeNeighbor_of_polygonalDisk J hsupport T hmore
    obtain ⟨NU, hUNU, hUneighbor⟩ :=
      M.exists_edgeNeighbor_of_polygonalDisk J hsupport U hmore
    have hardCase (X N : M.Triangle) (hXfree : M.IsFreeTriangle X.1)
        (hXN : X.1 ≠ N.1) (hneighbor : M.AreEdgeNeighbors X.1 N.1)
        (hbad : ¬M.HasNoIsolatedFrontierVertex X.1) :
        ∃ T U : M.Triangle, T.1 ≠ U.1 ∧
          M.IsGeometricallyFreeTriangle T ∧ M.IsGeometricallyFreeTriangle U := by
      obtain ⟨G, ⟨C⟩⟩ :=
        M.exists_meshCrosscut_of_badFreeTriangle J hsupport X N
          hXfree hXN hneighbor hbad
      have hside13 : ∃ A : C.side13Mesh.Triangle,
          M.IsGeometricallyFreeTriangle
            ⟨A.1, (C.mem_side13Mesh_triangles_iff.mp A.2).1⟩ := by
        by_cases hcard : C.side13Mesh.triangles.card = 1
        · exact C.exists_geometricallyFreeTriangle_of_side13_card_one hcard
        · have hmore13 : 1 < C.side13Mesh.triangles.card := by
            have hpos := Finset.card_pos.mpr C.side13_triangles_nonempty
            omega
          obtain ⟨A, B, hAB, hAgeom, hBgeom⟩ := ih
            C.side13Mesh.triangles.card
            (by simpa [hcardM] using C.card_side13_triangles_lt)
            C.side13Mesh G.J13 C.side13Mesh_support hmore13 rfl
          by_cases hAchord : C.chordEdge ⊆ A.1
          · have hBchord : ¬C.chordEdge ⊆ B.1 := by
              intro hBchord
              exact hAB (C.side13_triangle_eq_of_chordEdge_subset A B hAchord hBchord)
            exact ⟨B, C.isGeometricallyFreeTriangle_of_side13 B hBgeom hBchord⟩
          · exact ⟨A, C.isGeometricallyFreeTriangle_of_side13 A hAgeom hAchord⟩
      have hside23 : ∃ A : C.side23Mesh.Triangle,
          M.IsGeometricallyFreeTriangle
            ⟨A.1, (C.mem_side23Mesh_triangles_iff.mp A.2).1⟩ := by
        by_cases hcard : C.side23Mesh.triangles.card = 1
        · exact C.exists_geometricallyFreeTriangle_of_side23_card_one hcard
        · have hmore23 : 1 < C.side23Mesh.triangles.card := by
            have hpos := Finset.card_pos.mpr C.side23_triangles_nonempty
            omega
          obtain ⟨A, B, hAB, hAgeom, hBgeom⟩ := ih
            C.side23Mesh.triangles.card
            (by simpa [hcardM] using C.card_side23_triangles_lt)
            C.side23Mesh G.J23 C.side23Mesh_support hmore23 rfl
          by_cases hAchord : C.chordEdge ⊆ A.1
          · have hBchord : ¬C.chordEdge ⊆ B.1 := by
              intro hBchord
              exact hAB (C.side23_triangle_eq_of_chordEdge_subset A B hAchord hBchord)
            exact ⟨B, C.isGeometricallyFreeTriangle_of_side23 B hBgeom hBchord⟩
          · exact ⟨A, C.isGeometricallyFreeTriangle_of_side23 A hAgeom hAchord⟩
      obtain ⟨A, hAgeom⟩ := hside13
      obtain ⟨B, hBgeom⟩ := hside23
      let AM : M.Triangle :=
        ⟨A.1, (C.mem_side13Mesh_triangles_iff.mp A.2).1⟩
      let BM : M.Triangle :=
        ⟨B.1, (C.mem_side23Mesh_triangles_iff.mp B.2).1⟩
      have hAB : AM.1 ≠ BM.1 := by
        intro h
        have hB13 : B.1 ∈ C.side13Mesh.triangles := by
          have hA13 : A.1 ∈ C.side13Mesh.triangles := A.2
          exact h.symm ▸ hA13
        exact Finset.disjoint_left.mp C.disjoint_side_triangles hB13 B.2
      exact ⟨AM, BM, hAB, hAgeom, hBgeom⟩
    by_cases hTvertices : M.HasNoIsolatedFrontierVertex T.1
    · have hTgeom := M.isGeometricallyFreeTriangle_of_isFreeTriangle
        T NT hTfree hTNT hTneighbor hTvertices
      by_cases hUvertices : M.HasNoIsolatedFrontierVertex U.1
      · exact ⟨T, U, hTU, hTgeom,
          M.isGeometricallyFreeTriangle_of_isFreeTriangle
            U NU hUfree hUNU hUneighbor hUvertices⟩
      · exact hardCase U NU hUfree hUNU hUneighbor hUvertices
    · exact hardCase T NT hTfree hTNT hTneighbor hTvertices

namespace PolygonalCircle

variable (J : PolygonalCircle)



theorem eq_closedRegion_of_isCompact_frontier_eq
    {S : Set Plane} (hS : IsCompact S) (hfrontier : frontier S = J.carrier)
    (hinterior : (interior S).Nonempty) :
    S = J.closedRegion := by
  have hSclosed := hS.isClosed
  have hExteriorCover : J.exteriorRegion ⊆ interior S ∪ Sᶜ := by
    intro p hpExt
    by_cases hpS : p ∈ S
    · left
      apply (mem_interior_iff_notMem_frontier hpS).mpr
      intro hpFrontier
      have hpCarrier : p ∈ J.carrier := hfrontier ▸ hpFrontier
      have hpCompl : p ∈ J.carrierᶜ := by
        rw [← J.interior_union_exterior]
        exact Or.inr hpExt
      exact hpCompl hpCarrier
    · exact Or.inr hpS
  have hExteriorNotS : (J.exteriorRegion ∩ Sᶜ).Nonempty := by
    by_contra h
    have hExtSub : J.exteriorRegion ⊆ S := by
      intro p hpExt
      by_contra hpS
      exact h ⟨p, hpExt, hpS⟩
    exact J.not_isBounded_exteriorRegion (hS.isBounded.subset hExtSub)
  have hExteriorSub : J.exteriorRegion ⊆ Sᶜ :=
    J.isConnected_exteriorRegion.isPreconnected.subset_right_of_subset_union
      isOpen_interior hSclosed.isOpen_compl
      (Set.disjoint_left.mpr fun _ hpInt hpCompl => hpCompl (interior_subset hpInt))
      hExteriorCover hExteriorNotS
  have hSSub : S ⊆ J.closedRegion := by
    intro p hpS
    by_cases hpCarrier : p ∈ J.carrier
    · rw [J.closedRegion_eq_union]
      exact Or.inr hpCarrier
    · have hpSplit : p ∈ J.interiorRegion ∪ J.exteriorRegion := by
        rw [J.interior_union_exterior]
        exact hpCarrier
      rcases hpSplit with hpInt | hpExt
      · rw [J.closedRegion_eq_union]
        exact Or.inl hpInt
      · exact False.elim (hExteriorSub hpExt hpS)
  obtain ⟨p, hpInteriorS⟩ := hinterior
  have hpNotCarrier : p ∉ J.carrier := by
    rw [← hfrontier]
    exact fun hpFrontier =>
      Set.disjoint_left.mp disjoint_interior_frontier hpInteriorS hpFrontier
  have hpInteriorJ : p ∈ J.interiorRegion := by
    have hpSplit : p ∈ J.interiorRegion ∪ J.exteriorRegion := by
      rw [J.interior_union_exterior]
      exact hpNotCarrier
    exact hpSplit.resolve_right fun hpExt => hExteriorSub hpExt (interior_subset hpInteriorS)
  have hInteriorCover : J.interiorRegion ⊆ interior S ∪ Sᶜ := by
    intro q hqInt
    by_cases hqS : q ∈ S
    · left
      apply (mem_interior_iff_notMem_frontier hqS).mpr
      intro hqFrontier
      have hqCarrier : q ∈ J.carrier := hfrontier ▸ hqFrontier
      have hqCompl : q ∈ J.carrierᶜ := by
        rw [← J.interior_union_exterior]
        exact Or.inl hqInt
      exact hqCompl hqCarrier
    · exact Or.inr hqS
  have hInteriorSub : J.interiorRegion ⊆ interior S :=
    J.isConnected_interiorRegion.isPreconnected.subset_left_of_subset_union
      isOpen_interior hSclosed.isOpen_compl
      (Set.disjoint_left.mpr fun _ hpInt hpCompl => hpCompl (interior_subset hpInt))
      hInteriorCover ⟨p, hpInteriorJ, hpInteriorS⟩
  apply Set.Subset.antisymm hSSub
  rw [J.closedRegion_eq_union]
  exact Set.union_subset (hInteriorSub.trans interior_subset)
    (by rw [← hfrontier]; exact frontier_subset_closure.trans_eq hSclosed.closure_eq)



theorem TriangleMesh.image_support_eq_of_polygonalDisk_frontier
    (M : TriangleMesh) (J' : PolygonalCircle)
    (htriangles : M.triangles.Nonempty)
    (g : Plane ≃ₜ Plane) (N : TriangleMesh)
    (hfrontier : g '' frontier M.toPlaneComplex.support =
      frontier N.toPlaneComplex.support)
    (hN : N.toPlaneComplex.support = J'.closedRegion) :
    g '' M.toPlaneComplex.support = N.toPlaneComplex.support := by
  have hcompact : IsCompact (g '' M.toPlaneComplex.support) :=
    M.toPlaneComplex.isCompact_support.image g.continuous
  have hfrontierImage :
      frontier (g '' M.toPlaneComplex.support) = J'.carrier := by
    rw [← g.image_frontier, hfrontier, hN, J'.frontier_closedRegion]
  have hinterior : (interior (g '' M.toPlaneComplex.support)).Nonempty := by
    obtain ⟨t, ht⟩ := htriangles
    let T : M.Triangle := ⟨t, ht⟩
    obtain ⟨p, hp⟩ := M.interior_triangleCarrier_nonempty T
    have htriangle : M.triangleCarrier t ⊆ M.toPlaneComplex.support := by
      rw [M.toPlaneComplex_support]
      exact Set.subset_iUnion_of_subset t
        (Set.subset_iUnion_of_subset ht subset_rfl)
    refine ⟨g p, ?_⟩
    rw [← g.image_interior]
    exact ⟨p, interior_mono htriangle hp, rfl⟩
  exact (J'.eq_closedRegion_of_isCompact_frontier_eq
    hcompact hfrontierImage hinterior).trans hN.symm


end PolygonalCircle

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- Source module: PolygonalCycleData -/
section
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 as described in the upstream LICENSE.
-/


open Set

namespace Moise

open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane PolygonalCircle)

noncomputable def polygonalCircleOfCycleVertices (K : Geometry.SimplicialComplex ℝ Plane)
    {n : ℕ} (hn : 3 ≤ n) (v : ZMod n → Plane) (hv : Function.Injective v)
    (he : ∀ i, {v i, v (i + 1)} ∈ K.faces) : PolygonalCircle := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  have hone : (1 : ZMod n) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega
  have htwo : (2 : ZMod n) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
    omega
  have hnext : ∀ i : ZMod n, i ≠ i + 1 := by
    intro i h
    exact hone (add_left_cancel (show i + 1 = i + 0 by simpa only [add_zero] using h.symm))
  have hnext₂ : ∀ i : ZMod n, i ≠ i + 2 := by
    intro i h
    exact htwo (add_left_cancel (show i + 2 = i + 0 by simpa only [add_zero] using h.symm))
  refine
    { n := n
      three_le := hn
      vertex := v
      adjacent_ne := fun i => hv.ne (hnext i)
      consecutive_inter := ?_
      nonadjacent_disjoint := ?_ }
  · intro i
    have hinter : ({v i, v (i + 1)} : Set Plane) ∩ {v (i + 1), v (i + 2)} =
        {v (i + 1)} := by
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rcases hx with hx | hx
          · exact ((hnext i) (hv hx)).elim
          · exact ((hnext₂ i) (hv hx)).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, Or.inl rfl⟩
    have h := K.convexHull_inter_convexHull (he i) (he (i + 1))
    simpa only [Finset.coe_pair, add_assoc, one_add_one_eq_two, hinter,
      convexHull_pair, convexHull_singleton] using h
  · intro i j hij hip hjn
    have hinter : ({v i, v (i + 1)} : Set Plane) ∩ {v j, v (j + 1)} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hx | hx⟩
      · exact hij (hv hx)
      · exact hip (hv hx)
      · exact hjn (hv hx).symm
      · exact hij (add_right_cancel (hv hx))
    have h := K.convexHull_inter_convexHull (he i) (he j)
    simpa only [Finset.coe_pair, hinter, convexHull_pair, convexHull_empty] using h

theorem exists_polygonalCircle_of_isCycle (K : Geometry.SimplicialComplex ℝ Plane)
    {a : K.vertices} (p : (circleEdgeGraph K).Walk a a) (hp : p.IsCycle) :
    ∃ J : PolygonalCircle, J.carrier ⊆ K.space ∧
      range J.vertex = ((↑) : K.vertices → Plane) '' p.toSubgraph.verts ∧
      (∀ i, {J.vertex i, J.vertex (i + 1)} ∈ K.faces) ∧
      ∀ u w : K.vertices, p.toSubgraph.Adj u w →
        segment ℝ (u : Plane) (w : Plane) ⊆ J.carrier := by
  classical
  have hn : 3 ≤ p.length := hp.three_le_length
  let _ : NeZero p.length := ⟨by omega⟩
  let v : ZMod p.length → Plane := fun i => (p.getVert i.val : Plane)
  have hstep (i : ZMod p.length) : p.getVert (i + 1).val = p.getVert (i.val + 1) := by
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
    by_cases hi : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt hi]
    · have hi' : i.val + 1 = p.length := by have := i.val_lt; omega
      rw [hi', Nat.mod_self, p.getVert_zero, p.getVert_length]
  have hv : Function.Injective v := by
    intro i j h
    apply ZMod.val_injective p.length
    exact hp.getVert_injOn' (by have := i.val_lt; change i.val ≤ p.length - 1; omega)
      (by have := j.val_lt; change j.val ≤ p.length - 1; omega) (Subtype.val_injective h)
  have he : ∀ i, {v i, v (i + 1)} ∈ K.faces := by
    intro i
    dsimp [v]
    rw [hstep]
    exact (p.adj_getVert_succ i.val_lt).2
  let J := polygonalCircleOfCycleVertices K hn v hv he
  have hJv : J.vertex = v := rfl
  have hJedge (i : ZMod p.length) : J.edgeSegment i = segment ℝ (v i) (v (i + 1)) := rfl
  have hJmem (i : ZMod p.length) : segment ℝ (v i) (v (i + 1)) ⊆ J.carrier :=
    subset_iUnion_of_subset i (by rw [hJedge])
  refine ⟨J, ?_, ?_, he, ?_⟩
  · intro x hx
    change x ∈ ⋃ i : ZMod p.length, segment ℝ (v i) (v (i + 1)) at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact K.convexHull_subset_space (he i) (by
      simpa only [Finset.coe_pair, convexHull_pair] using hi)
  · rw [hJv]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p.getVert i.val, p.mem_verts_toSubgraph.mpr (p.getVert_mem_support _), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, hk, hkle⟩ := p.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp hu)
      by_cases hkn : k = p.length
      · refine ⟨(0 : ZMod p.length), ?_⟩
        change (p.getVert (0 : ZMod p.length).val : Plane) = (u : Plane)
        rw [ZMod.val_zero, p.getVert_zero]
        simpa only [hkn, p.getVert_length] using congrArg Subtype.val hk
      · refine ⟨(k : ZMod p.length), ?_⟩
        dsimp [v]
        rw [ZMod.val_natCast_of_lt (by omega)]
        exact congrArg Subtype.val hk
  · intro u w huw
    obtain ⟨k, hk, hkn⟩ := p.toSubgraph_adj_iff.mp huw
    have h0 : v (k : ZMod p.length) = (p.getVert k : Plane) := by
      dsimp [v]
      rw [ZMod.val_natCast_of_lt hkn]
    have h1 : v ((k : ZMod p.length) + 1) = (p.getVert (k + 1) : Plane) := by
      dsimp [v]
      rw [hstep, ZMod.val_natCast_of_lt hkn]
    have hsub := hJmem (k : ZMod p.length)
    rw [h0, h1] at hsub
    rcases Sym2.eq_iff.mp hk with ⟨hu, hw⟩ | ⟨hw, hu⟩
    · simpa only [hu, hw] using hsub
    · simpa only [hu, hw, segment_symm] using hsub

end Moise
end

/- Source module: PolygonalInput -/
section
set_option autoImplicit false

namespace Moise

open Set Metric
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane PolygonalCircle)

theorem exists_polygonalCircle_of_complex (P : EuclideanComplex 2)
    (hfin : P.IsFinite) (hdim : ∀ σ ∈ P.simplices, σ.dim ≤ 1)
    (hS1 : Nonempty (P.polyhedron ≃ₜ sphere (0 : EuclideanPlane) 1)) :
    ∃ J : PolygonalCircle, J.carrier = P.polyhedron := by
  classical
  let K := P.toGeometryComplex
  have hKP : K.space = P.polyhedron := P.toGeometryComplex_space
  let : Finite K.faces := (EuclideanComplex.toGeometryComplex_finite hfin).to_subtype
  let e : K.space ≃ₜ sphere (0 : EuclideanPlane) 1 := (Homeomorph.setCongr hKP).trans hS1.some
  have hKCard (s : Finset EuclideanPlane) (hs : s ∈ K.faces) : s.card ≤ 2 :=
    EuclideanComplex.toGeometryComplex_card hdim hs
  obtain ⟨a, p, hp, hspan, hadj⟩ := exists_spanning_circle_walk K hKCard e
  obtain ⟨J, hsub, hver, _, hJedge⟩ := exists_polygonalCircle_of_isCycle K p hp
  refine ⟨J, (Subset.antisymm hsub ?_).trans hKP⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hcard := hKCard s hs
  have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  interval_cases he : s.card
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp he
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxs
    subst x
    have hy : y ∈ Set.range J.vertex := by
      rw [hver, hspan]
      exact ⟨⟨y, hs⟩, Set.mem_univ _, rfl⟩
    obtain ⟨j, rfl⟩ := hy
    exact J.vertex_mem_carrier j
  · obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp he
    let a : K.vertices := ⟨y, K.down_closed hs (by simp) (Finset.singleton_nonempty _)⟩
    let b : K.vertices := ⟨z, K.down_closed hs (by simp) (Finset.singleton_nonempty _)⟩
    have hab : (circleEdgeGraph K).Adj a b := ⟨fun h => hyz (congrArg Subtype.val h), hs⟩
    apply hJedge a b (hadj hab)
    simpa only [Finset.coe_pair, convexHull_pair] using hxs

end Moise
end

/- Source module: AmbientMoves -/
section
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under the Apache License, Version 2.0.
The two move witnesses are adapted from DifferentialGeometry.External.ClassificationOfSurfaces.Moise.PolygonalSchoenflies.
They retain the finite PL witness on the chosen ambient mesh.
-/


namespace LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle

theorem TriangleMesh.exists_ambient_mesh_move_of_oneEdgeFree
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsOneEdgeFreeTriangle T k)
    (hmore : 1 < M.triangles.card)
    (B : PlaneComplex) (hB : B.IsPure2)
    (U : Set Plane) (hU : IsOpen U) (hTU : M.triangleCarrier T.1 ⊆ U) :
    ∃ g : Plane ≃ₜ Plane, ∃ J' : PolygonalCircle,
      ∃ _ : FinitePLHomeomorphOn g B.support,
      Set.EqOn g id Uᶜ ∧
        g '' frontier M.toPlaneComplex.support =
          frontier (M.eraseTriangle T.1).toPlaneComplex.support ∧
        (M.eraseTriangle T.1).toPlaneComplex.support = J'.closedRegion := by
  classical
  let E := M.freeTriangleAffineEquiv T k
  have h0 : E (planePoint (-1) 0) = M.freeTriangleOrder T k 0 := by
    simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 0
  have h1 : E (planePoint 1 0) = M.freeTriangleOrder T k 1 := by
    simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 1
  have h2 : E (planePoint 0 1) = M.freeTriangleOrder T k 2 := by
    simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 2
  have hbaseImage : E '' segment ℝ (planePoint (-1) 0) (planePoint 1 0) =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
    change affineEquivHomeomorph E ''
      segment ℝ (planePoint (-1) 0) (planePoint 1 0) = _
    simpa only [h0, h1] using affineEquivHomeomorph_image_segment E
      (planePoint (-1) 0) (planePoint 1 0)
  have htriangleImage : E '' convexHull ℝ (Set.range kiteTrianglePosition) =
      M.triangleCarrier T.1 := M.freeTriangleAffineEquiv_image_triangle T k
  have hedgeNormalize : ∀ i : ZMod J.n,
      affineEquivHomeomorph E.symm '' J.edgeSegment i =
        segment ℝ (E.symm (J.vertex i)) (E.symm (J.vertex (i + 1))) := by
    intro i
    exact affineEquivHomeomorph_image_segment E.symm _ _
  let L := J.mapHomeomorph (affineEquivHomeomorph E.symm) hedgeNormalize
  have hLcarrier : L.carrier = E.symm '' J.carrier := by
    exact J.mapHomeomorph_carrier (affineEquivHomeomorph E.symm) hedgeNormalize
  have hbaseTriangle : segment ℝ (planePoint (-1) 0) (planePoint 1 0) ⊆
      convexHull ℝ (Set.range kiteTrianglePosition) := by
    apply (convex_convexHull ℝ (Set.range kiteTrianglePosition)).segment_subset
    · apply subset_convexHull
      exact ⟨0, by simp [kiteTrianglePosition]⟩
    · apply subset_convexHull
      exact ⟨1, by simp [kiteTrianglePosition]⟩
  have htraceL : L.carrier ∩ convexHull ℝ (Set.range kiteTrianglePosition) =
      segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
    apply Set.Subset.antisymm
    · rintro p ⟨hpL, hpTriangle⟩
      rw [hLcarrier] at hpL
      obtain ⟨q, hqJ, hqp⟩ := hpL
      have hq : q = E p := by
        apply E.symm.injective
        simpa using hqp
      have hpFrontier : E p ∈ frontier M.toPlaneComplex.support := by
        rw [hsupport, J.frontier_closedRegion]
        simpa [hq] using hqJ
      have hpWorldTriangle : E p ∈ M.triangleCarrier T.1 := by
        rw [← htriangleImage]
        exact ⟨p, hpTriangle, rfl⟩
      have hpWorldBase : E p ∈
          segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
        rw [← hfree]
        exact ⟨hpFrontier, hpWorldTriangle⟩
      rw [← hbaseImage] at hpWorldBase
      obtain ⟨r, hr, hrp⟩ := hpWorldBase
      exact E.injective hrp ▸ hr
    · intro p hpBase
      have hpWorldBase : E p ∈
          segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
        rw [← hbaseImage]
        exact ⟨p, hpBase, rfl⟩
      have hpFrontier : E p ∈ frontier M.toPlaneComplex.support := by
        exact (hfree.symm ▸ hpWorldBase).1
      have hpJ : E p ∈ J.carrier := by
        rwa [hsupport, J.frontier_closedRegion] at hpFrontier
      constructor
      · rw [hLcarrier]
        exact ⟨E p, hpJ, by simp⟩
      · exact hbaseTriangle hpBase
  let F : Finset Plane :=
    {planePoint (-1) 0, planePoint 0 0, planePoint 1 0}
  have hF : ∀ p ∈ F, p ∈ L.carrier := by
    intro p hp
    have hpBase : p ∈ segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact left_mem_segment ℝ _ _
      · rw [baseSegment_eq_spokes]
        exact Or.inl (right_mem_segment ℝ _ _)
      · exact right_mem_segment ℝ _ _
    have : p ∈ L.carrier ∩ convexHull ℝ (Set.range kiteTrianglePosition) := by
      rw [htraceL]
      exact hpBase
    exact this.1
  obtain ⟨K, hKcarrier, hKF⟩ := L.exists_refinement_vertices F hF
  have hleft : K.IsVertexPoint (planePoint (-1) 0) := hKF _ (by simp [F])
  have hcenter : K.IsVertexPoint (planePoint 0 0) := hKF _ (by simp [F])
  have hright : K.IsVertexPoint (planePoint 1 0) := hKF _ (by simp [F])
  have htraceK : K.carrier ∩ convexHull ℝ (Set.range kiteTrianglePosition) =
      segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
    rw [hKcarrier, htraceL]
  have hbaseK : segment ℝ (planePoint (-1) 0) (planePoint 1 0) ⊆ K.carrier := by
    intro p hp
    rw [hKcarrier]
    have : p ∈ L.carrier ∩ convexHull ℝ (Set.range kiteTrianglePosition) := by
      rw [htraceL]
      exact hp
    exact this.1
  obtain ⟨δ, hδ, hfixU, hfixBoundary, hmove⟩ :=
    M.exists_supported_triangle_push_fixing_boundaryCarrier T k hfree U hU hTU
  let thin := thinKiteAmbientHomeomorph δ hδ
  let g := transportedThinKiteHomeomorph E δ hδ
  have g_apply (p : Plane) : g p = E (thin (E.symm p)) := rfl
  have hfixK : Set.EqOn thin id
      (K.carrier \ convexHull ℝ (Set.range kiteTrianglePosition)) := by
    intro p hp
    have hpL : p ∈ L.carrier := hKcarrier ▸ hp.1
    rw [hLcarrier] at hpL
    obtain ⟨q, hqJ, hqp⟩ := hpL
    have hq : q = E p := by
      apply E.symm.injective
      simpa using hqp
    have hpJ : E p ∈ J.carrier := hq ▸ hqJ
    have hpBoundary : E p ∈ M.boundaryCarrier := by
      rw [M.boundaryCarrier_eq_frontier_of_polygonalDisk J hsupport,
        hsupport, J.frontier_closedRegion]
      exact hpJ
    have hpNotTriangle : E p ∉ M.triangleCarrier T.1 := by
      intro hpTriangle
      rw [← htriangleImage] at hpTriangle
      obtain ⟨r, hr, hrp⟩ := hpTriangle
      apply hp.2
      have : r = p := E.injective hrp
      simpa [this] using hr
    have hg := hfixBoundary ⟨hpBoundary, hpNotTriangle⟩
    change thin p = p
    have hge : E (thin p) = E p := by
      change g (E p) = E p at hg
      rw [g_apply, E.symm_apply_apply] at hg
      exact hg
    exact E.injective hge
  obtain ⟨H, hHcarrier⟩ := K.exists_thinKite_image δ hδ hbaseK
    hleft hcenter hright htraceK hfixK
  have hedgeWorld : ∀ i : ZMod H.n,
      affineEquivHomeomorph E '' H.edgeSegment i =
        segment ℝ (E (H.vertex i)) (E (H.vertex (i + 1))) := by
    intro i
    exact affineEquivHomeomorph_image_segment E _ _
  let J' := H.mapHomeomorph (affineEquivHomeomorph E) hedgeWorld
  have hJ'carrier : J'.carrier = g '' J.carrier := by
    dsimp [J']
    rw [H.mapHomeomorph_carrier (affineEquivHomeomorph E) hedgeWorld,
      hHcarrier, hKcarrier, hLcarrier]
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨q, ⟨r, ⟨s, hs, hsr⟩, hrq⟩, hqp⟩
      refine ⟨s, hs, ?_⟩
      calc
        g s = E (thin (E.symm s)) := g_apply s
        _ = E (thin r) := congrArg (fun z => E (thin z)) hsr
        _ = E q := congrArg E hrq
        _ = p := hqp
    · rintro ⟨s, hs, hsp⟩
      refine ⟨thin (E.symm s), ⟨E.symm s, ⟨s, hs, rfl⟩, rfl⟩, ?_⟩
      change E (thin (E.symm s)) = p
      exact (g_apply s).symm.trans hsp
  have hfrontier : g '' frontier M.toPlaneComplex.support =
      frontier (M.eraseTriangle T.1).toPlaneComplex.support :=
    M.image_frontier_eq_eraseTriangle_frontier_of_oneEdgeFree T k hfree g
      (by
        intro p hp
        exact hfixBoundary ⟨(by
          rw [M.boundaryCarrier_eq_frontier_of_polygonalDisk J hsupport]
          exact hp.1), hp.2⟩)
      hmove
  have hnewFrontier : frontier (M.eraseTriangle T.1).toPlaneComplex.support =
      J'.carrier := by
    calc
      frontier (M.eraseTriangle T.1).toPlaneComplex.support =
          g '' frontier M.toPlaneComplex.support := hfrontier.symm
      _ = g '' J.carrier := by rw [hsupport, J.frontier_closedRegion]
      _ = J'.carrier := hJ'carrier.symm
  have hinterior : (interior (M.eraseTriangle T.1).toPlaneComplex.support).Nonempty := by
    have hcard := M.card_eraseTriangle_triangles T.2
    have hpos : 0 < (M.eraseTriangle T.1).triangles.card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    let R : (M.eraseTriangle T.1).Triangle := ⟨t, ht⟩
    obtain ⟨p, hp⟩ := (M.eraseTriangle T.1).interior_triangleCarrier_nonempty R
    refine ⟨p, interior_mono ?_ hp⟩
    rw [(M.eraseTriangle T.1).toPlaneComplex_support]
    intro q hq
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hq⟩⟩
  have hremaining : (M.eraseTriangle T.1).toPlaneComplex.support = J'.closedRegion :=
    J'.eq_closedRegion_of_isCompact_frontier_eq
      (M.eraseTriangle T.1).toPlaneComplex.isCompact_support hnewFrontier hinterior
  exact ⟨g, J',
    transportedThinKiteHomeomorphFinitePLOn E δ hδ B hB,
    hfixU, hfrontier, hremaining⟩


theorem TriangleMesh.exists_ambient_mesh_move_of_twoEdgeFree
    (M : TriangleMesh) (J : PolygonalCircle)
    (hsupport : M.toPlaneComplex.support = J.closedRegion)
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k)
    (B : PlaneComplex) (hB : B.IsPure2)
    (U : Set Plane) (hU : IsOpen U) (hTU : M.triangleCarrier T.1 ⊆ U) :
    ∃ g : Plane ≃ₜ Plane, ∃ J' : PolygonalCircle,
      ∃ _ : FinitePLHomeomorphOn g B.support,
      Set.EqOn g id Uᶜ ∧
        g '' frontier M.toPlaneComplex.support =
          frontier (M.eraseTriangle T.1).toPlaneComplex.support ∧
        (M.eraseTriangle T.1).toPlaneComplex.support = J'.closedRegion := by
  classical
  obtain ⟨J', hremaining, hregionInter⟩ :=
    M.exists_polygonalDisk_eraseTriangle_of_twoEdgeFree J hsupport T k hfree
  let E := M.freeTriangleAffineEquiv T k
  have h0 : E (planePoint (-1) 0) = M.freeTriangleOrder T k 0 := by
    simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 0
  have h1 : E (planePoint 1 0) = M.freeTriangleOrder T k 1 := by
    simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 1
  have h2 : E (planePoint 0 1) = M.freeTriangleOrder T k 2 := by
    simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 2
  have hbaseImage : E '' segment ℝ (planePoint (-1) 0) (planePoint 1 0) =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
    change affineEquivHomeomorph E ''
      segment ℝ (planePoint (-1) 0) (planePoint 1 0) = _
    simpa only [h0, h1] using affineEquivHomeomorph_image_segment E
      (planePoint (-1) 0) (planePoint 1 0)
  have htriangleImage : E '' convexHull ℝ (Set.range kiteTrianglePosition) =
      M.triangleCarrier T.1 := M.freeTriangleAffineEquiv_image_triangle T k
  have htraceWorld : J'.carrier ∩ M.triangleCarrier T.1 =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
    apply Set.Subset.antisymm
    · rintro p ⟨hpCarrier, hpTriangle⟩
      rw [← hregionInter]
      constructor
      · rw [J'.closedRegion_eq_union]
        exact Or.inr hpCarrier
      · exact hpTriangle
    · intro p hpBase
      have hpData : p ∈ J'.closedRegion ∩ M.triangleCarrier T.1 := by
        rw [hregionInter]
        exact hpBase
      have hpFrontier : p ∈ frontier (M.eraseTriangle T.1).toPlaneComplex.support := by
        rw [M.frontier_eraseTriangle_support T]
        exact Or.inr ⟨hremaining ▸ hpData.1, hpData.2⟩
      rw [hremaining, J'.frontier_closedRegion] at hpFrontier
      exact ⟨hpFrontier, hpData.2⟩
  have hedgeNormalize : ∀ i : ZMod J'.n,
      affineEquivHomeomorph E.symm '' J'.edgeSegment i =
        segment ℝ (E.symm (J'.vertex i)) (E.symm (J'.vertex (i + 1))) := by
    intro i
    exact affineEquivHomeomorph_image_segment E.symm _ _
  let L := J'.mapHomeomorph (affineEquivHomeomorph E.symm) hedgeNormalize
  have hLcarrier : L.carrier = E.symm '' J'.carrier :=
    J'.mapHomeomorph_carrier (affineEquivHomeomorph E.symm) hedgeNormalize
  have htraceL : L.carrier ∩ convexHull ℝ (Set.range kiteTrianglePosition) =
      segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
    apply Set.Subset.antisymm
    · rintro p ⟨hpL, hpTriangle⟩
      rw [hLcarrier] at hpL
      obtain ⟨q, hq, hqp⟩ := hpL
      have hqE : q = E p := by
        apply E.symm.injective
        simpa using hqp
      have hpWorld : E p ∈ J'.carrier ∩ M.triangleCarrier T.1 := by
        constructor
        · simpa [hqE] using hq
        · rw [← htriangleImage]
          exact ⟨p, hpTriangle, rfl⟩
      have hpBase := htraceWorld ▸ hpWorld
      rw [← hbaseImage] at hpBase
      obtain ⟨r, hr, hrp⟩ := hpBase
      exact E.injective hrp ▸ hr
    · intro p hpBase
      have hpWorldBase : E p ∈
          segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
        rw [← hbaseImage]
        exact ⟨p, hpBase, rfl⟩
      have hpWorld := htraceWorld.symm ▸ hpWorldBase
      constructor
      · rw [hLcarrier]
        exact ⟨E p, hpWorld.1, by simp⟩
      · rw [← htriangleImage] at hpWorld
        obtain ⟨r, hr, hrp⟩ := hpWorld.2
        exact E.injective hrp ▸ hr
  let F : Finset Plane :=
    {planePoint (-1) 0, planePoint 0 0, planePoint 1 0}
  have hF : ∀ p ∈ F, p ∈ L.carrier := by
    intro p hp
    have hpBase : p ∈ segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact left_mem_segment ℝ _ _
      · rw [baseSegment_eq_spokes]
        exact Or.inl (right_mem_segment ℝ _ _)
      · exact right_mem_segment ℝ _ _
    have : p ∈ L.carrier ∩ convexHull ℝ (Set.range kiteTrianglePosition) := by
      rw [htraceL]
      exact hpBase
    exact this.1
  obtain ⟨K, hKcarrier, hKF⟩ := L.exists_refinement_vertices F hF
  have hleft : K.IsVertexPoint (planePoint (-1) 0) := hKF _ (by simp [F])
  have hcenter : K.IsVertexPoint (planePoint 0 0) := hKF _ (by simp [F])
  have hright : K.IsVertexPoint (planePoint 1 0) := hKF _ (by simp [F])
  have htraceK : K.carrier ∩ convexHull ℝ (Set.range kiteTrianglePosition) =
      segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
    rw [hKcarrier, htraceL]
  let W := E ⁻¹' U
  have hW : IsOpen W := hU.preimage E.toAffineMap.continuous_of_finiteDimensional
  have htriangleW : convexHull ℝ (Set.range kiteTrianglePosition) ⊆ W := by
    intro p hp
    exact hTU (htriangleImage ▸ ⟨p, hp, rfl⟩)
  obtain ⟨δ, hδ, hpatchW, hfixK⟩ :=
    K.exists_thinKite_fixing_outside_triangle hleft hcenter hright htraceK
      W hW htriangleW
  let thin := thinKiteAmbientHomeomorph δ hδ
  let push := transportedThinKiteHomeomorph E δ hδ
  have push_apply (p : Plane) : push p = E (thin (E.symm p)) := rfl
  have hfixU : Set.EqOn push id Uᶜ := by
    intro p hp
    apply transportedThinKiteHomeomorph_eqOn_compl E δ hδ
    intro hpPatch
    obtain ⟨q, hq, rfl⟩ := hpPatch
    exact hp (hpatchW hq)
  have hfixWorld : Set.EqOn push id
      (J'.carrier \ M.triangleCarrier T.1) := by
    intro p hp
    have hpK : E.symm p ∈ K.carrier := by
      rw [hKcarrier, hLcarrier]
      exact ⟨p, hp.1, rfl⟩
    have hpNotTriangle : E.symm p ∉
        convexHull ℝ (Set.range kiteTrianglePosition) := by
      intro hpTriangle
      apply hp.2
      rw [← htriangleImage]
      exact ⟨E.symm p, hpTriangle, by simp⟩
    have hpFix := hfixK ⟨hpK, hpNotTriangle⟩
    change push p = p
    rw [push_apply, hpFix]
    simp
  have hnewFrontier : frontier (M.eraseTriangle T.1).toPlaneComplex.support =
      (frontier M.toPlaneComplex.support \ M.triangleCarrier T.1) ∪
        segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
    rw [M.frontier_eraseTriangle_support T, hremaining, hregionInter]
  have hfixOutside : Set.EqOn push id
      (frontier M.toPlaneComplex.support \ M.triangleCarrier T.1) := by
    intro p hp
    apply hfixWorld
    constructor
    · have hpNew : p ∈ frontier (M.eraseTriangle T.1).toPlaneComplex.support := by
        rw [hnewFrontier]
        exact Or.inl hp
      rwa [hremaining, J'.frontier_closedRegion] at hpNew
    · exact hp.2
  have hmove : push '' segment ℝ (M.freeTriangleOrder T k 0)
        (M.freeTriangleOrder T k 1) =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
        segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) :=
    by simpa only [push, h0, h1, h2] using
      transportedThinKiteHomeomorph_image_baseSegment E δ hδ
  have hpush : push '' frontier (M.eraseTriangle T.1).toPlaneComplex.support =
      frontier M.toPlaneComplex.support := by
    rw [hnewFrontier, Set.image_union, hmove]
    conv_rhs =>
      rw [M.frontier_eq_outside_triangle_union_apex_of_twoEdgeFree T k hfree]
    congr 1
    apply Set.Subset.antisymm
    · rintro p ⟨q, hq, rfl⟩
      rw [hfixOutside hq]
      exact hq
    · intro p hp
      exact ⟨p, hp, hfixOutside hp⟩
  let pull := push.symm
  have hpullFix : Set.EqOn pull id Uᶜ := by
    intro p hp
    have hpp : push p = p := hfixU hp
    exact push.symm_apply_eq.mpr hpp.symm
  have hpull : pull '' frontier M.toPlaneComplex.support =
      frontier (M.eraseTriangle T.1).toPlaneComplex.support := by
    rw [← hpush, Set.image_image]
    simp [pull]
  exact ⟨pull, J',
    transportedThinKiteHomeomorphSymmFinitePLOn E δ hδ B hB,
    hpullFix, hpull, hremaining⟩


end LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
end

/- Source module: AmbientStraightening -/
section
set_option autoImplicit false

namespace LeanEval.Topology.ClassificationOfSurfaces.Moise

open Set

private theorem image_eq_of_eqOn_compl (h : Plane ≃ₜ Plane) {B : Set Plane}
    (hfix : EqOn h id Bᶜ) : h '' B = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_contra hx
    have he : h (h y) = h y := hfix hx
    apply hx
    rwa [h.injective he]
  · intro hx
    refine ⟨h.symm x, ?_, h.apply_symm_apply x⟩
    by_contra hy
    have he : h (h.symm x) = h.symm x := hfix hy
    rw [h.apply_symm_apply] at he
    exact hy (he ▸ hx)

private theorem TriangleMesh.straightens_on_ambient_mesh
    (B : PlaneComplex) (hB : B.IsPure2) (U : Set Plane) (hU : IsOpen U) (hUB : U ⊆ B.support)
    (M : TriangleMesh) (J : PolygonalCircle)
    (hs : M.toPlaneComplex.support = J.closedRegion) (hMU : M.toPlaneComplex.support ⊆ U) :
    ∃ (h : Plane ≃ₜ Plane) (C : Set Plane), IsTriangle C ∧
      Nonempty (FinitePLHomeomorphOn h B.support) ∧
      h '' M.toPlaneComplex.support = C ∧ EqOn h id Uᶜ := by
  induction hcardM : M.triangles.card using Nat.strong_induction_on generalizing M J with
  | h n ih =>
    have htriangles : M.triangles.Nonempty := by
      by_contra hnone
      have hempty := Finset.not_nonempty_iff_eq_empty.mp hnone
      have hsupportEmpty : M.toPlaneComplex.support = ∅ := by
        simp [M.toPlaneComplex_support, hempty]
      have hvertex : J.vertex 0 ∈ J.closedRegion := by
        rw [J.closedRegion_eq_union]
        exact Or.inr (J.vertex_mem_carrier 0)
      rw [← hs, hsupportEmpty] at hvertex
      exact hvertex
    by_cases hcard : M.triangles.card = 1
    · refine ⟨Homeomorph.refl Plane, M.toPlaneComplex.support,
        M.isTriangle_support_of_card_triangles_eq_one hcard,
        ⟨FinitePLHomeomorphOn.refl B hB⟩, ?_, fun _ _ => rfl⟩
      exact image_id _
    · have hpos := Finset.card_pos.mpr htriangles
      have hmore : 1 < M.triangles.card := by omega
      obtain ⟨T, -, -, ⟨k, hfree⟩, -⟩ :=
        M.exists_two_geometricallyFreeTriangles_of_polygonalDisk J hs hmore
      all_goals
        have hTU : M.triangleCarrier T.val ⊆ U := by
          intro x hx
          apply hMU
          rw [M.toPlaneComplex_support]
          exact mem_iUnion_of_mem T.val (mem_iUnion_of_mem T.property hx)
        have hmove : ∃ (g : Plane ≃ₜ Plane) (J' : PolygonalCircle),
            Nonempty (FinitePLHomeomorphOn g B.support) ∧ EqOn g id Uᶜ ∧
            g '' frontier M.toPlaneComplex.support =
              frontier (M.eraseTriangle T.val).toPlaneComplex.support ∧
            (M.eraseTriangle T.val).toPlaneComplex.support = J'.closedRegion := by
          rcases hfree with hOne | hTwo
          · obtain ⟨g, J', F, hfix, hf, he⟩ :=
              PolygonalCircle.TriangleMesh.exists_ambient_mesh_move_of_oneEdgeFree
                M J hs T k hOne hmore B hB U hU hTU
            exact ⟨g, J', ⟨F⟩, hfix, hf, he⟩
          · obtain ⟨g, J', F, hfix, hf, he⟩ :=
              PolygonalCircle.TriangleMesh.exists_ambient_mesh_move_of_twoEdgeFree
                M J hs T k hTwo B hB U hU hTU
            exact ⟨g, J', ⟨F⟩, hfix, hf, he⟩
        obtain ⟨g, J', ⟨F⟩, hfix, hfrontier, hsupport⟩ := hmove
        have himage := PolygonalCircle.TriangleMesh.image_support_eq_of_polygonalDisk_frontier
          M J' htriangles g (M.eraseTriangle T.val) hfrontier hsupport
        have hcardErase := M.card_eraseTriangle_triangles T.property
        have hlt : (M.eraseTriangle T.val).triangles.card < n := by omega
        have hsubset := (M.eraseTriangle_support_subset T.val).trans hMU
        obtain ⟨q, C, hC, ⟨G⟩, hq, hqfix⟩ :=
          ih _ hlt (M.eraseTriangle T.val) J' hsupport hsubset rfl
        have hBimage : g '' B.support = B.support := image_eq_of_eqOn_compl g
          (fun _ hx => hfix (fun hu => hx (hUB hu)))
        refine ⟨g.trans q, C, hC, ⟨F.trans (G.congrSet hBimage.symm)⟩, ?_, ?_⟩
        · change (fun x => q (g x)) '' M.toPlaneComplex.support = C
          rw [← image_image, himage, hq]
        · intro x hx
          change q (g x) = x
          rw [hfix hx, id_eq]
          exact hqfix hx

theorem PolygonalCircle.straightens_on_ambient_mesh (J : PolygonalCircle)
    (B : PlaneComplex) (hB : B.IsPure2) {U : Set Plane} (hU : IsOpen U)
    (hUB : U ⊆ B.support) (hJU : J.closedRegion ⊆ U) :
    ∃ (h : Plane ≃ₜ Plane) (C : Set Plane), IsTriangle C ∧
      Nonempty (FinitePLHomeomorphOn h B.support) ∧
      h '' J.carrier = frontier C ∧ EqOn h id Uᶜ := by
  obtain ⟨h, C, hC, F, himage, hfix⟩ :=
    TriangleMesh.straightens_on_ambient_mesh B hB U hU hUB
      J.closedRegionMesh J J.closedRegionMesh_support
      (J.closedRegionMesh_support.trans_le hJU)
  rw [J.closedRegionMesh_support] at himage
  refine ⟨h, C, hC, F, ?_, hfix⟩
  rw [← J.frontier_closedRegion, h.image_frontier, himage]

end LeanEval.Topology.ClassificationOfSurfaces.Moise
end

/- Source module: MeshAsSimplicialComplex -/
section
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 as described in the upstream LICENSE.
-/


namespace LeanEval.Topology.ClassificationOfSurfaces.Moise

open Set

open Classical in
noncomputable def simplicialComplexOfPlaneComplex
    (K : PlaneComplex) : Geometry.SimplicialComplex ℝ Plane where
  faces := {s | ∃ t ∈ K.simplexes, s = t.image K.position}
  isRelLowerSet_faces := by
    rintro s ⟨t, ht, rfl⟩
    refine ⟨(K.nonempty_of_mem t ht).image K.position, ?_⟩
    intro u hu hune
    let v := t.filter fun x => K.position x ∈ u
    have hvimage : v.image K.position = u := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
        exact hyx ▸ (Finset.mem_filter.mp hy).2
      · intro hx
        have hxt : x ∈ t.image K.position := hu hx
        obtain ⟨y, hyt, hyx⟩ := Finset.mem_image.mp hxt
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyt, hyx ▸ hx⟩, hyx⟩
    have hvne : v.Nonempty := by
      obtain ⟨x, hx⟩ := hune
      rw [← hvimage] at hx
      obtain ⟨y, hy, -⟩ := Finset.mem_image.mp hx
      exact ⟨y, hy⟩
    exact ⟨v, K.down_closed t ht v (Finset.filter_subset _ _) hvne, hvimage.symm⟩
  indep := by
    rintro s ⟨t, ht, rfl⟩
    refine affineIndependent_finset_coe (K.affineIndependent t ht) ?_
    intro x hx
    obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hx
    exact ⟨⟨v, hv⟩, hvx⟩
  inter_subset_convexHull := by
    rintro s t ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have h := K.face_inter u hu v hv
    rw [← Finset.coe_inter, ← Finset.image_inter u v K.position_injective]
    simpa only [Finset.coe_image] using h.le

theorem mem_simplicialComplexOfPlaneComplex_faces_iff
    (K : PlaneComplex) {s : Finset Plane} :
    s ∈ (simplicialComplexOfPlaneComplex K).faces ↔
      ∃ t ∈ K.simplexes, s = t.image K.position :=
  Iff.rfl

theorem simplicialComplexOfPlaneComplex_faces_finite (K : PlaneComplex) :
    (simplicialComplexOfPlaneComplex K).faces.Finite := by
  change {s | ∃ t ∈ K.simplexes, s = t.image K.position}.Finite
  apply (K.simplexes.finite_toSet.image (fun t => t.image K.position)).subset
  rintro s ⟨t, ht, rfl⟩
  exact ⟨t, ht, rfl⟩

theorem simplicialComplexOfPlaneComplex_space (K : PlaneComplex) :
    (simplicialComplexOfPlaneComplex K).space = K.support := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := (simplicialComplexOfPlaneComplex K).mem_space_iff.mp hx
    obtain ⟨t, ht, rfl⟩ := hs
    apply Set.mem_iUnion₂.mpr
    exact ⟨t, ht, by simpa only [PlaneComplex.cellCarrier, Finset.coe_image] using hxs⟩
  · intro hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx
    apply (simplicialComplexOfPlaneComplex K).mem_space_iff.mpr
    refine ⟨t.image K.position, ⟨t, ht, rfl⟩, ?_⟩
    simpa only [PlaneComplex.cellCarrier, Finset.coe_image] using hxt

end LeanEval.Topology.ClassificationOfSurfaces.Moise
end

/- Source module: ReflectedTiles -/
section
set_option autoImplicit false

namespace Moise

open Set Topology

private abbrev interval := Icc (0 : ℝ) 1

noncomputable def unitTile : Set (ℝ × ℝ) := interval ×ˢ interval

noncomputable def unitTileInterior : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1

noncomputable def reflectedLine (i : ℤ) : ℝ ≃ᵃ[ℝ] ℝ :=
  if Even i then AffineEquiv.constVAdd ℝ ℝ (i : ℝ)
  else AffineEquiv.constVSub ℝ ((i : ℝ) + 1)

theorem reflectedLine_apply (i : ℤ) (x : ℝ) :
    reflectedLine i x = if Even i then (i : ℝ) + x else (i : ℝ) + 1 - x := by
  unfold reflectedLine
  split_ifs <;> rfl

noncomputable def tileInterval (i : ℤ) : Set ℝ := Icc (i : ℝ) ((i : ℝ) + 1)

theorem reflectedLine_mem_tile_iff {i : ℤ} {x : ℝ} :
    reflectedLine i x ∈ tileInterval i ↔ x ∈ interval := by
  rw [reflectedLine_apply]
  unfold tileInterval
  simp only [Set.mem_Icc]
  split_ifs <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem overlap_of_lt {i j : ℤ} (h : i < j) {x : ℝ}
    (hi : x ∈ tileInterval i) (hj : x ∈ tileInterval j) :
    j = i + 1 ∧ x = (j : ℝ) := by
  have hstep : i + 1 ≤ j := by omega
  have hstep' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hstep
  have hx : x = (j : ℝ) := le_antisymm (hi.2.trans hstep') hj.1
  have hj' : j ≤ i + 1 := by
    exact_mod_cast (show (j : ℝ) ≤ (i : ℝ) + 1 from hx ▸ hi.2)
  exact ⟨le_antisymm hj' hstep, hx⟩

theorem reflectedLine_eq_of_glued {i j : ℤ} {x y : ℝ}
    (hx : x ∈ interval) (hy : y ∈ interval)
    (he : reflectedLine i x = reflectedLine j y) : x = y := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hi := (reflectedLine_mem_tile_iff (i := i)).mpr hx
    have hj := (reflectedLine_mem_tile_iff (i := j)).mpr hy
    rw [← he] at hj
    obtain ⟨rfl, hab⟩ := overlap_of_lt hlt hi hj
    have hy' : reflectedLine (i + 1) y = ((i + 1 : ℤ) : ℝ) := he.symm.trans hab
    rw [reflectedLine_apply, Int.cast_add, Int.cast_one] at hab hy'
    by_cases hEven : Even i
    · have hNot : ¬ Even (i + 1) := by rw [even_add_one, ← Int.not_even_iff_odd]; exact not_not.mpr hEven
      rw [if_pos hEven] at hab
      rw [if_neg hNot] at hy'
      linarith
    · have hEven' : Even (i + 1) := by rwa [even_add_one, ← Int.not_even_iff_odd]
      rw [if_neg hEven] at hab
      rw [if_pos hEven'] at hy'
      linarith
  · subst j
    exact (reflectedLine i).injective he
  · have hi := (reflectedLine_mem_tile_iff (i := i)).mpr hx
    have hj := (reflectedLine_mem_tile_iff (i := j)).mpr hy
    rw [he] at hi
    obtain ⟨rfl, hab⟩ := overlap_of_lt hgt hj hi
    have hx' : reflectedLine (j + 1) x = ((j + 1 : ℤ) : ℝ) := he.trans hab
    rw [reflectedLine_apply, Int.cast_add, Int.cast_one] at hab hx'
    by_cases hEven : Even j
    · have hNot : ¬ Even (j + 1) := by rw [even_add_one, ← Int.not_even_iff_odd]; exact not_not.mpr hEven
      rw [if_pos hEven] at hab
      rw [if_neg hNot] at hx'
      linarith
    · have hEven' : Even (j + 1) := by rwa [even_add_one, ← Int.not_even_iff_odd]
      rw [if_neg hEven] at hab
      rw [if_pos hEven'] at hx'
      linarith

theorem reflectedLine_at_endpoint_of_overlap {i j : ℤ} (hij : i ≠ j) {x : ℝ}
    (hx : x ∈ interval) (hother : reflectedLine i x ∈ tileInterval j) : x = 0 ∨ x = 1 := by
  have hi := (reflectedLine_mem_tile_iff (i := i)).mpr hx
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨rfl, he⟩ := overlap_of_lt h hi hother
    rw [reflectedLine_apply, Int.cast_add, Int.cast_one] at he
    by_cases hEven : Even i
    · rw [if_pos hEven] at he
      exact Or.inr (by linarith)
    · rw [if_neg hEven] at he
      exact Or.inl (by linarith)
  · obtain ⟨he, hval⟩ := overlap_of_lt h hother hi
    rw [reflectedLine_apply] at hval
    by_cases hEven : Even i
    · rw [if_pos hEven] at hval
      exact Or.inl (by linarith)
    · rw [if_neg hEven] at hval
      exact Or.inr (by linarith)

theorem tileInterval_index_of_mem_open_unit {i : ℤ} {x : ℝ}
    (hx : x ∈ tileInterval i) (hopen : x ∈ Ioo (0 : ℝ) 1) : i = 0 := by
  apply le_antisymm
  · by_contra h
    have hi : (1 : ℤ) ≤ i := by omega
    have hc : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    exact (not_le_of_gt hopen.2) (hc.trans hx.1)
  · by_contra h
    have hi : i + 1 ≤ 0 := by omega
    have hc : (i : ℝ) + 1 ≤ 0 := by exact_mod_cast hi
    exact (not_le_of_gt hopen.1) (hx.2.trans hc)

noncomputable def reflectedTile (i : ℤ × ℤ) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  (reflectedLine i.1).prodCongr (reflectedLine i.2)

noncomputable def tileSquare (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  tileInterval i.1 ×ˢ tileInterval i.2

theorem reflectedTile_mem_iff {i : ℤ × ℤ} {x : ℝ × ℝ} :
    reflectedTile i x ∈ tileSquare i ↔ x ∈ unitTile := by
  change reflectedLine i.1 x.1 ∈ tileInterval i.1 ∧
      reflectedLine i.2 x.2 ∈ tileInterval i.2 ↔ x.1 ∈ interval ∧ x.2 ∈ interval
  rw [reflectedLine_mem_tile_iff, reflectedLine_mem_tile_iff]

theorem reflectedTile_eq_of_glued {i j : ℤ × ℤ} {x y : ℝ × ℝ}
    (hx : x ∈ unitTile) (hy : y ∈ unitTile) (he : reflectedTile i x = reflectedTile j y) : x = y := by
  apply Prod.ext
  · exact reflectedLine_eq_of_glued hx.1 hy.1 (congrArg Prod.fst he)
  · exact reflectedLine_eq_of_glued hx.2 hy.2 (congrArg Prod.snd he)

theorem reflectedTile_zero (p : ℝ × ℝ) : reflectedTile (0, 0) p = p := by
  apply Prod.ext <;> change reflectedLine 0 _ = _ <;> simp [reflectedLine_apply]

theorem tileSquare_cover (x : ℝ × ℝ) : ∃ i, x ∈ tileSquare i := by
  refine ⟨(⌊x.1⌋, ⌊x.2⌋), ?_⟩
  exact ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

theorem tileSquare_no_other_interior {i : ℤ × ℤ} {x : ℝ × ℝ}
    (hi : i ≠ (0, 0)) (hx : x ∈ tileSquare i) : x ∉ unitTileInterior := by
  intro h
  exact hi (Prod.ext (tileInterval_index_of_mem_open_unit hx.1 h.1)
    (tileInterval_index_of_mem_open_unit hx.2 h.2))

theorem tileSquare_locallyFinite : LocallyFinite tileSquare := by
  intro x
  let U : Set (ℝ × ℝ) := Ioo (x.1 - 1) (x.1 + 1) ×ˢ Ioo (x.2 - 1) (x.2 + 1)
  have hxU : x ∈ U := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have ho : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let R (a : ℝ) := Icc (⌊a - 2⌋ : ℤ) ⌈a + 1⌉
  have hR (a : ℝ) : (R a).Finite := Set.finite_Icc _ _
  refine ⟨U, ho.mem_nhds hxU, ((hR x.1).prod (hR x.2)).subset ?_⟩
  intro i hi
  obtain ⟨y, hyt, hyU⟩ := hi
  have hb {u a : ℝ} {k : ℤ} (hu : u ∈ tileInterval k) (hv : u ∈ Ioo (a - 1) (a + 1)) :
      k ∈ R a := by
    have h₁ : (↑(⌊a - 2⌋ : ℤ) : ℝ) ≤ k := (Int.floor_le _).trans (by linarith [hu.2, hv.1])
    have h₂ : (k : ℝ) ≤ (↑(⌈a + 1⌉ : ℤ) : ℝ) :=
      hu.1.trans (hv.2.le.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  exact ⟨hb hyt.1 hyU.1, hb hyt.2 hyU.2⟩

end Moise
end

/- Source module: AmbientDiamond -/
section
set_option autoImplicit false

open Set Topology

namespace LeanEval.Topology.ClassificationOfSurfaces.Moise

private noncomputable def diamondLinear : Plane ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p 0 / 2 + p 1 / 4, p 0 / 2 - p 1 / 4)
  invFun z := planePoint (z.1 + z.2) (2 * (z.1 - z.2))
  left_inv := by
    intro p
    change planePoint ((p 0 / 2 + p 1 / 4) + (p 0 / 2 - p 1 / 4))
      (2 * ((p 0 / 2 + p 1 / 4) - (p 0 / 2 - p 1 / 4))) = p
    rw [show (p 0 / 2 + p 1 / 4) + (p 0 / 2 - p 1 / 4) = p 0 by ring,
      show 2 * ((p 0 / 2 + p 1 / 4) - (p 0 / 2 - p 1 / 4)) = p 1 by ring]
    ext i
    fin_cases i <;> rfl
  right_inv := by
    intro z
    apply Prod.ext <;> simp only [planePoint_apply_zero, planePoint_apply_one] <;> ring
  map_add' := by
    intro p q
    apply Prod.ext <;> simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' := by
    intro a p
    apply Prod.ext <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private noncomputable def diamondFrame : Plane ≃ᵃ[ℝ] (ℝ × ℝ) :=
  diamondLinear.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ) (1 / 2, 1 / 2))

private theorem diamondFrame_apply (p : Plane) :
    diamondFrame p = (1 / 2 + (p 0 / 2 + p 1 / 4), 1 / 2 + (p 0 / 2 - p 1 / 4)) := rfl

private theorem mem_diamondFrame_tile (p : Plane) :
    diamondFrame p ∈ _root_.Moise.unitTile ↔ p ∈ diamondPatch := by
  rw [diamondFrame_apply, diamondPatch_eq_inDiamond]
  change (0 ≤ 1 / 2 + (p 0 / 2 + p 1 / 4) ∧ 1 / 2 + (p 0 / 2 + p 1 / 4) ≤ 1) ∧
      (0 ≤ 1 / 2 + (p 0 / 2 - p 1 / 4) ∧ 1 / 2 + (p 0 / 2 - p 1 / 4) ≤ 1) ↔ InDiamond p
  simp only [InDiamond, diamondSlackUR_eq, diamondSlackUL_eq, diamondSlackLR_eq, diamondSlackLL_eq]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private noncomputable def dilation (r : ℝ) (hr : r ≠ 0) : Plane ≃ₗ[ℝ] Plane where
  toFun p := r • p
  invFun p := r⁻¹ • p
  left_inv := by intro p; simp [smul_smul, hr]
  right_inv := by intro p; simp [smul_smul, hr]
  map_add' := smul_add r
  map_smul' := by intro a p; simp [smul_smul, mul_comm]

private theorem tileInterior_open :
    IsOpen _root_.Moise.unitTileInterior := isOpen_Ioo.prod isOpen_Ioo

theorem exists_ambient_diamond (J : PolygonalCircle) :
    ∃ (B : PlaneComplex) (F : Plane ≃ᵃ[ℝ] (ℝ × ℝ)), B.IsPure2 ∧
      B.support = F ⁻¹' _root_.Moise.unitTile ∧
      IsOpen (F ⁻¹' _root_.Moise.unitTileInterior) ∧
      F ⁻¹' _root_.Moise.unitTileInterior ⊆ B.support ∧
      J.closedRegion ⊆ F ⁻¹' _root_.Moise.unitTileInterior := by
  obtain ⟨r, hr, hb⟩ := J.isCompact_closedRegion.isBounded.subset_ball_lt 0 (0 : Plane)
  let D := diamondFanMesh 0 (by norm_num) (by norm_num)
  let A : Plane ≃ᵃ[ℝ] Plane := (dilation (2 * r) (by positivity)).toAffineEquiv
  let B := (D.mapAffineEquiv A).toPlaneComplex
  let F := A.symm.trans diamondFrame
  have hB : B.support = F ⁻¹' _root_.Moise.unitTile := by
    change (D.mapAffineEquiv A).toPlaneComplex.support = _
    rw [D.mapAffineEquiv_support A, diamondFanMesh_support]
    ext p
    change p ∈ A '' diamondPatch ↔ diamondFrame (A.symm p) ∈ _root_.Moise.unitTile
    rw [mem_diamondFrame_tile]
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [A.symm_apply_apply] using hq
    · intro hq
      exact ⟨A.symm p, hq, A.apply_symm_apply p⟩
  refine ⟨B, F, (D.mapAffineEquiv A).toPlaneComplex_isPure2, hB,
    tileInterior_open.preimage F.toAffineMap.continuous_of_finiteDimensional, ?_, ?_⟩
  · intro x hx
    rw [hB]
    exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  · intro p hp
    have hpnorm : ‖p‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hb hp
    have hNormQ : ‖A.symm p‖ < (1 / 2 : ℝ) := by
      change ‖(2 * r)⁻¹ • p‖ < _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply (lt_div_iff₀ (show 0 < (2 : ℝ) by norm_num)).mpr
      calc
        (2 * r)⁻¹ * ‖p‖ * 2 = (2 * r)⁻¹ * 2 * ‖p‖ := by ring
        _ = r⁻¹ * ‖p‖ := by field_simp
        _ < 1 := by
          simpa only [div_eq_mul_inv, mul_comm] using (div_lt_one hr).mpr hpnorm
    have h₀ : |(A.symm p) 0| < (1 / 2 : ℝ) :=
      (PiLp.norm_apply_le (A.symm p) 0).trans_lt hNormQ
    have h₁ : |(A.symm p) 1| < (1 / 2 : ℝ) :=
      (PiLp.norm_apply_le (A.symm p) 1).trans_lt hNormQ
    change diamondFrame (A.symm p) ∈ _root_.Moise.unitTileInterior
    rw [diamondFrame_apply]
    obtain ⟨h₀a, h₀b⟩ := abs_lt.mp h₀
    obtain ⟨h₁a, h₁b⟩ := abs_lt.mp h₁
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem FinitePLHomeomorphOn.affine_equiv_on_mesh_faces
    {h : Plane ≃ₜ Plane} {A : Set Plane} (F : FinitePLHomeomorphOn h A) :
    ∀ s ∈ (simplicialComplexOfPlaneComplex F.complex).faces,
      ∃ a : Plane ≃ᵃ[ℝ] Plane, EqOn h a (convexHull ℝ (s : Set Plane)) := by
  classical
  intro s hs
  obtain ⟨u, hu, rfl⟩ := (mem_simplicialComplexOfPlaneComplex_faces_iff _).mp hs
  obtain ⟨t, ht, hut, hcard⟩ := F.pure u hu
  have hinterior : (interior (F.complex.cellCarrier t)).Nonempty := by
    rw [PlaneComplex.cellCarrier]
    have hrange : Set.range (fun v : t => F.complex.position v) =
        F.complex.position '' (t : Set F.complex.Vertex) := by
      ext x
      simp
    rw [← hrange]
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    exact ((F.complex.affineIndependent t ht).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
      (by simp [hcard, Plane])
  obtain ⟨a, heq⟩ := F.affineOn t ht
  have hInjOn : Set.InjOn a (F.complex.cellCarrier t) := by
    intro x hx y hy he
    apply h.injective
    rwa [heq hx, heq hy]
  have hInj := affineMap_injective_of_injOn_of_interior_nonempty a hinterior hInjOn
  have hlin : Function.Injective a.linear := a.linear_injective_iff.mpr hInj
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hlin
  let e : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.ofBijective (a.linear_bijective_iff.mp ⟨hlin, hsurj⟩)
  refine ⟨e, ?_⟩
  rw [Finset.coe_image]
  exact heq.mono (convexHull_mono (Set.image_mono hut))

end LeanEval.Topology.ClassificationOfSurfaces.Moise
end

/- Source module: ReflectedComplex -/
section
set_option autoImplicit false

open Set Topology

namespace Moise

open Geometry (SimplicialComplex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hull_mem_extreme {B F S : Set E} {x : E}
    (hB : Convex ℝ B) (hF : IsExtreme ℝ B F) (hS : S ⊆ B)
    (hx : x ∈ convexHull ℝ S) (hxF : x ∈ F) : x ∈ convexHull ℝ (S ∩ F) := by
  let C : Set E := {z ∈ B | z ∈ F → z ∈ convexHull ℝ (S ∩ F)}
  have hSC : S ⊆ C := fun z hz => ⟨hS hz, fun hzF => subset_convexHull ℝ _ ⟨hz, hzF⟩⟩
  have hC : Convex ℝ C := by
    intro a ha b hb r s hr hs hrs
    refine ⟨hB ha.1 hb.1 hr hs hrs, ?_⟩
    intro hz
    by_cases hzr : r = 0
    · have h1 : s = 1 := by linarith
      simp only [hzr, h1, zero_smul, one_smul, zero_add] at hz ⊢
      exact hb.2 hz
    by_cases hzs : s = 0
    · have h1 : r = 1 := by linarith
      simp only [h1, hzs, zero_smul, one_smul, add_zero] at hz ⊢
      exact ha.2 hz
    have hseg : r • a + s • b ∈ openSegment ℝ a b :=
      ⟨r, s, lt_of_le_of_ne hr (Ne.symm hzr), lt_of_le_of_ne hs (Ne.symm hzs), hrs, rfl⟩
    have haF := hF.left_mem_of_mem_openSegment ha.1 hb.1 hz hseg
    have hbF := hF.right_mem_of_mem_openSegment ha.1 hb.1 hz hseg
    exact (convex_convexHull ℝ _) (ha.2 haF) (hb.2 hbF) hr hs hrs
  exact (convexHull_min hSC hC hx).2 hxF

private theorem convexHull_mem_boundary_slice (f : E →ᵃ[ℝ] ℝ) {B : Set E} {c : ℝ}
    (hB : B ⊆ f ⁻¹' Icc (0 : ℝ) 1) (hc : c = 0 ∨ c = 1) :
    IsExtreme ℝ B (B ∩ {z | f z = c}) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  intro a ha b hb z hz hzab
  rw [openSegment_eq_image_lineMap] at hzab
  obtain ⟨t, ht, rfl⟩ := hzab
  have ha' := hB ha
  have hb' := hB hb
  obtain ⟨ha₀, ha₁⟩ := ha'
  obtain ⟨hb₀, hb₁⟩ := hb'
  have hmid : (1 - t) * f a + t * f b = c := by
    simpa only [Set.mem_setOf_eq, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] using hz.2
  refine ⟨ha, ?_⟩
  change f a = c
  rcases hc with rfl | rfl
  · by_contra hn
    have hpos := mul_pos (sub_pos.mpr ht.2) (lt_of_le_of_ne ha₀ (Ne.symm hn))
    have hnon := mul_nonneg ht.1.le hb₀
    linarith
  · by_contra hn
    have hpos := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr (lt_of_le_of_ne ha₁ hn))
    have hnon := mul_nonneg ht.1.le (sub_nonneg.mpr hb₁)
    nlinarith only [hmid, hpos, hnon]

private noncomputable def tileTransform (frame : E ≃ᵃ[ℝ] (ℝ × ℝ)) (i : ℤ × ℤ) : E ≃ᵃ[ℝ] E :=
  (frame.trans (reflectedTile i)).trans frame.symm

private theorem frame_tileTransform (frame : E ≃ᵃ[ℝ] (ℝ × ℝ)) (i : ℤ × ℤ) (x : E) :
    frame (tileTransform frame i x) = reflectedTile i (frame x) := by
  exact frame.apply_symm_apply _

private theorem mem_tileTransform_iff (frame : E ≃ᵃ[ℝ] (ℝ × ℝ)) (i : ℤ × ℤ) (x : E) :
    frame (tileTransform frame i x) ∈ tileSquare i ↔ frame x ∈ unitTile := by
  rw [frame_tileTransform, reflectedTile_mem_iff]

private theorem extreme_tile_overlap (frame : E ≃ᵃ[ℝ] (ℝ × ℝ)) {i j : ℤ × ℤ} {x : E}
    (hx : frame x ∈ unitTile) (he : tileTransform frame i x = tileTransform frame j x) :
    ∃ F : Set E, IsExtreme ℝ (frame ⁻¹' unitTile) F ∧ x ∈ F ∧
      ∀ z ∈ F, tileTransform frame i z = tileTransform frame j z := by
  let B := frame ⁻¹' unitTile
  let f₁ : E →ᵃ[ℝ] ℝ := (AffineMap.fst : (ℝ × ℝ) →ᵃ[ℝ] ℝ).comp frame.toAffineMap
  let f₂ : E →ᵃ[ℝ] ℝ := (AffineMap.snd : (ℝ × ℝ) →ᵃ[ℝ] ℝ).comp frame.toAffineMap
  let F₁ := B ∩ {z | i.1 ≠ j.1 → f₁ z = f₁ x}
  let F₂ := B ∩ {z | i.2 ≠ j.2 → f₂ z = f₂ x}
  have hxj := (mem_tileTransform_iff frame j x).2 hx
  rw [← he, frame_tileTransform] at hxj
  have hF₁ : IsExtreme ℝ B F₁ := by
    by_cases h : i.1 = j.1
    · simpa [F₁, h] using IsExtreme.refl ℝ B
    · have h0 : f₁ x = 0 ∨ f₁ x = 1 :=
        reflectedLine_at_endpoint_of_overlap h hx.1 hxj.1
      have hext := convexHull_mem_boundary_slice f₁ (B := B) (fun _ hz => hz.1) h0
      simpa [F₁, h] using hext
  have hF₂ : IsExtreme ℝ B F₂ := by
    by_cases h : i.2 = j.2
    · simpa [F₂, h] using IsExtreme.refl ℝ B
    · have h0 : f₂ x = 0 ∨ f₂ x = 1 :=
        reflectedLine_at_endpoint_of_overlap h hx.2 hxj.2
      have hext := convexHull_mem_boundary_slice f₂ (B := B) (fun _ hz => hz.2) h0
      simpa [F₂, h] using hext
  refine ⟨F₁ ∩ F₂, hF₁.inter hF₂, ⟨⟨hx, fun _ => rfl⟩, ⟨hx, fun _ => rfl⟩⟩, ?_⟩
  intro z hz
  apply frame.injective
  rw [frame_tileTransform, frame_tileTransform]
  have hxx := congrArg frame he
  rw [frame_tileTransform, frame_tileTransform] at hxx
  apply Prod.ext
  · change reflectedLine i.1 (frame z).1 = reflectedLine j.1 (frame z).1
    by_cases h : i.1 = j.1
    · rw [h]
    · rw [show (frame z).1 = (frame x).1 from hz.1.2 h]
      exact congrArg Prod.fst hxx
  · change reflectedLine i.2 (frame z).2 = reflectedLine j.2 (frame z).2
    by_cases h : i.2 = j.2
    · rw [h]
    · rw [show (frame z).2 = (frame x).2 from hz.2.2 h]
      exact congrArg Prod.snd hxx

private theorem transformed_hull (T : E ≃ᵃ[ℝ] E) (s : Finset E) :
    convexHull ℝ (↑(s.map T.toEquiv.toEmbedding) : Set E) = T '' convexHull ℝ (s : Set E) := by
  rw [Finset.coe_map]
  exact (T.toAffineMap.image_convexHull (s : Set E)).symm

private theorem transformed_faces_inter (K : SimplicialComplex ℝ E)
    (frame : E ≃ᵃ[ℝ] (ℝ × ℝ)) (hspace : K.space = frame ⁻¹' unitTile)
    {i j : ℤ × ℤ} {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    convexHull ℝ (↑(s.map (tileTransform frame i).toEquiv.toEmbedding) : Set E) ∩
      convexHull ℝ (↑(t.map (tileTransform frame j).toEquiv.toEmbedding) : Set E) ⊆
      convexHull ℝ
        ((↑(s.map (tileTransform frame i).toEquiv.toEmbedding) : Set E) ∩
          ↑(t.map (tileTransform frame j).toEquiv.toEmbedding)) := by
  classical
  intro z hz
  rw [transformed_hull, transformed_hull] at hz
  obtain ⟨⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩ := hz
  have hxU : frame x ∈ unitTile := by
    simpa only [hspace, Set.mem_preimage] using K.convexHull_subset_space hs hx
  have hyU : frame y ∈ unitTile := by
    simpa only [hspace, Set.mem_preimage] using K.convexHull_subset_space ht hy
  have hxy : x = y := by
    apply frame.injective
    have he := congrArg frame (hxz.trans hyz.symm)
    rw [frame_tileTransform, frame_tileTransform] at he
    exact reflectedTile_eq_of_glued hxU hyU he
  subst y
  obtain ⟨F, hF, hxF, heF⟩ := extreme_tile_overlap frame hxU (hxz.trans hyz.symm)
  have hx' : x ∈ convexHull ℝ ((s : Set E) ∩ t) := K.inter_subset_convexHull hs ht ⟨hx, hy⟩
  have hB : Convex ℝ (frame ⁻¹' unitTile) :=
    (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))).affine_preimage frame.toAffineMap
  have hS : (s : Set E) ∩ t ⊆ frame ⁻¹' unitTile := by
    intro p hp
    rw [← hspace]
    exact K.convexHull_subset_space hs (subset_convexHull ℝ _ hp.1)
  have hx'' := hull_mem_extreme hB hF hS hx' hxF
  have htarget :
      tileTransform frame i '' (((s : Set E) ∩ t) ∩ F) ⊆
        ((↑(s.map (tileTransform frame i).toEquiv.toEmbedding) : Set E) ∩
          ↑(t.map (tileTransform frame j).toEquiv.toEmbedding)) := by
    rintro p ⟨v, ⟨⟨hvS, hvT⟩, hvF⟩, rfl⟩
    simp only [Finset.coe_map, Equiv.coe_toEmbedding]
    exact ⟨⟨v, hvS, rfl⟩, ⟨v, hvT, (heF v hvF).symm⟩⟩
  apply convexHull_mono htarget
  change z ∈ convexHull ℝ ((tileTransform frame i).toAffineMap '' _)
  rw [← (tileTransform frame i).toAffineMap.image_convexHull]
  exact ⟨x, hx'', hxz⟩

noncomputable def reflectedComplex (K : SimplicialComplex ℝ E)
    (frame : E ≃ᵃ[ℝ] (ℝ × ℝ)) (hspace : K.space = frame ⁻¹' unitTile) :
    SimplicialComplex ℝ E := by
  classical
  let T := tileTransform frame
  refine {
    faces := {s | ∃ (i : ℤ × ℤ) (t : Finset E), t ∈ K.faces ∧ s = t.map (T i).toEquiv.toEmbedding}
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨i, t, ht, rfl⟩
    refine ⟨(K.nonempty_of_mem_faces ht).map, ?_⟩
    intro s hs hne
    let u := s.map (T i).symm.toEquiv.toEmbedding
    have hm : u.map (T i).toEquiv.toEmbedding = s := by
      have he : (T i).symm.toEquiv.toEmbedding.trans (T i).toEquiv.toEmbedding =
          Function.Embedding.refl E := by
        ext x
        exact (T i).apply_symm_apply x
      simp only [u, Finset.map_map, he, Finset.map_refl]
    have hu : u ⊆ t := (Finset.map_subset_map (f := (T i).toEquiv.toEmbedding)).mp (hm.symm ▸ hs)
    exact ⟨i, u, K.down_closed ht hu hne.map, hm.symm⟩
  · rintro _ ⟨i, t, ht, rfl⟩
    let e := Finset.equivMap (T i).toEquiv.toEmbedding t
    have hind := ((K.indep ht).map' (T i).toAffineMap (T i).injective).comp_embedding e.symm.toEmbedding
    have he : ((T i).toAffineMap ∘ (fun v : t => (v.val : E))) ∘ e.symm.toEmbedding = Subtype.val := by
      funext v
      exact congrArg Subtype.val (e.apply_symm_apply v)
    rwa [he] at hind
  · rintro _ _ ⟨i, s, hs, rfl⟩ ⟨j, t, ht, rfl⟩
    exact transformed_faces_inter K frame hspace hs ht

theorem reflectedComplex_space (K : SimplicialComplex ℝ E)
    (frame : E ≃ᵃ[ℝ] (ℝ × ℝ)) (hspace : K.space = frame ⁻¹' unitTile) :
    (reflectedComplex K frame hspace).space = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := tileSquare_cover (frame x)
  let y := (tileTransform frame i).symm x
  have hy : y ∈ K.space := by
    rw [hspace]
    apply (mem_tileTransform_iff frame i y).1
    rwa [(tileTransform frame i).apply_symm_apply x]
  obtain ⟨s, hs, hys⟩ := K.mem_space_iff.mp hy
  apply (reflectedComplex K frame hspace).mem_space_iff.mpr
  refine ⟨s.map (tileTransform frame i).toEquiv.toEmbedding, ⟨i, s, hs, rfl⟩, ?_⟩
  rw [transformed_hull]
  exact ⟨y, hys, (tileTransform frame i).apply_symm_apply x⟩

theorem reflectedComplex_locallyFinite (K : SimplicialComplex ℝ E) [Finite K.faces]
    (frame : E ≃ᵃ[ℝ] (ℝ × ℝ)) (hspace : K.space = frame ⁻¹' unitTile) :
    LocallyFinite (fun s : (reflectedComplex K frame hspace).faces =>
      convexHull ℝ (↑s.val : Set E)) := by
  let D := reflectedComplex K frame hspace
  let f (p : (ℤ × ℤ) × K.faces) : D.faces :=
    ⟨p.2.val.map (tileTransform frame p.1).toEquiv.toEmbedding, ⟨p.1, p.2.val, p.2.property, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, i, t, ht, rfl⟩
    exact ⟨(i, ⟨t, ht⟩), rfl⟩
  apply LocallyFinite.of_comp_surjective hf
  have hloc := tileSquare_locallyFinite.preimage_continuous frame.toAffineMap.continuous_of_finiteDimensional
  intro x
  obtain ⟨U, hU, hfin⟩ := hloc x
  refine ⟨U, hU, (hfin.prod (Set.toFinite (Set.univ : Set K.faces))).subset ?_⟩
  rintro ⟨i, s⟩ ⟨p, hp, hpU⟩
  refine ⟨⟨p, ?_, hpU⟩, Set.mem_univ s⟩
  change p ∈ convexHull ℝ (↑(s.val.map (tileTransform frame i).toEquiv.toEmbedding) : Set E) at hp
  rw [transformed_hull] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  apply (mem_tileTransform_iff frame i q).2
  simpa only [hspace, Set.mem_preimage] using K.convexHull_subset_space s.property hq


theorem reflectedComplex_affine_pieces (K : SimplicialComplex ℝ E)
    (frame : E ≃ᵃ[ℝ] (ℝ × ℝ)) (hspace : K.space = frame ⁻¹' unitTile)
    {H : E ≃ₜ E} (hfix : EqOn H id (frame ⁻¹' unitTileInterior)ᶜ)
    (hpiece : ∀ s ∈ K.faces, ∃ A : E ≃ᵃ[ℝ] E, EqOn H A (convexHull ℝ (s : Set E))) :
    ∀ s ∈ (reflectedComplex K frame hspace).faces,
      ∃ A : E ≃ᵃ[ℝ] E, EqOn H A (convexHull ℝ (s : Set E)) := by
  rintro _ ⟨i, s, hs, rfl⟩
  rw [transformed_hull]
  by_cases hi : i = (0, 0)
  · subst i
    have he (x : E) : tileTransform frame (0, 0) x = x := by
      apply frame.injective
      rw [frame_tileTransform, reflectedTile_zero]
    obtain ⟨A, hA⟩ := hpiece s hs
    refine ⟨A, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa only [he x] using hA hx
  · refine ⟨AffineEquiv.refl ℝ E, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    apply hfix
    have hxU : frame x ∈ unitTile := by
      simpa only [hspace, Set.mem_preimage] using K.convexHull_subset_space hs hx
    exact tileSquare_no_other_interior hi ((mem_tileTransform_iff frame i x).2 hxU)

end Moise
end

/- Source module: SchoenfliesComplete -/
section
set_option autoImplicit false

open Set
open Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise

private theorem range_standardPlaneTriangle :
    Set.range standardTrianglePosition =
      ({(0 : EuclideanSpace ℝ (Fin 2)),
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h₀ : standardTrianglePosition 0 = (0 : Plane) := by
    ext i
    fin_cases i <;> rfl
  have h₁ : standardTrianglePosition 1 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0] := rfl
  have h₂ : standardTrianglePosition 2 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1] := rfl
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl h₀
    · exact Or.inr (Or.inl h₁)
    · exact Or.inr (Or.inr h₂)
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨0, h₀⟩
    · exact ⟨1, h₁⟩
    · exact ⟨2, h₂⟩

theorem solution (P : EuclideanComplex 2)
    (hfin : P.IsFinite) (hdim : ∀ σ ∈ P.simplices, σ.dim ≤ 1)
    (hS1 : Nonempty (P.polyhedron ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∃ (K₁ K₂ : EuclideanComplex 2),
      K₁.polyhedron = Set.univ ∧ K₂.polyhedron = Set.univ ∧
      ∃ f : K₁.polyhedron ≃ₜ K₂.polyhedron,
        IsPLHomeomorph K₁ K₂ f ∧
        Subtype.val '' (f '' (Subtype.val ⁻¹' P.polyhedron)) =
          frontier (convexHull ℝ
            ({(0 : EuclideanSpace ℝ (Fin 2)),
              (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
              (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨J, hJP⟩ := exists_polygonalCircle_of_complex P hfin hdim hS1
  obtain ⟨B, frame, hBpure, hB, hU, hUB, hJU⟩ := exists_ambient_diamond J
  obtain ⟨h, C, hC, ⟨F⟩, himage, hfix⟩ := J.straightens_on_ambient_mesh B hBpure hU hUB hJU
  let K := simplicialComplexOfPlaneComplex F.complex
  let : Finite K.faces := (simplicialComplexOfPlaneComplex_faces_finite F.complex).to_subtype
  have hK : K.space = frame ⁻¹' unitTile :=
    (simplicialComplexOfPlaneComplex_space F.complex).trans (F.support_eq.trans hB)
  let L := reflectedComplex K frame hK
  have hL := reflectedComplex_space K frame hK
  have hloc := reflectedComplex_locallyFinite K frame hK
  have hlocaff := reflectedComplex_affine_pieces K frame hK hfix F.affine_equiv_on_mesh_faces
  obtain ⟨p, hp, rfl⟩ := hC
  let a := triangleAffineEquiv p standardTrianglePosition hp standardTrianglePosition_affineIndependent
  let g := triangleAffineHomeomorph p standardTrianglePosition hp standardTrianglePosition_affineIndependent
  have hGimage : (h.trans g) '' P.polyhedron =
      frontier (convexHull ℝ (Set.range standardTrianglePosition)) := by
    rw [← hJP]
    change (fun x => g (h x)) '' J.carrier = _
    rw [← Set.image_image, himage, g.image_frontier]
    congr 1
    exact triangleAffineEquiv_image_convexHull p standardTrianglePosition hp standardTrianglePosition_affineIndependent
  rw [range_standardPlaneTriangle] at hGimage
  refine lift_from_affine_pieces L hL hloc (h.trans g) P.polyhedron _ hGimage ?_
  intro s hs
  obtain ⟨e, he⟩ := hlocaff s hs
  exact ⟨e.trans a, fun x hx => congrArg a (he hx)⟩

#print axioms solution
end
