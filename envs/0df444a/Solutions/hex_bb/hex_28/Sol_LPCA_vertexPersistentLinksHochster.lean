-- Prove2me | solution 1 for LPCA.vertexPersistentLinksHochster
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-15T01:01:49.828644+00:00
-- url     : https://prove2.me/submissions/9003ac83-0938-4ebf-a77f-bb0d11abfdcd

import Definitions.hex_d0.hex_4b.Def_LPCA_Solutions_LPCA_VertexHochsterPersistence_MinusOne20261025_Defs
import Definitions.hex_04.hex_4f.Def_LPCA_Solutions_LPCA_AmbientHochsterRanks_Defs
import Definitions.hex_2f.hex_05.Def_LPCA_Solutions_LPCA_ComplementLinkIdentities_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

/-! Helpers copied verbatim (in dependency order, original names) from the certified
tree: `Solutions/LPCA_FamilyHochsterPersistence.lean` (moduleMapRank, ...),
`Solutions/LPCA_VertexHochsterPersistence.lean` (vertexPersistentNumber, ...),
`Solutions/LPCA_FaceLabelNaturality.lean` (reducedFaceLabelCohomologyIso, ...),
`Solutions/LPCA_AmbientHochsterRanks.lean` (ambient-label Theorem 3.8). -/

namespace LPCA

open CategoryTheory CategoryTheory.Limits

universe u

variable (k : Type u) [Field k]


/-- Rank is the dimension of the image of the actual linear map. -/
noncomputable def moduleMapRank {A B : ModuleCat.{u} k} (f : A ⟶ B) : ℕ :=
  Module.finrank k (LinearMap.range f.hom)

theorem moduleMapRank_iso_square {A B X Y : ModuleCat.{u} k}
    (e : A ≅ X) (f : B ≅ Y) (a : A ⟶ B) (b : X ⟶ Y)
    (h : a ≫ f.hom = e.hom ≫ b) : moduleMapRank k a = moduleMapRank k b := by
  have hc : f.hom.hom.comp a.hom = b.hom.comp e.hom.hom :=
    congrArg (fun z => z.hom) h
  have hr : (LinearMap.range a.hom).map f.hom.hom = LinearMap.range b.hom := by
    rw [← LinearMap.range_comp, hc]
    exact LinearMap.range_comp_of_range_eq_top b.hom
      (show LinearMap.range e.hom.hom = ⊤ from LinearEquiv.range e.toLinearEquiv)
  exact (f.toLinearEquiv.finrank_map_eq (LinearMap.range a.hom)).symm.trans
    (congrArg (fun p : Submodule k Y => Module.finrank k p) hr)

theorem persistenceMapRank_iso {I : Type*} [Category* I]
    {F G : I ⥤ ModuleCat.{u} k} (e : F ≅ G) {s t : I} (h : s ⟶ t) :
    moduleMapRank k (F.map h) = moduleMapRank k (G.map h) :=
  moduleMapRank_iso_square k (e.app s) (e.app t) _ _ (e.hom.naturality h)


end LPCA

namespace LPCA

open CategoryTheory CategoryTheory.Limits

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- Definition 3.7: image dimension of the original homogeneous map,
from real level t to level s for s <= t. -/
noncomputable def vertexPersistentNumber (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (a : V → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t) : ℕ :=
  moduleMapRank k ((supportCohomologyPiecePersistence k rank K f hf
    (vertexSupport i) a q).map
      (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst)))

/-- Theorem 3.8, equality of actual map ranks in the deletion branch. -/
theorem vertexPersistentNumber_zeroDegree (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (a : V → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t)
    (ha : a i = 0) (hb : positiveSupport (a ∘ complementEmbedding i) = ∅) :
    vertexPersistentNumber k rank K f hf i a q s t hst =
      moduleMapRank k (reducedFaceCohomologyRestriction k ((complementEmbedding i).trans rank)
        (link_faces_mono (deletionComplementFamily_mono K f hf i hst)
          (negativeSupport (a ∘ complementEmbedding i)))
        ((q : ℤ) - ((negativeSupport (a ∘ complementEmbedding i)).card : ℤ) - 1)) :=
  persistenceMapRank_iso k (zeroDegreeVertexHochsterPersistenceIso k rank K f hf i a q ha hb)
    (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))

theorem vertexPersistentNumber_positiveDegree (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (a : V → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t)
    (ha : 0 < a i) (hb : positiveSupport (a ∘ complementEmbedding i) = ∅) :
    vertexPersistentNumber k rank K f hf i a q s t hst =
      moduleMapRank k (reducedFaceCohomologyRestriction k ((complementEmbedding i).trans rank)
        (link_faces_mono (linkComplementFamily_mono K f hf i hst)
          (negativeSupport (a ∘ complementEmbedding i)))
        ((q : ℤ) - ((negativeSupport (a ∘ complementEmbedding i)).card : ℤ) - 1)) :=
  persistenceMapRank_iso k (positiveDegreeVertexHochsterPersistenceIso k rank K f hf i a q ha hb)
    (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))

end LPCA

namespace LPCA

open CategoryTheory HomologicalComplex

universe u

variable {V W : Type u} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

variable (k : Type u) [Field k]

noncomputable def reducedFaceLabelCohomologyIso (rank : V ↪ ℕ)
    (K : Complex V) (e : W ↪ V)
    (hK : ∀ F ∈ K.faces, ∀ v ∈ F, v ∈ Set.range e) (r : ℤ) :
    reducedFaceCohomology k rank K r ≅
      reducedFaceCohomology k (e.trans rank) (restrictComplex K e) r :=
  (homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) r).mapIso
    (offsetFaceLabelComplexIso k rank K e hK (-1))

@[reassoc] theorem reducedFaceLabelCohomologyIso_restriction (rank : V ↪ ℕ)
    {K L : Complex V} (h : K.faces ⊆ L.faces) (e : W ↪ V)
    (hK : ∀ F ∈ K.faces, ∀ v ∈ F, v ∈ Set.range e)
    (hL : ∀ F ∈ L.faces, ∀ v ∈ F, v ∈ Set.range e) (r : ℤ) :
    reducedFaceCohomologyRestriction k rank h r ≫
        (reducedFaceLabelCohomologyIso k rank K e hK r).hom =
      (reducedFaceLabelCohomologyIso k rank L e hL r).hom ≫
        reducedFaceCohomologyRestriction k (e.trans rank) (restrictComplex_faces_mono h e) r := by
  change homologyMap (offsetFaceRestriction k rank h (-1)) r ≫
      homologyMap (offsetFaceLabelComplexIso k rank K e hK (-1)).hom r =
    homologyMap (offsetFaceLabelComplexIso k rank L e hL (-1)).hom r ≫ _
  rw [← homologyMap_comp, offsetFaceLabelComplexIso_restriction k rank h e hK hL (-1),
    homologyMap_comp]
  rfl

end LPCA

namespace LPCA

open CategoryTheory

universe u

variable {V W : Type u} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable (k : Type u) [Field k]

theorem reducedFaceMapRank_congr (rank : V ↪ ℕ)
    {K K' L L' : Complex V} (h : K.faces ⊆ L.faces) (h' : K'.faces ⊆ L'.faces)
    (hK : K = K') (hL : L = L') (r : ℤ) :
    moduleMapRank k (reducedFaceCohomologyRestriction k rank h r) =
      moduleMapRank k (reducedFaceCohomologyRestriction k rank h' r) :=
  moduleMapRank_iso_square k
    (eqToIso (congrArg (fun A => reducedFaceCohomology k rank A r) hL))
    (eqToIso (congrArg (fun A => reducedFaceCohomology k rank A r) hK)) _ _
    (reducedFaceCohomologyRestriction_congr k rank h h' hK hL r)

theorem reducedFaceMapRank_labels (rank : V ↪ ℕ)
    {K L : Complex V} (h : K.faces ⊆ L.faces) (e : W ↪ V)
    (hK : ∀ F ∈ K.faces, ∀ v ∈ F, v ∈ Set.range e)
    (hL : ∀ F ∈ L.faces, ∀ v ∈ F, v ∈ Set.range e) (r : ℤ) :
    moduleMapRank k (reducedFaceCohomologyRestriction k rank h r) =
      moduleMapRank k (reducedFaceCohomologyRestriction k (e.trans rank)
        (restrictComplex_faces_mono h e) r) :=
  moduleMapRank_iso_square k
    (reducedFaceLabelCohomologyIso k rank L e hL r)
    (reducedFaceLabelCohomologyIso k rank K e hK r) _ _
    (reducedFaceLabelCohomologyIso_restriction k rank h e hK hL r)

/-- Theorem 3.8 in the original ambient vertex labels, deletion branch.
Deleting i from the link is the intersection displayed in the paper. -/
theorem vertexPersistentNumber_zeroDegree_ambient (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (a : V → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t)
    (ha : a i = 0) (hb : positiveSupport (a ∘ complementEmbedding i) = ∅) :
    vertexPersistentNumber k rank K f hf i a q s t hst =
      moduleMapRank k (reducedFaceCohomologyRestriction k rank
        (deletion_faces_mono (link_faces_mono (level_faces_mono K f hf hst)
          ((negativeSupport (a ∘ complementEmbedding i)).map (complementEmbedding i))) i)
        ((q : ℤ) - ((negativeSupport (a ∘ complementEmbedding i)).card : ℤ) - 1)) := by
  let σ := negativeSupport (a ∘ complementEmbedding i)
  let e := complementEmbedding i
  let r := (q : ℤ) - (σ.card : ℤ) - 1
  let hA := deletion_faces_mono (link_faces_mono (level_faces_mono K f hf hst) (σ.map e)) i
  calc
    _ = moduleMapRank k (reducedFaceCohomologyRestriction k (e.trans rank)
        (link_faces_mono (deletionComplementFamily_mono K f hf i hst) σ) r) :=
      vertexPersistentNumber_zeroDegree k rank K f hf i a q s t hst ha hb
    _ = moduleMapRank k (reducedFaceCohomologyRestriction k (e.trans rank)
        (restrictComplex_faces_mono hA e) r) :=
      reducedFaceMapRank_congr k (e.trans rank) _ _
        (link_deletion_complement (level K f hf s) i σ)
        (link_deletion_complement (level K f hf t) i σ) r
    _ = _ := (reducedFaceMapRank_labels k rank hA e
      (deletion_faces_in_complement _ i) (deletion_faces_in_complement _ i) r).symm

/-- Theorem 3.8 in the original ambient vertex labels, positive branch. -/
theorem vertexPersistentNumber_positiveDegree_ambient (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (a : V → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t)
    (ha : 0 < a i) (hb : positiveSupport (a ∘ complementEmbedding i) = ∅) :
    vertexPersistentNumber k rank K f hf i a q s t hst =
      moduleMapRank k (reducedFaceCohomologyRestriction k rank
        (link_faces_mono (level_faces_mono K f hf hst)
          ((negativeSupport (a ∘ complementEmbedding i)).map (complementEmbedding i) ∪ {i}))
        ((q : ℤ) - ((negativeSupport (a ∘ complementEmbedding i)).card : ℤ) - 1)) := by
  let σ := negativeSupport (a ∘ complementEmbedding i)
  let e := complementEmbedding i
  let r := (q : ℤ) - (σ.card : ℤ) - 1
  let hA := link_faces_mono (level_faces_mono K f hf hst) (σ.map e ∪ {i})
  calc
    _ = moduleMapRank k (reducedFaceCohomologyRestriction k (e.trans rank)
        (link_faces_mono (linkComplementFamily_mono K f hf i hst) σ) r) :=
      vertexPersistentNumber_positiveDegree k rank K f hf i a q s t hst ha hb
    _ = moduleMapRank k (reducedFaceCohomologyRestriction k (e.trans rank)
        (restrictComplex_faces_mono hA e) r) :=
      reducedFaceMapRank_congr k (e.trans rank) _ _
        (link_link_complement (level K f hf s) i σ)
        (link_link_complement (level K f hf t) i σ) r
    _ = _ := (reducedFaceMapRank_labels k rank hA e
      (link_union_singleton_faces_in_complement _ i (σ.map e))
      (link_union_singleton_faces_in_complement _ i (σ.map e)) r).symm

end LPCA

namespace LPCA.VertexHochsterPub

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- Glue: the certified ambient deletion branch, with the complementary degree named `b`
and the rank written as `Module.finrank` of the range (the definition of `moduleMapRank`). -/
theorem zero_rank (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (a : V → ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (s t : ℝ) (hst : s ≤ t) (ha : a i = 0) (hab : a ∘ complementEmbedding i = b)
    (hb : positiveSupport b = ∅) :
    Module.finrank k (LinearMap.range
      ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q).map
        (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
    Module.finrank k (LinearMap.range
      (reducedFaceCohomologyRestriction k rank
        (deletion_faces_mono (link_faces_mono (level_faces_mono K f hf hst)
          ((negativeSupport b).map (complementEmbedding i))) i)
        ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)).hom) := by
  subst hab
  exact vertexPersistentNumber_zeroDegree_ambient k rank K f hf i a q s t hst ha hb

/-- Glue: the certified ambient link branch. -/
theorem pos_rank (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (a : V → ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (s t : ℝ) (hst : s ≤ t) (ha : 0 < a i) (hab : a ∘ complementEmbedding i = b)
    (hb : positiveSupport b = ∅) :
    Module.finrank k (LinearMap.range
      ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q).map
        (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
    Module.finrank k (LinearMap.range
      (reducedFaceCohomologyRestriction k rank
        (link_faces_mono (level_faces_mono K f hf hst)
          ((negativeSupport b).map (complementEmbedding i) ∪ {i}))
        ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)).hom) := by
  subst hab
  exact vertexPersistentNumber_positiveDegree_ambient k rank K f hf i a q s t hst ha hb

end LPCA.VertexHochsterPub

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem solution (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (q : ℕ) (s t : ℝ) (hst : s ≤ t) (c : ℤ) (b : {v : V // v ≠ i} → ℤ)
    (hb : positiveSupport b = ∅) :
    (c = 0 →
      Module.finrank k (LinearMap.range
        ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        (reducedFaceCohomologyRestriction k rank
          (deletion_faces_mono (link_faces_mono (level_faces_mono K f hf hst)
            ((negativeSupport b).map (complementEmbedding i))) i)
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)).hom)) ∧
    (1 ≤ c →
      Module.finrank k (LinearMap.range
        ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        (reducedFaceCohomologyRestriction k rank
          (link_faces_mono (level_faces_mono K f hf hst)
            ((negativeSupport b).map (complementEmbedding i) ∪ {i}))
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)).hom)) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · exact LPCA.VertexHochsterPub.zero_rank k rank K f hf i (extendVertexDegree i c b) b q s t hst
      ((extendVertexDegree_self i c b).trans hc) (extendVertexDegree_complement i c b) hb
  · exact LPCA.VertexHochsterPub.pos_rank k rank K f hf i (extendVertexDegree i c b) b q s t hst
      (by rw [extendVertexDegree_self]; omega) (extendVertexDegree_complement i c b) hb
