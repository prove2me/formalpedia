-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.exists_traceSection_near_flatPieces
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:08.170203+00:00
-- url     : https://prove2.me/submissions/066bb31f-cf4d-41bc-bde9-02e7decce3da

import Mathlib
import Definitions.hex_ea.hex_55.Def_WeilConjectures_Etale_TraceFlatRealization
import Theorems.hex_d3.hex_32.Thm_WeilConjectures_Etale_TraceFlat_isClosedImmersion_of_disjointCover
import Theorems.hex_f6.hex_80.Thm_WeilConjectures_Etale_TraceFlat_isTraceSection_of_active_piece_ranks

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.exists_traceSection_near_flatPieces`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

local notation "Q" => smallEtaleBaseChange f

variable [IsFinite f]
  (F : SmallEtaleAbelianSheaf Y)

local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G

set_option backward.isDefEq.respectTransparency.types false in

/-- Trace sections exist near a point given flat pieces -/
theorem _root_.solution {I : Type*} [Finite I]
    (U : Y.Etale) (u : U.left) {P : I → X.Etale} (i : ∀ j, P j ⟶ (Q).obj U)
    (hi : ∀ j, IsOpenImmersion (i j).left)
    (hc : ⋃ j, Set.range (i j).left = Set.univ)
    (hd : ∀ j k, j ≠ k → Disjoint (Set.range (i j).left) (Set.range (i k).left))
    (a : ToType ((H).obj.obj (op U))) (b : I → ToType (F.obj.obj (op U)))
    (hpieces : ∀ j, b j = 0 ∨ (Flat ((i j).left ≫ pullback.fst U.hom f) ∧
      LocallyOfFinitePresentation ((i j).left ≫ pullback.fst U.hom f)))
    (ha : ∀ j, (G).obj.map (i j).op a = (G).obj.map (i j).op
      (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op U) (b j))) :
    ∃ (W : Y.Etale) (k : W ⟶ U) (c : ToType (F.obj.obj (op W))),
      u ∈ Set.range k.left ∧ IsTraceSection f F ((H).obj.map k.op a) c := by
  let p := pullback.fst U.hom f
  letI hpFin : IsFinite p := MorphismProperty.pullback_fst (P := @IsFinite) U.hom f inferInstance
  let η := (smallEtalePullbackPushforwardAdjunction f).unit.app F
  classical
  let R (j : I) (y : U.left) := if b j = 0 then 0 else ((i j).left ≫ p).finrank y
  let d (j : I) := R j u
  have hclosed : ∀ j, IsClosedImmersion (i j).left :=
    isClosedImmersion_of_disjointCover (fun j ↦ (i j).left) hi hc hd
  have hf (j : I) : IsFinite ((i j).left ≫ p) :=
    MorphismProperty.comp_mem @IsFinite (i j).left p
      ((IsClosedImmersion.iff_isFinite_and_mono _).mp (hclosed j)).1 hpFin
  have hR (j : I) : IsLocallyConstant (R j) := by
    by_cases hz : b j = 0
    · rw [IsLocallyConstant.iff_exists_open]
      intro y
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ y, ?_⟩
      intro z _
      simp only [R, if_pos hz]
    · obtain ⟨hflat, hfp⟩ := (hpieces j).resolve_left hz
      letI : IsFinite ((i j).left ≫ p) := hf j
      letI : Flat ((i j).left ≫ p) := hflat
      letI : LocallyOfFinitePresentation ((i j).left ≫ p) := hfp
      simpa only [R, if_neg hz] using ((i j).left ≫ p).isLocallyConstant_finrank
  let O : U.left.Opens := ⟨⋂ j, R j ⁻¹' {d j}, isOpen_iInter_of_finite (fun j ↦ hR j _)⟩
  have hu : u ∈ O := Set.mem_iInter.mpr (fun _ ↦ rfl)
  let W : Y.Etale := LocConstU.openObj (U := U) O
  let k : W ⟶ U := LocConstU.openHom O
  let z := ((Q).map k).left
  let p' := pullback.fst W.hom f
  letI hZ : Etale ((Q).obj W).hom := ((Q).obj W).prop
  let a₁ (j : I) := pullback.fst z (i j).left
  let a₂ (j : I) := pullback.snd z (i j).left
  let P' (j : I) : X.Etale := by
    letI : IsOpenImmersion (i j).left := hi j
    letI : IsOpenImmersion (a₁ j) := inferInstanceAs (IsOpenImmersion (pullback.fst z (i j).left))
    exact MorphismProperty.Over.mk ⊤ (a₁ j ≫ ((Q).obj W).hom) inferInstance
  let i' (j : I) : P' j ⟶ (Q).obj W := MorphismProperty.Over.homMk (a₁ j) rfl trivial
  have hm (j : I) : a₂ j ≫ (P j).hom = a₁ j ≫ ((Q).obj W).hom := by
    rw [← MorphismProperty.Over.w (i j), ← Category.assoc]
    change (a₂ j ≫ (i j).left) ≫ ((Q).obj U).hom = _
    rw [← pullback.condition, Category.assoc]
    exact congrArg (fun m ↦ a₁ j ≫ m) (MorphismProperty.Over.w ((Q).map k))
  let m (j : I) : P' j ⟶ P j := MorphismProperty.Over.homMk (a₂ j) (hm j) trivial
  have hcomm (j : I) : i' j ≫ (Q).map k = m j ≫ i j :=
    MorphismProperty.Over.Hom.ext pullback.condition
  have hi' (j : I) : IsOpenImmersion (i' j).left := by
    letI : IsOpenImmersion (i j).left := hi j
    exact inferInstanceAs (IsOpenImmersion (pullback.fst z (i j).left))
  have hrange (j : I) : Set.range (i' j).left = z ⁻¹' Set.range (i j).left := by
    letI : IsOpenImmersion (i j).left := hi j
    exact IsOpenImmersion.range_pullbackFst (i j).left z
  have hcover : ⋃ j, Set.range (i' j).left = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    have hmem : z w ∈ ⋃ j, Set.range (i j).left := hc ▸ Set.mem_univ _
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    have hj' : w ∈ z ⁻¹' Set.range (i j).left := hj
    exact Set.mem_iUnion.mpr ⟨j, (hrange j).symm ▸ hj'⟩
  have hdisj (j l : I) (hn : j ≠ l) :
      Disjoint (Set.range (i' j).left) (Set.range (i' l).left) := by
    rw [hrange, hrange]
    exact Set.disjoint_left.mpr fun _ hj hl ↦ Set.disjoint_left.mp (hd j l hn) hj hl
  let a' := (H).obj.map k.op a
  let b' (j : I) := F.obj.map k.op (b j)
  have hr' (j : I) : b' j = 0 ∨ (Flat ((i' j).left ≫ p') ∧
      ∀ w : W.left, ((i' j).left ≫ p').finrank w = d j) := by
    by_cases hz : b j = 0
    · left
      change F.obj.map k.op (b j) = 0
      rw [hz, map_zero]
    · obtain ⟨hflat, _⟩ := (hpieces j).resolve_left hz
      letI : IsFinite ((i j).left ≫ p) := hf j
      letI : Flat ((i j).left ≫ p) := hflat
      have h := (IsPullback.of_hasPullback z (i j).left).flip.paste_vert
        (isPullback_baseChangeMap f k)
      refine Or.inr ⟨MorphismProperty.of_isPullback (P := @Flat) h hflat, fun w ↦ ?_⟩
      have hmem : O.ι w ∈ ⋂ j, R j ⁻¹' {d j} := w.property
      have heq : R j (O.ι w) = d j := Set.mem_iInter.mp hmem j
      have heq' : ((i j).left ≫ p).finrank (O.ι w) = d j := by
        simpa only [R, if_neg hz] using heq
      exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ h w).trans heq'
  have ha' (j : I) : (G).obj.map (i' j).op a' =
      (G).obj.map (i' j).op (η.hom.app (op W) (b' j)) := by
    have hres (v : ToType ((G).obj.obj (op ((Q).obj U)))) :
        (G).obj.map (i' j).op ((G).obj.map ((Q).map k).op v) =
          (G).obj.map (m j).op ((G).obj.map (i j).op v) := by
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      exact congrArg (fun q : P' j ⟶ (Q).obj U ↦ (G).obj.map q.op v) (hcomm j)
    have hη : (G).obj.map ((Q).map k).op (η.hom.app (op U) (b j)) =
        η.hom.app (op W) (b' j) :=
      (ConcreteCategory.congr_hom (η.hom.naturality k.op) (b j)).symm
    change (G).obj.map (i' j).op ((G).obj.map ((Q).map k).op a) = _
    rw [← hη, hres, hres, ha j]
  exact ⟨W, k, ∑ᶠ j, d j • b' j, ⟨⟨u, hu⟩, rfl⟩,
    isTraceSection_of_active_piece_ranks f F W i' hi' hcover hdisj d a' b' hr' ha'⟩

end WeilConjectures.Etale.TraceFlat
end

end
