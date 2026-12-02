-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_reduced_graph_of_minimal_null_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:34:14.965681+00:00
-- url     : https://prove2.me/submissions/d33fbc14-1bfb-433e-b3db-08441fd726fd

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
import Theorems.hex_7b.hex_08.Thm_MarshallHall_GeneralGrushko_ordinaryPathOfSymm_read
import Theorems.hex_6d.hex_b9.Thm_MarshallHall_GeneralGrushko_rerootMarkedGraph_isGenerating
import Theorems.hex_c8.hex_5c.Thm_MarshallHall_GeneralGrushko_rerootMarkedGraph_weaklyConnected
import Theorems.hex_46.hex_89.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_first_edge_comp
import Theorems.hex_aa.hex_75.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_null_nonloop_run_of_minimal_null_path
import Theorems.hex_48.hex_7b.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathLabels_cast
import Theorems.hex_a5.hex_35.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_cast
import Theorems.hex_68.hex_88.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_comp
import Theorems.hex_a7.hex_85.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_exists_null_path
import Theorems.hex_61.hex_e8.Thm_MarshallHall_GeneralGrushko_exists_removed_of_unfold_fold
import Theorems.hex_cc.hex_ae.Thm_MarshallHall_GeneralGrushko_exists_safe_fold_after_unfold
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
import Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
import Theorems.hex_7e.hex_c9.Thm_MarshallHall_GeneralGrushko_symmLabel_eq_allArrowLabel_oriented
import Theorems.hex_b4.hex_49.Thm_MarshallHall_GeneralGrushko_unfoldNew_ne_old
import Theorems.hex_49.hex_bc.Thm_MarshallHall_GeneralGrushko_unfoldOld_ne_new
import Theorems.hex_99.hex_e3.Thm_MarshallHall_GeneralGrushko_unfoldVertexAt_of_ne
import Theorems.hex_fa.hex_b0.Thm_MarshallHall_GeneralGrushko_unfoldVertex_card
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.GeneralGrushko.removePath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removePath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_vertex
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_nil
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    {V : Type} [Fintype V] [qV : Quiver.{0, 0} V]
    [hV : HasInvolutiveReverse V]
    [hHom : ∀ a b : V, Fintype (@Quiver.Hom V qV a b)]
    {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating)
    (hconn : M.WeaklyConnected)
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1))
    {v : V} (hv : v ≠ M.base)
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      (show Symmetrify V from M.base) (show Symmetrify V from v))
    (hp : M.labeling.symmPathRead p = 1)
    (hminimal : ∀ q : @Quiver.Path (Symmetrify V)
        (@Quiver.symmetrifyQuiver V qV)
        (show Symmetrify V from M.base) (show Symmetrify V from v),
        M.labeling.symmPathRead q = 1 → ¬ q.length < p.length) :
    ∃ U : Type,
      ∃ hFU : Fintype U,
      ∃ qU : Quiver.{0, 0} U,
      ∃ hU : @HasInvolutiveReverse U qU,
      ∃ hHomU : ∀ a b : U, Fintype (@Quiver.Hom U qU a b),
        letI : Fintype U := hFU
        letI : Quiver U := qU
        letI : HasInvolutiveReverse U := hU
        letI (a b : U) : Fintype (a ⟶ b) := hHomU a b
        ∃ N : @MarkedBinaryGraph G H U _ _ qU hU n,
          Fintype.card U < Fintype.card V ∧
          @ReverseFree U qU hU ∧
          @MarkedBinaryGraph.IsGenerating n G H U _ _ qU hU N ∧
          @MarkedBinaryGraph.WeaklyConnected n G H U _ _ qU hU N ∧
          Fintype.card (@AllArrow U qU) ≤
            2 * (n + Fintype.card U - 1) := by
  obtain ⟨r, hr, hrread, hrnonloop⟩ :=
    BinaryLabelling.exists_null_nonloop_run_of_minimal_null_path
      (L := M.labeling) p (by
        intro hzero
        apply hv
        exact (@Path.eq_of_length_zero (Symmetrify V)
          (@Quiver.symmetrifyQuiver V qV) M.base v p hzero).symm)
      hp hminimal
  have hfirst : ∃ c : Symmetrify V,
      ∃ e : @Quiver.Hom (Symmetrify V)
        (@Quiver.symmetrifyQuiver V qV) r.source c,
      ∃ q : @Quiver.Path (Symmetrify V)
        (@Quiver.symmetrifyQuiver V qV) c r.target,
        r.path = e.toPath.comp q :=
    BinaryLabelling.exists_first_edge_comp (V := V) r.path r.nonempty
  obtain ⟨c, e, q, hsplit⟩ := hfirst
  have hecolor : binarySumIndex (G := G) (H := H)
      (M.labeling.symmLabel e) = r.color := by
    apply r.monochromatic
    rw [hsplit]
    erw [M.labeling.symmPathLabels_comp]
    exact List.mem_append.mpr (Or.inl (by simp))
  have hqmono : M.labeling.symmIsMonochromatic q r.color := by
    intro z hz
    apply r.monochromatic z
    rw [hsplit]
    erw [M.labeling.symmPathLabels_comp]
    exact List.mem_append.mpr (Or.inr hz)
  have hprod : M.labeling.symmPathRead e.toPath *
      M.labeling.symmPathRead q = 1 := by
    calc
      M.labeling.symmPathRead e.toPath *
          M.labeling.symmPathRead q =
          M.labeling.symmPathRead (e.toPath.comp q) :=
        (M.labeling.symmPathRead_comp e.toPath q).symm
      _ = M.labeling.symmPathRead r.path := by rw [hsplit]
      _ = 1 := hrread
  have hqread : M.labeling.symmPathRead q =
      (separatedMap (allArrowLabel M.labeling
        (symmOrientedArrow e)))⁻¹ := by
    have hqread' : M.labeling.symmPathRead q =
        (M.labeling.symmPathRead e.toPath)⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    erw [M.labeling.symmPathRead_toPath] at hqread'
    exact hqread'.trans (congrArg (fun x => (separatedMap x)⁻¹)
      (symmLabel_eq_allArrowLabel_oriented (qV := qV) M.labeling e))
  obtain ⟨t, ht⟩ := M.exists_null_path hgen
    (hconn (show V from r.source))
  let tOrd : @Quiver.Path V qV M.base (show V from r.source) :=
    ordinaryPathOfSymm t
  have htOrd : M.labeling.pathRead tOrd = 1 :=
    (ordinaryPathOfSymm_read M.labeling t).trans ht
  let Mroot : MarkedBinaryGraph (G := G) (H := H) (V := V) n :=
    rerootMarkedGraph M tOrd
  have hrootgen : Mroot.IsGenerating := by
    dsimp [Mroot]
    exact rerootMarkedGraph_isGenerating M tOrd htOrd hgen
  have hrootconn : Mroot.WeaklyConnected := by
    dsimp [Mroot]
    exact rerootMarkedGraph_weaklyConnected M tOrd hconn
  let e₀ : AllArrow (V := V) := symmOrientedArrow e
  have ha₀ : allArrowSource e₀ = Mroot.base := by
    change allArrowSource (symmOrientedArrow e) = (show V from r.source)
    exact symmOrientedArrow_source e
  have hb₀ : (show V from r.target) ≠ allArrowSource e₀ := by
    intro h
    apply hrnonloop
    calc
      (show V from r.source) = allArrowSource e₀ := by
        change (show V from r.source) = allArrowSource (symmOrientedArrow e)
        exact (symmOrientedArrow_source e).symm
      _ = (show V from r.target) := h.symm
  have hstart : (show V from c) = allArrowTarget e₀ := by
    change (show V from c) = allArrowTarget (symmOrientedArrow e)
    cases e <;> rfl
  let q₀ := hstart ▸ q
  have hq₀ : Mroot.labeling.symmIsMonochromatic q₀
      (unfoldEdgeColor Mroot.labeling e₀) := by
    have hqmono₀ : M.labeling.symmIsMonochromatic q₀ r.color := by
      intro z hz
      apply hqmono z
      have hlabels : M.labeling.symmPathLabels (hstart ▸ q) =
          M.labeling.symmPathLabels q := by
        exact M.labeling.symmPathLabels_cast hstart rfl q
      change z ∈ M.labeling.symmPathLabels (hstart ▸ q) at hz
      rw [hlabels] at hz
      exact hz
    rw [show Mroot.labeling = M.labeling from rfl]
    have hcolor : unfoldEdgeColor M.labeling e₀ =
        binarySumIndex (G := G) (H := H) (M.labeling.symmLabel e) := by
      dsimp [unfoldEdgeColor, e₀]
      rw [symmLabel_eq_allArrowLabel_oriented]
    rw [hcolor, hecolor]
    exact hqmono₀
  have hread₀ : Mroot.labeling.symmPathRead q₀ =
      (separatedMap (allArrowLabel Mroot.labeling e₀))⁻¹ := by
    rw [show Mroot.labeling = M.labeling from rfl]
    change M.labeling.symmPathRead q₀ =
      (separatedMap (allArrowLabel M.labeling
        (symmOrientedArrow e)))⁻¹
    have hcast : M.labeling.symmPathRead (hstart ▸ q) =
        M.labeling.symmPathRead q := by
      exact M.labeling.symmPathRead_cast hstart rfl q
    rw [show q₀ = hstart ▸ q by rfl, hcast, hqread]
  have hs := exists_safe_fold_after_unfold
    (M := Mroot) e₀ ha₀ q₀ hb₀ hq₀ hread₀ hrootgen hrootconn
  dsimp only at hs
  obtain ⟨e₁, ha₁, q₁, hq₁, hgen₁, hconn₁, hcard₁⟩ := hs
  letI : Fintype (UnfoldVertex (allArrowSource e₀)) :=
    unfoldVertexFintype (allArrowSource e₀)
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
    unfoldQuiver Mroot.labeling e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse Mroot.labeling e₀
  letI (x y : UnfoldVertex (allArrowSource e₀)) : Fintype (x ⟶ y) :=
    unfoldQuiverHomFintype Mroot.labeling e₀ x y
  letI : Fintype (foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
        (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀))) :=
    foldVertexFintype (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
        (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀))
  letI : Quiver (foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
        (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀))) :=
    foldQuiver e₁
  letI : HasInvolutiveReverse (foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
        (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀))) :=
    foldHasReverse e₁
  letI (x y : foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
        (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀))) :
      Fintype (x ⟶ y) :=
    foldQuiverHomFintype e₁ x y
  have hrem := exists_removed_of_unfold_fold
    (M := Mroot) e₀ ha₀ hb₀ e₁ hcard₁ hfree hEuler
  dsimp only at hrem
  have hrem' := hrem ha₁ q₁ hq₁ hgen₁ hconn₁
  unfold HasRemovedMarkedGraph at hrem'
  obtain ⟨eₐ, haₐ, hnₐ, hdata⟩ := hrem'
  obtain ⟨hgenₐ, hconnₐ, hfreeₐ, hEulerₐ, hcardₐ⟩ := hdata
  let vFold : foldVertex (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
        (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀)) :=
    foldVertexMk (unfoldOld (allArrowSource e₀))
  have hcardU : Fintype.card (RemovedVertex vFold) < Fintype.card V := by
    have hunfold : Fintype.card (UnfoldVertex (allArrowSource e₀)) =
        Fintype.card V + 1 := unfoldVertex_card (allArrowSource e₀)
    have hfold : Fintype.card (foldVertex (unfoldNew (allArrowSource e₀))
        (unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
          (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀))) <
        Fintype.card (UnfoldVertex (allArrowSource e₀)) := hcard₁
    have hremoved : Fintype.card (RemovedVertex vFold) <
        Fintype.card (foldVertex (unfoldNew (allArrowSource e₀))
          (unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
            (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀))) :=
      hcardₐ
    omega
  have holdb : unfoldOld (allArrowSource e₀) ≠
      unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
        (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀) := by
    rw [unfoldVertexAt_of_ne Mroot.labeling (show V from r.target)
      (unfoldEdgeColor Mroot.labeling e₀) hb₀]
    dsimp [UnfoldVertex, unfoldOld]
    intro h
    cases h
  let Nfold : MarkedBinaryGraph (G := G) (H := H)
      (V := foldVertex (unfoldNew (allArrowSource e₀))
        (unfoldVertexAt Mroot.labeling (allArrowSource e₀) e₀
          (show V from r.target) (unfoldEdgeColor Mroot.labeling e₀))) n :=
    foldedMarkedGraphSymm (unfoldedMarkedGraphNew Mroot e₀ ha₀)
      e₁ ha₁ q₁ hq₁
  have hbaseFold : Nfold.base ≠ vFold := by
    dsimp [Nfold, vFold]
    intro h
    apply unfoldNew_ne_old (allArrowSource e₀)
    exact foldVertexMk_eq_of_not_eq h
      (unfoldOld_ne_new (allArrowSource e₀)) holdb
  refine ⟨RemovedVertex vFold, removedVertexFintype vFold,
    removeQuiver eₐ haₐ hnₐ, removeHasReverse eₐ haₐ hnₐ,
    (fun x y => removeQuiverHomFintype eₐ haₐ hnₐ x y), ?_⟩
  refine ⟨removedMarkedGraph Nfold hbaseFold eₐ haₐ hnₐ
      (unfoldEdgeColor Mroot.labeling e₀)
      (by
        intro e he
        exact foldedUnfoldOld_incident_color Mroot e₀ ha₀ hb₀ e₁ e he),
    hcardU, hfreeₐ, hgenₐ, hconnₐ, hEulerₐ⟩
end MarshallHall.GeneralGrushko
