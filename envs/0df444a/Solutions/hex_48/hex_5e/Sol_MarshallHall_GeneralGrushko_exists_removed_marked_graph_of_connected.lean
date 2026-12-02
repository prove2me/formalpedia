-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_removed_marked_graph_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:32:24.095344+00:00
-- url     : https://prove2.me/submissions/5f0d40d8-02c7-459a-9d1e-4de457dd006a

import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Theorems.hex_f0.hex_62.Thm_MarshallHall_GeneralGrushko_exists_nonloop_incident_of_symm_path
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_e6.hex_8b.Thm_MarshallHall_GeneralGrushko_removeReverseFree
import Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
import Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
import Theorems.hex_ff.hex_37.Thm_MarshallHall_GeneralGrushko_removedMarkedGraph_euler_bound
import Theorems.hex_b6.hex_0f.Thm_MarshallHall_GeneralGrushko_removedMarkedGraph_isGenerating
import Theorems.hex_b9.hex_f3.Thm_MarshallHall_GeneralGrushko_removedMarkedGraph_weaklyConnected
import Theorems.hex_11.hex_56.Thm_MarshallHall_GeneralGrushko_removedVertex_card_add_one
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
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {v : V} (hbase : M.base ≠ v) (color : Bool)
    (hmono : MonochromaticVertex M.labeling v color)
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected)
    (hfree : ReverseFree (V := V))
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    HasRemovedMarkedGraph M hbase color hmono hgen hconn hfree hEuler := by
  unfold HasRemovedMarkedGraph
  obtain ⟨p⟩ := hconn v
  obtain ⟨e₀, hinc, hne⟩ :=
    exists_nonloop_incident_of_symm_path p hbase
  have hexanchor : ∃ eₐ : AllArrow (V := V),
      allArrowSource eₐ = v ∧ allArrowTarget eₐ ≠ v := by
    rcases hinc with hs | ht
    · refine ⟨e₀, hs, ?_⟩
      intro ht'
      apply hne
      exact hs.trans ht'.symm
    · refine ⟨allArrowReverse e₀, ?_, ?_⟩
      · simpa using ht
      · intro hs'
        apply hne
        calc
          allArrowSource e₀ = allArrowTarget (allArrowReverse e₀) := by
            simp
          _ = v := hs'
          _ = allArrowSource (allArrowReverse e₀) := by
            simpa using ht.symm
          _ = allArrowTarget e₀ := by simp
  obtain ⟨eₐ, ha, hn⟩ := hexanchor
  refine ⟨eₐ, ha, hn, ?_⟩
  letI : Fintype (RemovedVertex v) := removedVertexFintype v
  letI : Quiver (RemovedVertex v) := removeQuiver eₐ ha hn
  letI : HasInvolutiveReverse (RemovedVertex v) :=
    removeHasReverse eₐ ha hn
  letI (x y : RemovedVertex v) :
      Fintype (@Quiver.Hom (RemovedVertex v)
        (removeQuiver eₐ ha hn) x y) :=
    removeQuiverHomFintype eₐ ha hn x y
  have hgen' := removedMarkedGraph_isGenerating
    M hbase eₐ ha hn color hmono hgen
  have hconn' := removedMarkedGraph_weaklyConnected
    M hbase eₐ ha hn color hmono hconn
  have hfree' : ReverseFree (V := RemovedVertex v) :=
    removeReverseFree eₐ ha hn hfree
  have hEuler' := removedMarkedGraph_euler_bound
    M hbase eₐ ha hn hfree hEuler
  have hcard' : Fintype.card (RemovedVertex v) < Fintype.card V := by
    have hcard := removedVertex_card_add_one v
    omega
  exact ⟨hgen', hconn', hfree', hEuler', hcard'⟩
end MarshallHall.GeneralGrushko
