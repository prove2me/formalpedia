-- Prove2me | solution 1 for Formalism.L2.DIV.du_tl_comp
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:04:43.103502+00:00
-- url     : https://prove2.me/submissions/4ae9df73-fed6-44e7-b4bb-16742ac1d092

import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions

section
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ}

theorem aux_f_mem (φ : E →+* K) (S : Set (Fin n → E)) {x : Fin n → E} (hx : x ∈ Submodule.span (𝓞 E) S) :
    du_f φ x ∈ Submodule.span (𝓞 K) (du_f φ '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    have : du_f φ (0 : Fin n → E) = 0 := by funext a; simp [du_f]
    rw [this]; exact zero_mem _
  | add x y _ _ hx hy =>
    have : du_f φ (x + y) = du_f φ x + du_f φ y := by funext a; simp [du_f]
    rw [this]; exact add_mem hx hy
  | smul r x _ hx =>
    have hr : IsIntegral ℤ (φ (r : E)) := (RingOfIntegers.isIntegral_coe r).map φ.toIntAlgHom
    have : du_f φ (r • x) = (⟨φ (r : E), hr⟩ : 𝓞 K) • du_f φ x := by
      funext a
      show φ ((r • x) a) = _
      rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem aux_tl_span (φ : E →+* K) (S : Set (Fin n → E)) :
    du_tl φ (Submodule.span (𝓞 E) S) = Submodule.span (𝓞 K) (du_f φ '' S) := by
  unfold du_tl
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact aux_f_mem φ S hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem aux_tl_comp (ψ : F →+* K) (φ : E →+* F) (L : Submodule (𝓞 E) (Fin n → E)) :
    du_tl ψ (du_tl φ L) = du_tl (ψ.comp φ) L := by
  have h1 : du_tl φ L = Submodule.span (𝓞 F) (du_f φ '' (L : Set (Fin n → E))) := rfl
  rw [h1, aux_tl_span]
  unfold du_tl
  rw [Set.image_image]
  rfl

theorem aux_tl_lattice (φ : E →+* K) (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L) :
    Submodule.IsLattice K (du_tl φ L) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := hL.fg
    rw [← hs, aux_tl_span]
    exact Submodule.fg_span (s.finite_toSet.image _)
  · rw [eq_top_iff]
    intro y _
    have hbase : ∀ i : Fin n, (Pi.single i 1 : Fin n → K) ∈ Submodule.span K (du_tl φ L : Set (Fin n → K)) := by
      intro i
      have hi : (Pi.single i 1 : Fin n → E) ∈ Submodule.span E (L : Set (Fin n → E)) := by
        rw [hL.span_eq_top]; exact Submodule.mem_top
      have key : ∀ z ∈ Submodule.span E (L : Set (Fin n → E)),
          du_f φ z ∈ Submodule.span K (du_tl φ L : Set (Fin n → K)) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz => exact Submodule.subset_span (Submodule.subset_span ⟨z, hz, rfl⟩)
        | zero =>
          have : du_f φ (0 : Fin n → E) = 0 := by funext a; simp [du_f]
          rw [this]; exact zero_mem _
        | add x y _ _ hx hy =>
          have : du_f φ (x + y) = du_f φ x + du_f φ y := by funext a; simp [du_f]
          rw [this]; exact add_mem hx hy
        | smul r x _ hx =>
          have : du_f φ (r • x) = φ r • du_f φ x := by funext a; simp [du_f]
          rw [this]; exact Submodule.smul_mem _ _ hx
      have h := key _ hi
      have : du_f φ (Pi.single i 1 : Fin n → E) = Pi.single i 1 := by
        funext a
        simp only [du_f, Pi.single_apply]
        split_ifs <;> simp
      rwa [this] at h
    have hy : y = ∑ i, y i • (Pi.single i 1 : Fin n → K) := by
      funext a
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hbase i))

theorem aux_gLat_lattice (g : GL (Fin n) K) (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M) :
    Submodule.IsLattice K (gLat g M) := by
  refine ⟨hM.fg.map _, ?_⟩
  have h1 : (gLat g M : Set (Fin n → K)) = Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K) '' (M : Set (Fin n → K)) := rfl
  rw [h1, Submodule.span_image, hM.span_eq_top, Submodule.map_top, LinearMap.range_eq_top]
  intro y
  refine ⟨((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ}
theorem _root_.solution (ψ : F →+* K) (φ : E →+* F) (L : Submodule (𝓞 E) (Fin n → E)) :
    du_tl ψ (du_tl φ L) = du_tl (ψ.comp φ) L  := by
  exact aux_tl_comp ψ φ L

