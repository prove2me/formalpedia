-- Prove2me | solution 1 for GlobalTheory.T.cm_level_hermitian_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:29:36.288226+00:00
-- url     : https://prove2.me/submissions/48ae98ce-6183-4f82-aa27-aca28eeb02a6

import Mathlib
import Definitions.hex_e2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmLevelHermitianIntegral
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_dc.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_ClassSumBridge
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_e2.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SlopeStep
import Definitions.hex_0e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmLevelHermitianIntegralStatement
import Theorems.hex_24.hex_36.Thm_Formalism_L2_DIV_cut_posDef
import Theorems.hex_47.hex_37.Thm_Formalism_L2_DIV_gaMat_rat
import Theorems.hex_f8.hex_57.Thm_Formalism_L2_DIV_image_idempotent_rational
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_c0.hex_5b.Thm_Formalism_L2_DIV_level_dual_lattice_le
import Theorems.hex_4a.hex_5c.Thm_Formalism_L2_DIV_level_idempotent_spec
import Theorems.hex_ed.hex_9b.Thm_Formalism_L2_DIV_star_mem_cmMax
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Col
open scoped Matrix ComplexOrder
namespace GlobalTheory
theorem lvl_consequence_one : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (v0 : InfinitePlace K), IsConjAt v0 → ∀ S : CSD K, S.Good 1 → (∀ i j, S.H i j ∈ cmMax K) → (∀ v : InfinitePlace K, (S.H.map v.embedding).PosDef) → ∀ (G : Type) [Group G] [Fintype G] (r : Representation K G S.Forms), S.ActGood r → S.ActRat r → ∀ (P : Subgroup G) (ψ : P →* Kˣ), (∀ i j, S.lvlH r P ψ i j ∈ cmMax K) ∧ (∀ v : InfinitePlace K, ((S.lvlH r P ψ).map v.embedding).PosDef) ∧ Formalism.HermitianLatticesTheory.dual (hform (S.lvlH r P ψ)) (S.lvlNab r P ψ) ≤ S.lvlNab r P ψ := by
  intro K _ _ _ _ v0 hv0 S hS hH hpos G _ _ r hr hrat P ψ
  have hP := (Formalism.L2.DIV.level_idempotent_spec K v0 hv0 G P ψ).1
  have hE : ∀ i j, S.lvlE r P ψ i j ∈ cmMax K :=
    Formalism.L2.DIV.image_idempotent_rational K S.dim (S.gaMat r (lvlIdem P ψ)) (Formalism.L2.DIV.gaMat_rat S r hrat _ hP.rat)
  have hinj : Function.Injective (S.lvlE r P ψ).mulVec :=
    (Formalism.L2.DIV.image_idempotent_spec K S.dim (S.gaMat r (lvlIdem P ψ))).1
  refine ⟨fun i j => ?_, fun v => ?_, ?_⟩
  · show ((Nat.card P : K)⁻¹ • ((S.lvlE r P ψ)ᴴ * S.H * S.lvlE r P ψ)) i j ∈ cmMax K
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    refine Subfield.mul_mem _ (Subfield.inv_mem _ (natCast_mem _ _)) (Subfield.sum_mem _ fun k _ => ?_)
    refine Subfield.mul_mem _ ?_ (hE k j)
    rw [Matrix.mul_apply]
    refine Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ ?_ (hH l k)
    rw [Matrix.conjTranspose_apply]
    exact Formalism.L2.DIV.star_mem_cmMax (hE l i)
  · exact Formalism.L2.DIV.cut_posDef S.H (S.lvlE r P ψ) hinj hE (Nat.card P) Nat.card_pos v (hpos v)
  · intro y hy
    have h1 := Formalism.L2.DIV.level_dual_lattice_le K v0 hv0 S 1 hS (hpos v0) G r hr P ψ y hy
    rw [Nat.cast_one, one_smul] at h1
    show (S.lvlE r P ψ).mulVec y ∈ S.nabLat
    have h2 : (S.lvlE r P ψ).mulVec y ∈ S.delLat := h1
    have hle : S.delLat ≤ S.nabLat := by
      intro x hx
      simp only [CSD.delLat, CSD.nabLat, Formalism.DivisionValues.valLatF, Submodule.mem_comap, Submodule.mem_pi,
        Set.mem_univ, true_implies] at hx ⊢
      exact fun c => hS.del_le c (hx c)
    exact hle h2
end GlobalTheory
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Col
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (v0 : InfinitePlace K), IsConjAt v0 → ∀ S : CSD K, S.Good 1 → (∀ i j, S.H i j ∈ cmMax K) → (∀ v : InfinitePlace K, (S.H.map v.embedding).PosDef) → ∀ (G : Type) [Group G] [Fintype G] (r : Representation K G S.Forms), S.ActGood r → S.ActRat r → ∀ (P : Subgroup G) (ψ : P →* Kˣ), (∀ i j, S.lvlH r P ψ i j ∈ cmMax K) ∧ (∀ v : InfinitePlace K, ((S.lvlH r P ψ).map v.embedding).PosDef) ∧ Formalism.HermitianLatticesTheory.dual (hform (S.lvlH r P ψ)) (S.lvlNab r P ψ) ≤ S.lvlNab r P ψ := by
  first | exact @GlobalTheory.lvl_consequence_one | exact GlobalTheory.lvl_consequence_one | (intros; apply GlobalTheory.lvl_consequence_one <;> assumption)
