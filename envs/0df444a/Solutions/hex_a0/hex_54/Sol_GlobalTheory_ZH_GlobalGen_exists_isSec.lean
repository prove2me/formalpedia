-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.exists_isSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:17:07.891688+00:00
-- url     : https://prove2.me/submissions/17a2249e-efc1-491c-9644-af63473ffbce

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Theorems.hex_fa.hex_27.Thm_GlobalTheory_ZH_GlobalGen_div_pow_mem_of_div
import Theorems.hex_2c.hex_ae.Thm_GlobalTheory_ZH_DualLattice_mem_dotDual_span
import Theorems.hex_76.hex_74.Thm_GlobalTheory_ZH_RatModel_exists_forall_mul_prod_div_pow_mem_O
import Theorems.hex_4f.hex_be.Thm_GlobalTheory_ZH_RatModel_noetherianSpace_of_isNoetherianRing
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
open DualLattice RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J] [DecidableEq J]
  (EE : M.Lat J) {Γ : Type} (t : Γ → Ω)
variable {t}
namespace GlobalTheory.ZH.GlobalGen
theorem _root_.solution [IsNoetherianRing o] [Finite Γ] (ht : M.HasDiv t) (I : Finset Γ) (hI : ∀ i ∈ I, t i ≠ 0)
    (g : J → Ω) (hg : ∀ z, (∀ i ∈ I, M.Div t i z) → ∀ x, M.Div t x z → (fun j => g j / t x) ∈ dualAt EE z) :
    ∃ C₀ : ℕ, ∀ C ≥ C₀, IsSec EE t (1 + I.card * C) fun j => (∏ i ∈ I, t i) ^ C * g j := by
  have := M.noetherianSpace_of_isNoetherianRing
  have key := (TopologicalSpace.NoetherianSpace.isCompact (Set.univ : Set M.Z)).induction_on
    (p := fun s => ∃ C₀ : ℕ, ∀ C ≥ C₀, ∀ z ∈ s, ∀ x, M.Div t x z →
      (fun j => (∏ i ∈ I, t i) ^ C * g j / t x ^ (1 + I.card * C)) ∈ dualAt EE z)
    ⟨0, fun _ _ _ h => h.elim⟩ (fun _ _ hst ⟨C₀, h⟩ => ⟨C₀, fun C hC z hz => h C hC z (hst hz)⟩)
    (fun _ _ ⟨C₀, h⟩ ⟨C₁, h'⟩ => ⟨max C₀ C₁, fun C hC z hz =>
      hz.elim (h C ((le_max_left _ _).trans hC) z) (h' C ((le_max_right _ _).trans hC) z)⟩) ?_
  · obtain ⟨C₀, h⟩ := key
    exact ⟨C₀, fun C hC z => h C hC z trivial⟩
  intro z₁ _
  obtain ⟨U, b, hU, -, hb⟩ := EE.loc z₁
  obtain ⟨y, hy⟩ := ht z₁
  let W : M.Z.Opens := U ⊓ ⟨_, M.isOpen_setOf_div t y⟩
  have hW : ∀ l, ∃ C₀ : ℕ, ∀ C ≥ C₀, ∀ z ∈ W, (b l ⬝ᵥ fun j => g j / t y) * (∏ i ∈ I, t i / t y) ^ C ∈ M.O z :=
    fun l => exists_forall_mul_prod_div_pow_mem_O o Ω M Γ t W y (fun z hz => hz.2) I _
      (fun z hz hi => hg z hi y hz.2 _ (by rw [hb z hz.1]; exact Submodule.subset_span ⟨l, rfl⟩)) hI
  choose C₀ hC₀ using hW
  refine ⟨W, mem_nhdsWithin_of_mem_nhds (W.isOpen.mem_nhds ⟨hU, hy⟩), Finset.univ.sup C₀, fun C hC z hz x hx => ?_⟩
  refine div_pow_mem_of_div hx hy.1 ?_
  rw [dualAt, hb z hz.1]
  refine (mem_dotDual_span _ (b : J → J → Ω) _).2 fun l => ?_
  have e : (fun j => (∏ i ∈ I, t i) ^ C * g j / t y ^ (1 + I.card * C)) =
      (∏ i ∈ I, t i / t y) ^ C • fun j => g j / t y := by
    funext j
    have := hy.1
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_div_distrib, Finset.prod_const, div_pow, pow_add, pow_mul]
    field_simp
  rw [e, dotProduct_smul, smul_eq_mul, mul_comm]
  exact hC₀ l C ((Finset.le_sup (Finset.mem_univ l)).trans hC) z hz
end GlobalTheory.ZH.GlobalGen
