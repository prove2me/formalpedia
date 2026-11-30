-- Prove2me | solution 1 for GlobalTheory.KZ.FinLev.finite_mod_powers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:19.776299+00:00
-- url     : https://prove2.me/submissions/e30cb354-d232-4c7b-bba2-005e6f6cb9d2

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUnStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Theorems.hex_21.hex_64.Thm_GlobalTheory_KZ_FinLev_exists_ne_zero
import Theorems.hex_2e.hex_2d.Thm_GlobalTheory_KZ_FinLev_rel_one
import Theorems.hex_21.hex_2c.Thm_GlobalTheory_KZ_FinLev_rel_inv
import Theorems.hex_34.hex_9e.Thm_GlobalTheory_KZ_FinLev_rel_mul
import Theorems.hex_f7.hex_e8.Thm_GlobalTheory_KZ_FinLev_char_exists
import Theorems.hex_ab.hex_7c.Thm_GlobalTheory_KZ_FinLev_quot_pow
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_20.hex_fb.Thm_GlobalTheory_T_exists_meromorphic_root_of_mem_modularFunctionTower_Un
import Theorems.hex_ca.hex_5f.Thm_GlobalTheory_T_upperHalfPlaneCodiscreteGerm_identity_and_units
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_b5.hex_6e.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Matrix GlobalTheory.KZ Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε),
    Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) →
    ∀ (M m : ℕ), 0 < M → 0 < m → ∃ R : Finset X.Kˣ, ∀ f : X.Kˣ, f ∈ X.Un m →
      (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (f : X.K) = f) → ∃ r ∈ R, ∃ g : X.Kˣ,
        (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (g : X.K) = g) ∧ ∃ c : Ω, c ≠ 0 ∧
          (f : X.K) = r * (g : X.K) ^ m * algebraMap Ω X.K c := by
  intro Ω _ _ _ ε X hε hj M m hM hm
  classical
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : Nontrivial Mero := GlobalTheory.T.upperHalfPlaneCodiscreteGerm_identity_and_units.1
  haveI : Group.FG SL(2, ℤ) :=
    ⟨⟨{ModularGroup.S, ModularGroup.T}, by simpa using SpecialLinearGroup.SL2Z_generators⟩⟩
  obtain ⟨S, hS⟩ := (Group.fg_iff_subgroup_fg (CongruenceSubgroup.Gamma M)).1 (Subgroup.fg_of_index_ne_zero _)
  have hSmem : ∀ s ∈ S, s ∈ CongruenceSubgroup.Gamma M := fun s hs => hS ▸ Subgroup.subset_closure hs
  let Sset := {f : X.Kˣ // f ∈ X.Un m ∧ ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (f : X.K) = f}
  have hroot : ∀ f : Sset, ∃ a b : ℂ → ℂ, DifferentiableOn ℂ a Hs ∧ DifferentiableOn ℂ b Hs ∧ (b : Mero) ≠ 0 ∧
      X.an (f.1 : X.K) * (b : Mero) ^ m = (a : Mero) ^ m :=
    fun f => GlobalTheory.T.exists_meromorphic_root_of_mem_modularFunctionTower_Un ε X hε hj m hm f.1 f.2.1
  choose A B hA hB hB0 hAB using hroot
  have hAnz : ∀ f : Sset, ∃ z ∈ Hs, A f z ≠ 0 := by
    intro f
    apply exists_ne_zero
    intro h0
    have hu : IsUnit (X.an (f.1 : X.K) * (B f : Mero) ^ m) :=
      ((f.1.isUnit).map X.an).mul ((GlobalTheory.T.upperHalfPlaneCodiscreteGerm_identity_and_units.2.2 (B f) (hB f) (hB0 f)).2.pow m)
    rw [hAB f, h0, zero_pow hm.ne'] at hu
    exact not_isUnit_zero hu
  have hBnz : ∀ f : Sset, ∃ z ∈ Hs, B f z ≠ 0 := fun f => exists_ne_zero (hB0 f)
  choose zA hzA hAz using hAnz
  choose zB hzB hBz using hBnz
  have hchar : ∀ (f : Sset) (s : S), ∃ ζ : ℂ, ζ ^ m = 1 ∧ RootRel (A f) (B f) s ζ :=
    fun f s => char_exists X hm f.2.2 (hA f) (hB f) (hAB f) (hzA f) (hzB f) (hAz f) (hBz f) (hSmem s s.2)
  choose Z hZ hZrel using hchar
  let sig : Sset → (S → Polynomial.nthRootsFinset m (1 : ℂ)) :=
    fun f s => ⟨Z f s, (Polynomial.mem_nthRootsFinset hm 1).2 (hZ f s)⟩
  let rep : (S → Polynomial.nthRootsFinset m (1 : ℂ)) → X.Kˣ :=
    fun σ => if h : ∃ f : Sset, sig f = σ then (h.choose).1 else 1
  refine ⟨Finset.univ.image rep, ?_⟩
  intro f hfU hfinv
  let f' : Sset := ⟨f, hfU, hfinv⟩
  have hex : ∃ g : Sset, sig g = sig f' := ⟨f', rfl⟩
  have hrep : rep (sig f') = hex.choose.1 := dif_pos hex
  have hsig : sig hex.choose = sig f' := hex.choose_spec
  have hsame : ∀ s : S, Z hex.choose s = Z f' s := fun s => congrArg Subtype.val (congrFun hsig s)
  let r : Sset := hex.choose
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {γ | ∃ ζ : ℂ, ζ ^ m = 1 ∧ RootRel (A f') (B f') γ ζ ∧ RootRel (A r) (B r) γ ζ}
      mul_mem' := by
        rintro γ δ ⟨ζ, hζ, h1, h2⟩ ⟨η, hη, h3, h4⟩
        exact ⟨ζ * η, by rw [mul_pow, hζ, hη, one_mul],
          rel_mul (hA f') (hB f') (hzA f') (hzB f') (hAz f') (hBz f') h1 h3,
          rel_mul (hA r) (hB r) (hzA r) (hzB r) (hAz r) (hBz r) h2 h4⟩
      one_mem' := ⟨1, one_pow m, rel_one _ _, rel_one _ _⟩
      inv_mem' := by
        rintro γ ⟨ζ, hζ, h1, h2⟩
        have hζ0 : ζ ≠ 0 := by
          rintro rfl
          rw [zero_pow hm.ne'] at hζ
          exact zero_ne_one hζ
        exact ⟨ζ⁻¹, by rw [inv_pow, hζ, inv_one], rel_inv hζ0 h1, rel_inv hζ0 h2⟩ }
  have hle : CongruenceSubgroup.Gamma M ≤ H := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    have h := hZrel r ⟨s, hs⟩
    rw [hsame] at h
    show ∃ ζ : ℂ, ζ ^ m = 1 ∧ RootRel (A f') (B f') s ζ ∧ RootRel (A r) (B r) s ζ
    exact ⟨Z f' ⟨s, hs⟩, hZ f' ⟨s, hs⟩, hZrel f' ⟨s, hs⟩, h⟩
  obtain ⟨g, hg, hfg⟩ := quot_pow X hM hm f r.1 (hA f') (hB f') (hA r) (hB r) (hAB f') (hAB r) (hzB f') (hzA r)
    (hBz f') (hAz r) (fun γ hγ => by
      have h : ∃ ζ : ℂ, ζ ^ m = 1 ∧ RootRel (A f') (B f') γ ζ ∧ RootRel (A r) (B r) γ ζ := hle hγ
      obtain ⟨ζ, -, h1, h2⟩ := h
      exact ⟨ζ, h1, h2⟩)
  refine ⟨r.1, Finset.mem_image.2 ⟨sig f', Finset.mem_univ _, hrep⟩, g, hg, 1, one_ne_zero, ?_⟩
  rw [map_one, mul_one]
  exact hfg
end GlobalTheory.KZ.FinLev
