-- Prove2me | solution 2 for GlobalTheory.RealMultEigen.diagonalizable_corank_le_two
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:40:46.638996+00:00
-- url     : https://prove2.me/submissions/480a5350-2425-4067-b922-9f16240bc65f

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_70.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDeRhamEigenspaceCorankLeTwo
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMultEigen
theorem _root_.solution {V : Type*} {κ : Type} [AddCommGroup V] [Module ℂ V] (b : Module.Basis κ ℂ V) (S : Module.End ℂ V) (ν : κ → ℂ)
    (hS : ∀ k, S (b k) = ν k • b k) (k₁ k₂ : κ) (hν : ∀ k, ν k = 0 → k = k₁ ∨ k = k₂) :
    Module.rank ℂ (V ⧸ LinearMap.range S) ≤ 2 ∧ Disjoint (LinearMap.ker S) (LinearMap.range S) := by
  classical
  have hrepr : ∀ y k, b.repr (S y) k = ν k * b.repr y k := by
    intro y k
    have hext : (Finsupp.lapply k).comp (b.repr.toLinearMap.comp S) =
        ν k • (Finsupp.lapply k).comp b.repr.toLinearMap := by
      refine b.ext fun j => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hS, map_smul,
        Module.Basis.repr_self, Finsupp.lapply_apply, LinearMap.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply]
      (try rw [Finsupp.single_apply]); split_ifs with h <;> simp [h]
    exact LinearMap.congr_fun hext y
  constructor
  · have hmem : ∀ k, Submodule.Quotient.mk (p := LinearMap.range S) (b k) ∈
        Submodule.span ℂ ({Submodule.Quotient.mk (b k₁), Submodule.Quotient.mk (b k₂)} :
          Set (V ⧸ LinearMap.range S)) := by
      intro k
      by_cases hk : ν k = 0
      · rcases hν k hk with rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      · have : b k ∈ LinearMap.range S :=
          ⟨(ν k)⁻¹ • b k, by rw [map_smul, hS, smul_smul, inv_mul_cancel₀ hk, one_smul]⟩
        rw [(Submodule.Quotient.mk_eq_zero _).2 this]
        exact Submodule.zero_mem _
    have hspan : Submodule.span ℂ ({Submodule.Quotient.mk (b k₁), Submodule.Quotient.mk (b k₂)} :
          Set (V ⧸ LinearMap.range S)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
      have hv : v ∈ Submodule.span ℂ (Set.range b) := b.span_eq ▸ Submodule.mem_top
      have := Submodule.mem_map_of_mem (f := (LinearMap.range S).mkQ) hv
      rw [Submodule.map_span] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact hmem k
    calc Module.rank ℂ (V ⧸ LinearMap.range S)
        = Module.rank ℂ (⊤ : Submodule ℂ (V ⧸ LinearMap.range S)) := (rank_top ℂ (V ⧸ LinearMap.range S)).symm
      _ = Module.rank ℂ (Submodule.span ℂ ({Submodule.Quotient.mk (b k₁), Submodule.Quotient.mk (b k₂)} :
          Set (V ⧸ LinearMap.range S))) := by rw [hspan]
      _ ≤ Cardinal.mk ({Submodule.Quotient.mk (b k₁), Submodule.Quotient.mk (b k₂)} :
          Set (V ⧸ LinearMap.range S)) := rank_span_le _
      _ ≤ 2 := by
          refine (Cardinal.mk_insert_le).trans ?_
          rw [Cardinal.mk_singleton]; norm_num
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨y, rfl⟩
    apply b.ext_elem
    intro k
    have h1 := congrArg (fun z => b.repr z k) (LinearMap.mem_ker.1 hx)
    simp only [hrepr, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
    rcases mul_eq_zero.1 h1 with h | h
    · rw [h, zero_mul]
    · exact h
