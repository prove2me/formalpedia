-- Prove2me | solution 1 for GlobalTheory.etale_coeff_adjoin_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:28:46.855215+00:00
-- url     : https://prove2.me/submissions/6f0d9ace-96cc-42d9-af28-25ebaf439221

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfSemilocalDedekindOfBirational
import Theorems.hex_ce.hex_76.Thm_GlobalTheory_etale_of_birational_adjoin_root_of_unity
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_3c.hex_e8.Thm_GlobalTheory_CoeffRings_isIntegral_int_zeta
import Theorems.hex_35.hex_60.Thm_GlobalTheory_CoeffRings_mem_of_isIntegral
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Models
namespace GlobalTheory
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E)
    (l l₁ : Level H) (c : Coeff l) (c₁ : Coeff l₁) (p N : ℕ) (W : ValuationSubring ℂ)
    (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (hNp : N.Coprime p) (hN : 0 < N)
    (hF : c₁.F = c.F ⊔ IntermediateField.adjoin ℚ {zeta N}) (b : c.V W →+* c₁.V W)
    (hb : IsIncl b) : Etale (spMap b) := by
  classical
  obtain ⟨-, -, -, hloc⟩ := CoeffRings.coeff_isDedFrac E H l c
  obtain ⟨⟨⟨_, hdd⟩, -, hfrac⟩, hunit, -⟩ := hloc p W hp hW
  let _ : Algebra (c.V W) (c₁.V W) := b.toAlgebra
  unfold spMap
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom]
  change Algebra.Etale (c.V W) (c₁.V W)
  let ι₀ : c.V W →+* ℂ := c.F.val.toRingHom.comp (c.V W).subtype
  let ι₁ : c₁.V W →+* ℂ := c₁.F.val.toRingHom.comp (c₁.V W).subtype
  have hι₀ : Function.Injective ι₀ := fun x y h => Subtype.ext (Subtype.ext h)
  have hι₁ : Function.Injective ι₁ := fun x y h => Subtype.ext (Subtype.ext h)
  have hbι : ∀ x, ι₁ (algebraMap (c.V W) (c₁.V W) x) = ι₀ x := hb
  have hinj : Function.Injective (algebraMap (c.V W) (c₁.V W)) := fun x y h =>
    hι₀ (by rw [← hbι, ← hbι, h])
  have hζF : zeta N ∈ c₁.F := by
    rw [hF]
    exact (le_sup_right : IntermediateField.adjoin ℚ {zeta N} ≤ c.F ⊔ IntermediateField.adjoin ℚ {zeta N})
      (IntermediateField.mem_adjoin_simple_self ℚ (zeta N))
  have hζW : (⟨zeta N, hζF⟩ : c₁.F) ∈ c₁.V W :=
    ValuationSubring.mem_comap.mpr (CoeffRings.mem_of_isIntegral W (CoeffRings.isIntegral_int_zeta hN))
  let z : c₁.V W := ⟨⟨zeta N, hζF⟩, hζW⟩
  have hzι : ι₁ z = zeta N := rfl
  have hz : z ^ N = 1 := hι₁ (by
    rw [map_pow, map_one, hzι]
    exact (Complex.isPrimitiveRoot_exp N hN.ne').pow_eq_one)
  have hπ : ((p : ℕ) : c.V W) ≠ 0 := fun h => hp.ne_zero (by
    have h1 := congrArg ι₀ h
    rw [map_natCast, map_zero] at h1
    exact_mod_cast h1)
  have hπ' : algebraMap (c.V W) (c₁.V W) (p : c.V W) ∈ IsLocalRing.maximalIdeal (c₁.V W) := by
    rw [map_natCast, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    rcases (ValuationSubring.mem_nonunits_iff_or W).mp hW with h0 | hinv
    · exact hp.ne_zero (by exact_mod_cast h0)
    · apply hinv
      have h1 : ι₁ ↑u * ι₁ ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      rw [hu, map_natCast] at h1
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact ValuationSubring.mem_comap.mp (↑u⁻¹ : c₁.V W).2
  let A' := Algebra.adjoin (c.V W) {z}
  let P : ℂ → Prop := fun y => ∃ d : c.V W, d ≠ 0 ∧ ∃ a ∈ A', ι₁ a = ι₀ d * y
  have hPF : ∀ y ∈ c.F, P y := by
    intro y hy
    obtain ⟨⟨a, d⟩, had⟩ :=
      @IsLocalization.surj _ _ _ _ _ (c.V W).subtype.toAlgebra hfrac ⟨y, hy⟩
    have had' : y * ι₀ d = ι₀ a := congrArg (fun t : c.F => (t : ℂ)) had
    refine ⟨d, nonZeroDivisors.coe_ne_zero d, algebraMap (c.V W) (c₁.V W) a,
      Subalgebra.algebraMap_mem _ _, ?_⟩
    rw [hbι, ← had', mul_comm]
  have hadd : ∀ y₁ y₂, P y₁ → P y₂ → P (y₁ + y₂) := by
    rintro y₁ y₂ ⟨d₁, hd₁, a₁, ha₁, e₁⟩ ⟨d₂, hd₂, a₂, ha₂, e₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂,
      algebraMap (c.V W) (c₁.V W) d₂ * a₁ + algebraMap (c.V W) (c₁.V W) d₁ * a₂,
      A'.add_mem (A'.mul_mem (A'.algebraMap_mem _) ha₁) (A'.mul_mem (A'.algebraMap_mem _) ha₂), ?_⟩
    rw [map_add, map_mul, map_mul, hbι, hbι, e₁, e₂, map_mul]
    ring
  have hmul : ∀ y₁ y₂, P y₁ → P y₂ → P (y₁ * y₂) := by
    rintro y₁ y₂ ⟨d₁, hd₁, a₁, ha₁, e₁⟩ ⟨d₂, hd₂, a₂, ha₂, e₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, a₁ * a₂, A'.mul_mem ha₁ ha₂, ?_⟩
    rw [map_mul, e₁, e₂, map_mul]
    ring
  let T : Subalgebra ℚ ℂ :=
    { carrier := {y | P y}
      mul_mem' := fun {y₁ y₂} h₁ h₂ => hmul y₁ y₂ h₁ h₂
      add_mem' := fun {y₁ y₂} h₁ h₂ => hadd y₁ y₂ h₁ h₂
      algebraMap_mem' := fun r => hPF _ (c.F.algebraMap_mem r) }
  have hle : c₁.F.toSubalgebra ≤ T := by
    have := c.fin
    rw [hF, IntermediateField.sup_toSubalgebra_of_left]
    refine sup_le (fun y hy => hPF y hy) ?_
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (CoeffRings.isIntegral_int_zeta hN).tower_top.isAlgebraic]
    refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    exact ⟨1, one_ne_zero, z, Algebra.subset_adjoin rfl, by rw [map_one, one_mul]; exact hzι⟩
  have hfr : ∀ x : c₁.V W, ∃ a ∈ A', ∃ b' ∈ A', b' ≠ 0 ∧ x * b' = a := by
    intro x
    obtain ⟨d, hd, a, ha, e⟩ := hle (x : c₁.F).2
    refine ⟨a, ha, algebraMap (c.V W) (c₁.V W) d, A'.algebraMap_mem d,
      fun h => hd (hinj (by rw [h, map_zero])), hι₁ ?_⟩
    rw [map_mul, hbι, e]
    exact mul_comm _ _
  exact etale_of_birational_adjoin_root_of_unity (c.V W) (c₁.V W) hinj hN (hunit N hNp) hz
    (p : c.V W) hπ hπ' hfr
end GlobalTheory
