-- Prove2me | solution 1 for GlobalTheory.ChevalleySUnits.exists_places_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:22.129519+00:00
-- url     : https://prove2.me/submissions/d4691a48-b9d2-490d-8ae5-546678af0b6a

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_f1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChevalleyUnits
import Definitions.hex_8f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowDescentCyclotomic
import Definitions.hex_76.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFrobFixesRootOfOneModPlace
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKummerField
import Theorems.hex_d6.hex_fd.Thm_GlobalTheory_ChevalleySUnits_core
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_df.hex_d5.Thm_GlobalTheory_ChevalleyUnitsProof_core
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.ChevalleySUnits
namespace GlobalTheory.ChevalleySUnits
theorem _root_.solution (E : Type) [Field E] [NumberField E] (Γ : Subgroup Eˣ) [Group.FG Γ]
    (S : Finset (HeightOneSpectrum (𝓞 E))) (m : ℕ) (hm : 0 < m) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 E)), Disjoint S T ∧
      ∀ x ∈ Γ, (∀ t ∈ T, t.valuation E ((x : E) - 1) < 1) → ∃ y : E, y ^ m = x := by
  classical
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp _ => exact core E Γ S p n hp
  | zero => exact absurd hm (lt_irrefl 0)
  | one => exact ⟨∅, Finset.disjoint_empty_right S, fun x _ _ => ⟨x, pow_one _⟩⟩
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨Ta, hSa, hTa⟩ := iha (by omega)
    obtain ⟨Tb, hSb, hTb⟩ := ihb (by omega)
    refine ⟨Ta ∪ Tb, Finset.disjoint_union_right.mpr ⟨hSa, hSb⟩, ?_⟩
    intro x hx hxT
    obtain ⟨ya, hya⟩ := hTa x hx fun t ht => hxT t (Finset.mem_union_left _ ht)
    obtain ⟨yb, hyb⟩ := hTb x hx fun t ht => hxT t (Finset.mem_union_right _ ht)
    have hx0 : (x : E) ≠ 0 := Units.ne_zero x
    have hbez : (a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, Nat.Coprime.gcd_eq_one hab, Nat.cast_one]
    refine ⟨ya ^ (Nat.gcdB a b) * yb ^ (Nat.gcdA a b), ?_⟩
    rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul]
    have e1 : ya ^ (Nat.gcdB a b * ((a * b : ℕ) : ℤ)) = (x : E) ^ ((b : ℤ) * Nat.gcdB a b) := by
      rw [← hya, ← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    have e2 : yb ^ (Nat.gcdA a b * ((a * b : ℕ) : ℤ)) = (x : E) ^ ((a : ℤ) * Nat.gcdA a b) := by
      rw [← hyb, ← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    rw [e1, e2, ← zpow_add₀ hx0, add_comm, hbez, zpow_one]
end GlobalTheory.ChevalleySUnits
