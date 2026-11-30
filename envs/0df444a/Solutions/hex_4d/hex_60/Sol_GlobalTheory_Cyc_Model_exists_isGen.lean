-- Prove2me | solution 1 for GlobalTheory.Cyc.Model.exists_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:12:57.01793+00:00
-- url     : https://prove2.me/submissions/7b48c55b-7b48-4b08-81bc-75f6c453680a

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_9b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PowLtFirstRadius
import Theorems.hex_93.hex_02.Thm_GlobalTheory_Cyc_Model_cyc_irred
import Theorems.hex_f8.hex_f5.Thm_GlobalTheory_Cyc_Model_norm_sub_of_pow_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Model
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc Polynomial
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.Model
theorem _root_.solution {χ : GQ l →* ℚ_[l]ˣ} (hχ : IsCyc χ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ g, IsGen χ (base l) j g := by
  have hl : l.Prime := Fact.out
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.one_lt
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Om l) (l ^ (j + 1))
  have hco : (1 + l ^ j).Coprime (l ^ (j + 1)) := by
    apply Nat.Coprime.pow_right
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [pow_succ, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hζ' := hζ.pow_of_coprime _ hco
  have hmin : minpoly ℚ_[l] (ζ ^ (1 + l ^ j)) = minpoly ℚ_[l] ζ := by
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible (cyc_irred j),
      ← hζ'.minpoly_eq_cyclotomic_of_irreducible (cyc_irred j)]
  obtain ⟨g, hg⟩ : ∃ g : GQ l, g ζ = ζ ^ (1 + l ^ j) :=
    (isConjRoot_iff_exists_algEquiv.mp (hmin : IsConjRoot ℚ_[l] _ ζ))
  refine ⟨g, ?_, ?_⟩
  · have hle : Ks (base l) j ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      refine sup_le (inf_le_left.trans bot_le) (IntermediateField.adjoin_le_iff.mpr ?_)
      intro x hx
      have hp : IsPrimitiveRoot (ζ ^ l) (l ^ j) := hζ.pow (pow_pos hl.pos _) (by ring)
      obtain ⟨i, -, rfl⟩ := hp.eq_pow_of_pow_eq_one hx
      have h1 : g ((ζ ^ l) ^ i) = (ζ ^ l) ^ i := by
        rw [map_pow, map_pow, hg, ← pow_mul ζ (1 + l ^ j), add_mul, one_mul, pow_add, ← pow_succ,
          hζ.pow_eq_one, mul_one]
      have : Subgroup.zpowers g ≤ MulAction.stabilizer (GQ l) ((ζ ^ l) ^ i) :=
        (Subgroup.zpowers_le).mpr h1
      exact fun σ => this σ.2
    intro x
    exact hle x.2 ⟨g, Subgroup.mem_zpowers g⟩
  · obtain ⟨a, ha, hga⟩ := hχ g (j + 1) ζ hζ.pow_eq_one
    have hb := norm_sub_of_pow_eq hζ (hga.symm.trans hg)
    have hn : ‖(l : ℚ_[l]) ^ j‖ = (l : ℝ) ^ (-(j : ℤ)) := Padic.norm_p_pow j
    have hlt : ‖((χ g : ℚ_[l]) - a) + ((a : ℚ_[l]) - ((1 + l ^ j : ℕ) : ℚ_[l]))‖ < ‖(l : ℚ_[l]) ^ j‖ := by
      refine (Padic.nonarchimedean _ _).trans_lt ?_
      rw [hn]
      refine (max_le ha hb).trans_lt (zpow_lt_zpow_right₀ hl1 (by push_cast; omega))
    have e : (χ g : ℚ_[l]) - 1 = (((χ g : ℚ_[l]) - a) + ((a : ℚ_[l]) - ((1 + l ^ j : ℕ) : ℚ_[l]))) + (l : ℚ_[l]) ^ j := by
      push_cast; ring
    rw [e, Padic.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le, hn]
end GlobalTheory.Cyc.Model
