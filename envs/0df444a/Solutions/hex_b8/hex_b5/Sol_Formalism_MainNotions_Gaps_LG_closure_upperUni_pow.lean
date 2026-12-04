-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.closure_upperUni_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:17:59.356224+00:00
-- url     : https://prove2.me/submissions/2fa53c4e-e387-4149-9f5b-6b8c315404c6

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Definitions.hex_58.hex_5d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralRed
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab
import Theorems.hex_17.hex_c4.Thm_Formalism_MainNotions_Gaps_MI_isUnitri_mul
import Theorems.hex_75.hex_f1.Thm_Formalism_MainNotions_Gaps_MI_isUnitri_one
import Theorems.hex_39.hex_87.Thm_Formalism_MainNotions_Gaps_MI_isUnitri_pow
import Theorems.hex_c0.hex_5c.Thm_Formalism_MainNotions_Gaps_MI_isUnitri_pow_char


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution {A : Type} [CommRing A] [Nontrivial A] (k g : ℕ) [Fact g.Prime] [CharP A g]
    (x : GL (Fin k) A) (hx : x ∈ Subgroup.closure (upperUni k A)) : x ^ (g ^ k) = 1 := by
  have hg : g.Prime := Fact.out
  have hpow : ∀ x : GL (Fin k) A, Formalism.MainNotions.StandardLattice.IsUnitri (x : Matrix (Fin k) (Fin k) A) → x ^ (g ^ k) = 1 := by
    intro x hx
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact Formalism.MainNotions.Gaps.MI.isUnitri_pow_char g hx
  let U : Subgroup (GL (Fin k) A) :=
    { carrier := {x | Formalism.MainNotions.StandardLattice.IsUnitri (x : Matrix (Fin k) (Fin k) A)}
      mul_mem' := fun {a b} ha hb => by
        show Formalism.MainNotions.StandardLattice.IsUnitri ((a * b : GL (Fin k) A) : Matrix (Fin k) (Fin k) A)
        rw [Units.val_mul]
        exact Formalism.MainNotions.Gaps.MI.isUnitri_mul ha hb
      one_mem' := by
        show Formalism.MainNotions.StandardLattice.IsUnitri ((1 : GL (Fin k) A) : Matrix (Fin k) (Fin k) A)
        rw [Units.val_one]
        exact Formalism.MainNotions.Gaps.MI.isUnitri_one
      inv_mem' := fun {a} ha => by
        show Formalism.MainNotions.StandardLattice.IsUnitri ((a⁻¹ : GL (Fin k) A) : Matrix (Fin k) (Fin k) A)
        have hpos : 0 < g ^ k := pow_pos hg.pos k
        have h1 : a ^ (g ^ k - 1) * a = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
          exact hpow a ha
        have h2 : a⁻¹ = a ^ (g ^ k - 1) := (eq_inv_of_mul_eq_one_left h1).symm
        rw [h2, Units.val_pow_eq_pow_val]
        exact Formalism.MainNotions.Gaps.MI.isUnitri_pow ha _ }
  have hle : Subgroup.closure (upperUni k A) ≤ U := by
    rw [Subgroup.closure_le]
    intro y hy
    exact ⟨fun i j hij => (hy i j).1 hij, fun i => (hy i i).2⟩
  exact hpow x (hle hx)
end Formalism.MainNotions.Gaps.LG
