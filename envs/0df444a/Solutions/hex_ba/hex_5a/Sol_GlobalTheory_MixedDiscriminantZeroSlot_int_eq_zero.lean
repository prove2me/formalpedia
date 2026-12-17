-- Prove2me | solution 1 for GlobalTheory.MixedDiscriminantZeroSlot.int_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:16:31.623153+00:00
-- url     : https://prove2.me/submissions/bc16c7df-0187-4e47-8a04-fa3bcae71bd4

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_86.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MdiscEqZeroOfEqZero
import Theorems.hex_d1.hex_5e.Thm_GlobalTheory_MixedDiscriminantZeroSlot_mInt_eq_zero
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.MixedDiscriminantZeroSlot
namespace GlobalTheory.MixedDiscriminantZeroSlot
theorem _root_.solution {e : ℕ} (M : Man e) (P : Fin e → M.Pot) (u : M.Fun) (hP : ∀ i σ, IsPotential (M.A σ) (P i σ))
    (i₀ : Fin e) (h₀ : ∀ σ, LeviEq (M.A σ) (P i₀ σ) (LocPot.ofFun fun _ => 0)) : M.int P u = 0 := by
  unfold Man.int
  rw [Finset.sum_eq_zero fun σ _ => mInt_eq_zero (M.A σ) (fun i => P i σ) (u σ) (fun i => hP i σ) i₀ (h₀ σ),
    mul_zero]
end GlobalTheory.MixedDiscriminantZeroSlot
