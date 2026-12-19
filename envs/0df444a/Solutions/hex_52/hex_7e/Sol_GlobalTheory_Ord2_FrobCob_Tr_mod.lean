-- Prove2me | solution 1 for GlobalTheory.Ord2.FrobCob.Tr_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T15:03:41.68027+00:00
-- url     : https://prove2.me/submissions/46e50513-73a6-439e-8f24-e1dabe5e577d

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_8a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoCocycleModPowCoboundaryOfFrobeniusSplit
import Theorems.hex_22.hex_a5.Thm_GlobalTheory_Ord2_FrobCob_natMul_memJ
import Theorems.hex_f8.hex_a7.Thm_GlobalTheory_Ord2_FrobCob_Tr_mem
import Theorems.hex_79.hex_b0.Thm_GlobalTheory_Ord2_FrobCob_Tr_periods
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_25.hex_43.Thm_GlobalTheory_Ord2_CupCob_norm_le_one_of_mem
import Theorems.hex_e3.hex_a3.Thm_PI_LocalEndW_norm_le_one_of_mem
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.FrobCob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.FrobCob
theorem _root_.solution (n : ℕ) (c : Coef l) (D K : Subgroup (G ℚ Ω)) (ξ : G ℚ Ω → G ℚ Ω → Qbar l) (g : G ℚ Ω) (hg : g ∈ D)
    (m : ℕ) (hgm : g ^ m ∈ K) (hepsK : ∀ k ∈ K, Cg n (eps l k) 1) (hint : ∀ s t, ξ s t ∈ c.O)
    (hcoc : ∀ r ∈ D, ∀ s ∈ D, ∀ t ∈ D, Cg n (eps l r * ξ s t + ξ r (s * t)) (ξ (r * s) t + ξ r s))
    (hinv : ∀ s ∈ D, ∀ t ∈ D, ∀ k ∈ K, Cg n (ξ (s * k) t) (ξ s t) ∧ Cg n (ξ s (t * k)) (ξ s t)) (j : ℕ) :
    Tr ξ g j - Tr ξ g (j % (m * l ^ n)) ∈ J l n := by
  have h := Tr_periods n c D K ξ g hg m hgm hepsK hint hcoc hinv (j % (m * l ^ n)) (l ^ n * (j / (m * l ^ n)))
  have ej : m * (l ^ n * (j / (m * l ^ n))) + j % (m * l ^ n) = j := by
    rw [← mul_assoc]; exact Nat.div_add_mod j (m * l ^ n)
  rw [ej] at h
  have hd : ‖Tr ξ g m - Tr ξ g 0‖ ≤ 1 :=
    CupCob.norm_le_one_of_mem c (sub_mem (Tr_mem c ξ g hint m) (Tr_mem c ξ g hint 0))
  have h2 := natMul_memJ (l := l) n (j / (m * l ^ n)) hd
  have e : Tr ξ g j - Tr ξ g (j % (m * l ^ n)) =
      (Tr ξ g j - (Tr ξ g (j % (m * l ^ n)) + ((l ^ n * (j / (m * l ^ n)) : ℕ) : Qbar l) * (Tr ξ g m - Tr ξ g 0))) +
      ((l ^ n * (j / (m * l ^ n)) : ℕ) : Qbar l) * (Tr ξ g m - Tr ξ g 0) := by ring
  rw [e]; exact add_mem h h2
end GlobalTheory.Ord2.FrobCob
