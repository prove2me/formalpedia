-- Prove2me | solution 1 for GlobalTheory.PrimeToInertia.exists_coprime_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:52.503231+00:00
-- url     : https://prove2.me/submissions/e0b19d07-4294-4b15-a076-705da919f6ad

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Theorems.hex_0e.hex_66.Thm_GlobalTheory_PrimeToInertia_mem_of_pow_mem
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
namespace GlobalTheory.PrimeToInertia
theorem _root_.solution {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} (hA : IsPlaceOver A v)
    {l : ℕ} (hl : l.Prime) (hv : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal) (U : Subgroup (Dec (F := E) A))
    (ho : IsOpen (U : Set (Dec (F := E) A))) (j : Dec (F := E) A)
    (hj : j ∈ (primeTo E A l).subgroupOf (Dec (F := E) A)) : ∃ n, Nat.Coprime n l ∧ j ^ n ∈ U := by
  have : IsGalois E Ω := {}
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 ho
  have h1 : (1 : G E Ω) ∈ V := by
    have : (1 : Dec (F := E) A) ∈ (U : Set (Dec (F := E) A)) := U.one_mem
    rw [← hVU] at this
    exact this
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV h1
  have hf : Finite (G E Ω ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ H.isOpen
  obtain ⟨d, hd, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := H.toSubgroup)) j.1
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' l hl.ne_one
  refine ⟨m, ((Nat.Prime.coprime_iff_not_dvd hl).2 hm).symm, ?_⟩
  have := mem_of_pow_mem hA hl hv H.toSubgroup H.isOpen (pow_mem (Subgroup.mem_subgroupOf.1 hj) m) a
    (by rw [← pow_mul, mul_comm]; exact h)
  have h2 : j ^ m ∈ (U : Set (Dec (F := E) A)) := by
    rw [← hVU]
    exact hH this
  exact h2
end GlobalTheory.PrimeToInertia
