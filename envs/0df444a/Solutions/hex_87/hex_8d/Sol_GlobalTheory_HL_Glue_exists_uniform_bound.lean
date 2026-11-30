-- Prove2me | solution 1 for GlobalTheory.HL.Glue.exists_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T07:54:01.65765+00:00
-- url     : https://prove2.me/submissions/70957c98-8a5b-4a5e-944d-1b71d8b597be

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemSpanSingleIff
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNatBoundLocalLatticesStandardAe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7d.hex_5c.Thm_GlobalTheory_HL_Glue_mem_span_single_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.Glue
namespace GlobalTheory.HL.Glue
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {sig : E →ₐ[F] E} (A : Places F E sig) (n : ℕ)
    (Λ : ∀ p, Submodule (A.L p).O (Fin n → (A.loc p).Ep))
    (hfin : {p | Λ p ≠ Submodule.span (A.L p).O
      (Set.range fun i => (Pi.single i 1 : Fin n → (A.loc p).Ep))}.Finite)
    (hm : ∀ p, ∃ m : ℕ, m ≠ 0 ∧ (∀ v : Fin n → (A.loc p).Ep, (∀ i, v i ∈ (A.L p).O) →
      (m : (A.loc p).Ep) • v ∈ Λ p) ∧ ∀ v ∈ Λ p, ∀ i, (m : (A.loc p).Ep) * v i ∈ (A.L p).O) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p, (∀ v : Fin n → (A.loc p).Ep, (∀ i, v i ∈ (A.L p).O) →
      (N : (A.loc p).Ep) • v ∈ Λ p) ∧ ∀ v ∈ Λ p, ∀ i, (N : (A.loc p).Ep) * v i ∈ (A.L p).O := by
  choose m hm0 hm1 hm2 using hm
  refine ⟨∏ q ∈ hfin.toFinset, m q, Finset.prod_ne_zero_iff.mpr fun q _ => hm0 q, fun p => ?_⟩
  by_cases hp : p ∈ hfin.toFinset
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m hp
    rw [hk]
    refine ⟨fun v hv => ?_, fun v hv i => ?_⟩
    · have h1 := hm1 p v hv
      have h2 : ((m p * k : ℕ) : (A.loc p).Ep) • v = k • ((m p : (A.loc p).Ep) • v) := by
        rw [← Nat.cast_smul_eq_nsmul (A.loc p).Ep, smul_smul]
        push_cast
        ring_nf
      rw [h2]
      exact nsmul_mem h1 k
    · have h1 := hm2 p v hv i
      have h2 : ((m p * k : ℕ) : (A.loc p).Ep) * v i = (k : (A.loc p).Ep) * ((m p : (A.loc p).Ep) * v i) := by
        push_cast; ring
      rw [h2]
      exact (A.L p).O.mul_mem (natCast_mem (A.L p).O k) h1
  · have hΛ : Λ p = Submodule.span (A.L p).O
        (Set.range fun i => (Pi.single i 1 : Fin n → (A.loc p).Ep)) := by
      by_contra h
      exact hp (hfin.mem_toFinset.mpr h)
    refine ⟨fun v hv => ?_, fun v hv i => ?_⟩
    · rw [hΛ, mem_span_single_iff]
      intro i
      have := (A.L p).O.mul_mem (natCast_mem (A.L p).O (∏ q ∈ hfin.toFinset, m q)) (hv i)
      simpa only [Pi.smul_apply, smul_eq_mul] using this
    · rw [hΛ, mem_span_single_iff] at hv
      exact (A.L p).O.mul_mem (natCast_mem (A.L p).O _) (hv i)
end GlobalTheory.HL.Glue
