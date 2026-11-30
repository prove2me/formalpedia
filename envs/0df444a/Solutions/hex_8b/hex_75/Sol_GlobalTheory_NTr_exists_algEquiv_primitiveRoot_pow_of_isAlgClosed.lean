-- Prove2me | solution 1 for GlobalTheory.NTr.exists_algEquiv_primitiveRoot_pow_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:26.734262+00:00
-- url     : https://prove2.me/submissions/330639da-d470-4a72-85ae-ee638f14cb03

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.NTr
namespace GlobalTheory.NTr
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω] (ζ : Ω) (n : ℕ) (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (k : ℕ) (hk : k.Coprime n) : ∃ σ : Ω ≃+* Ω, σ ζ = ζ ^ k := by
  haveI : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  haveI : Normal ℚ Ω := IsAlgClosure.normal ℚ Ω
  haveI : NeZero (n : Ω) := ⟨by exact_mod_cast hn.ne'⟩
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral hn).tower_top
  have hk' : IsPrimitiveRoot (ζ ^ k) n := hζ.pow_of_coprime k hk
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic n ℚ := (Polynomial.cyclotomic_eq_minpoly_rat hζ hn).symm
  have hroot : ζ ^ k ∈ (minpoly ℚ ζ).aroots Ω := by
    rw [Polynomial.mem_aroots, hmin]
    refine ⟨Polynomial.cyclotomic_ne_zero n ℚ, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (Polynomial.isRoot_cyclotomic_iff).2 hk'
  let φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨ζ ^ k, hroot⟩
  let ψ : Ω →ₐ[ℚ] Ω := φ.liftNormal Ω
  refine ⟨(AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)).toRingEquiv, ?_⟩
  have h1 := φ.liftNormal_commutes Ω (IntermediateField.AdjoinSimple.gen ℚ ζ)
  rw [IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen] at h1
  simpa [ψ] using h1
end GlobalTheory.NTr
