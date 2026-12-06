-- Prove2me | solution 2 for GlobalTheory.KumVal.exists_unit_of_kum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:27:04.609464+00:00
-- url     : https://prove2.me/submissions/5518afa6-015e-43cb-ab68-914acc7a08b4

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertiaElementRestrictingToFiniteGalois
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Theorems.hex_98.hex_c1.Thm_GlobalTheory_KumVal_exists_unit_of_inert_fixes_dedekind
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_e9.hex_9b.Thm_GlobalTheory_SplitTorus_val_zero
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.KumVal
namespace GlobalTheory.KumVal
theorem _root_.solution : ∀ (k K Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (N : ℕ) (ζ : Ω), 0 < N → IsPrimitiveRoot ζ N →
    ∀ (w : K) (θ : Ω), w ≠ 0 → θ ^ N = algebraMap K Ω w →
    ∀ B : ValuationSubring Ω, GlobalTheory.NeedB.Over (FunctionField.ringOfIntegers k K).toSubring B →
      (∀ g : Ω ≃ₐ[K] Ω, Inert B g → kum (N := N) ζ θ g = 0) →
      ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K Ω (w / c ^ N)) = 1 := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ N ζ hN hζ w θ hw hθ B hB hk
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : CharZero K := (((algebraMap k[X] K).comp Polynomial.C).charZero_iff (RingHom.injective _)).1 inferInstance
  haveI : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have hNK0 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have hNinv : (N : K)⁻¹ ∈ FunctionField.ringOfIntegers k K := by
    have : ((algebraMap k[X] K).comp Polynomial.C) ((N : k)⁻¹) = (N : K)⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [← this]
    exact Subalgebra.algebraMap_mem _ _
  have hvN : B.valuation (N : Ω) = 1 := by
    have h1 : B.valuation (N : Ω) ≤ 1 := (B.valuation_le_one_iff _).2 (natCast_mem B N)
    have h2 := (B.valuation_le_one_iff _).2 (hB _ hNinv)
    have h0 : (N : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap K Ω)]; exact (_root_.map_ne_zero _).2 hNK0
    rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at h2
    exact le_antisymm h1 h2
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', eq_comm] at hθ
    exact hw ((_root_.map_eq_zero _).1 hθ)
  refine exists_unit_of_inert_fixes_dedekind (FunctionField.ringOfIntegers k K) K Ω B (fun x => hB _ x.2) N hN hvN ζ hζ
    w θ hw hθ fun g hg => ?_
  have hξ : (g θ / θ) ^ N = 1 := by
    rw [div_pow, ← map_pow, hθ, g.commutes, div_self ((_root_.map_ne_zero _).2 hw)]
  obtain ⟨i, hiN, hi⟩ := hζ.eq_pow_of_pow_eq_one hξ
  have h1 : g θ = ζ ^ ((i : ZMod N)).val * θ := by
    rw [ZMod.val_cast_of_lt hiN, hi]; field_simp
  have h2 := kum_choose_spec (N := N) ⟨_, h1⟩
  rwa [hk g hg, ZMod.val_zero, pow_zero, _root_.one_mul] at h2
end GlobalTheory.KumVal
