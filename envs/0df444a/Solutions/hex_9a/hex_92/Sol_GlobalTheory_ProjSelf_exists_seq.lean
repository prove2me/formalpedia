-- Prove2me | solution 1 for GlobalTheory.ProjSelf.exists_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:13.845118+00:00
-- url     : https://prove2.me/submissions/93a06d22-7325-42f0-bb98-012a2c663b2c

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_42.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquarStatement
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_cd.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsGaugeAdjointIntegralEndPairAddStatement
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeAdjointEndPairElementaryBlockStatement
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LimitIdempotentRangeLeSumEigenspacesStatement
import Definitions.hex_ff.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsSelfConjugatePlace
import Theorems.hex_a7.hex_94.Thm_GlobalTheory_ProjSelf_pow_kill
import Theorems.hex_93.hex_25.Thm_GlobalTheory_ProjSelf_idem_cauchy
import Theorems.hex_bf.hex_5d.Thm_GlobalTheory_ProjSelf_em_idem
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_62.hex_a9.Thm_Formalism_FG_InjVAux_HasOrd_sub
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_9c.hex_35.Thm_Formalism_L2_FormalSeriesBounds_Van_mul_right
import Theorems.hex_30.hex_19.Thm_GlobalTheory_ActLimit_TendsS_sub
import Theorems.hex_27.hex_dd.Thm_GlobalTheory_ActionLimit_Low_add
import Theorems.hex_2d.hex_2d.Thm_GlobalTheory_ActionLimit_Low_mono
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ProjSelf
variable {C : Type} [Field C] {V : VF C}
variable {O : Type} [CommRing O] {ι : Type} (em : ι → (O →+* C))
namespace GlobalTheory.ProjSelf
theorem _root_.solution (hint : ∀ a x, V.Ge 0 (em a x)) {ε : O} (h : ∃ y, ε * ε - ε = (V.l : O) * y)
    (h1 : ∀ a, V.MM (em a ε - 1)) (hP : ∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, ε * x = (V.l : O) * y)
    (φ : ι → C) (hφ : ∀ N : ℕ, ∃ x : O, ∀ a, V.Ge N (φ a - em a x)) :
    ∃ s : ℕ → O, (∀ n, ∃ y, s (n + 1) - s n = (V.l : O) ^ n * y) ∧ (∀ n, ε ^ (V.l ^ n) ∣ s n) ∧
      ∀ a (N : ℕ), ∃ n0, ∀ n ≥ n0, V.Ge N (φ a - em a (s n)) := by
  choose x hx using hφ
  refine ⟨fun n => ε ^ (V.l ^ n) * x n, fun n => ?_, fun n => dvd_mul_right _ _, fun a N => ⟨N, fun n hn => ?_⟩⟩
  · have h2 : (V.l : O) ^ n ∣ ε ^ n * (x (n + 1) - x n) := by
      refine pow_kill em hint hP n _ fun a => ?_
      have := (hx n a).sub ((hx (n + 1) a).mono (by push_cast; linarith))
      convert this using 1
      rw [map_sub]
      ring
    have h3 : n ≤ V.l ^ n := (Nat.lt_pow_self V.l_prime.one_lt).le
    have h4 : (V.l : O) ^ n ∣ ε ^ (V.l ^ n) * (x (n + 1) - x n) :=
      h2.trans (mul_dvd_mul_right (pow_dvd_pow _ h3) _)
    have h5 := ((idem_cauchy h n).mul_right (x (n + 1))).add h4
    have e : ε ^ (V.l ^ (n + 1)) * x (n + 1) - ε ^ (V.l ^ n) * x n =
      (ε ^ V.l ^ (n + 1) - ε ^ V.l ^ n) * x (n + 1) + ε ^ V.l ^ n * (x (n + 1) - x n) := by ring
    show (V.l : O) ^ n ∣ ε ^ (V.l ^ (n + 1)) * x (n + 1) - ε ^ (V.l ^ n) * x n
    rw [e]
    exact h5
  · have h2 := (hx n a).sub ((hint a (x n)).mul_int (em_idem (em a) (hint a) h (h1 a) n))
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    refine VF.Ge.mono ?_ hn'
    convert h2 using 1
    rw [map_mul]
    ring
end GlobalTheory.ProjSelf
