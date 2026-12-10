-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.KapChoice.nonempty_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:13:00.800396+00:00
-- url     : https://prove2.me/submissions/4dac1112-a5a7-467f-8cc4-d72f107852c2

import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_f7.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlockFirstBlockEmb
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_94.hex_45.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ThIndep
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Theorems.hex_c9.hex_31.Thm_Formalism_L2_Ker_Cd_classNumber_ne
import Theorems.hex_80.hex_26.Thm_Formalism_L2_Ker_Cd_exists_prime_over
import Theorems.hex_9a.hex_46.Thm_Formalism_L2_Ker_Cd_exists_gen
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_ce.hex_ff.Thm_Formalism_L2_Ker_Cd_Inhab_mem_stdL
import Theorems.hex_e9.hex_b7.Thm_Formalism_L2_Ker_Cd_Inhab_single_mem_stdL
import Theorems.hex_ff.hex_df.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_mem_stdL
import Theorems.hex_04.hex_58.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_single_mem_stdL
import Theorems.hex_11.hex_35.Thm_P2M_Formalism_BasicNotions_Examples__Tame_exists_gen_d76d46e0bcba


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd
open Formalism.L2.Th1.H
open Formalism.MainNotions
open Formalism.L2.Ker.Cd.Inhab (mem_stdL single_mem_stdL)
variable {D : Car}
namespace Formalism.L2.Ker.Cd
namespace KapChoice
theorem _root_.solution (γ₀ : IsoK D)
    (h : ∀ p : ℕ, p.Prime → SplitK D p → ∃ γ : IsoK D, γ.AtP p) : Nonempty (KapChoice γ₀) := by
  obtain ⟨𝔮, -⟩ := exists_prime_over D 2 Nat.prime_two
  have a1 : ∀ p : ℕ, ∃ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.K),
      p.Prime → SplitK D p → ((p : ℕ) : 𝓞 D.host.K) ∈ 𝔭.asIdeal := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨𝔭, h𝔭⟩ := exists_prime_over D p hp; exact ⟨𝔭, fun _ _ => h𝔭⟩
    · exact ⟨𝔮, fun h' => absurd h' hp⟩
  choose pp hpp using a1
  choose pi hpi using fun p : ℕ => exists_gen D (pp p)
  have a3 : ∀ p : ℕ, ∃ γ : IsoK D, p.Prime → SplitK D p → γ.AtP p := by
    intro p
    by_cases hp : p.Prime ∧ SplitK D p
    · obtain ⟨γ, hγ⟩ := h p hp.1 hp.2; exact ⟨γ, fun _ _ => hγ⟩
    · exact ⟨γ₀, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose gaP hgaP using a3
  choose rt hrt using fun p : ℕ => IsAlgClosed.exists_pow_nat_eq
    (D.host.φ₀ (((pi p : 𝓞 D.host.K) : D.host.K) : D.host.E)
      / D.host.φ₀ (D.host.conj (((pi p : 𝓞 D.host.K) : D.host.K) : D.host.E)))
    (Nat.pos_of_ne_zero (mul_ne_zero two_ne_zero (classNumber_ne D)))
  exact ⟨⟨pp, hpp, pi, fun p _ _ => hpi p, gaP, hgaP, rt, fun p _ _ => hrt p⟩⟩
end KapChoice
end Formalism.L2.Ker.Cd
