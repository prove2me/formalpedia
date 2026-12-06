-- Prove2me | solution 2 for GlobalTheory.NormUnitInert.Arith.goal_of_cnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:11.616876+00:00
-- url     : https://prove2.me/submissions/83ba23b5-1f7e-4d59-85bf-2793df0e03a8

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_ab.hex_4f.Thm_GlobalTheory_NormUnitInert_Arith_goal_of_top
import Theorems.hex_27.hex_bd.Thm_GlobalTheory_NormUnitInert_Arith_descent
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_ee.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_descent
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b8.hex_67.Thm_Formalism_MainNotions_J_descent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsLocalization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.NormUnitInert GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}
namespace GlobalTheory.NormUnitInert.Arith
theorem _root_.solution (hst : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → ((p : ℕ) : 𝓞 K) ∈ P →
      P.map (RingOfIntegers.mapRingEquiv c) = P) :
    ∀ n, ∀ I : Ideal (𝓞 K), Ideal.absNorm I = n → Cnd c 𝔞 I → Goal p 𝔞 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I hn hC
    by_cases htop : I ⊔ Ideal.span {((p : ℕ) : 𝓞 K)} = ⊤
    · exact goal_of_top hC htop
    · obtain ⟨P, hPm, hle⟩ := Ideal.exists_le_maximal _ htop
      have hpP : ((p : ℕ) : 𝓞 K) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have hP0 : P ≠ ⊥ := by
        intro h
        rw [h, Ideal.mem_bot] at hpP
        exact hp.out.ne_zero (by exact_mod_cast hpP)
      obtain ⟨I', hC', hlt⟩ := descent hst hC hPm.isPrime hP0 hpP (le_sup_left.trans hle)
      exact ih _ (hn ▸ hlt) I' rfl hC'
end GlobalTheory.NormUnitInert.Arith
