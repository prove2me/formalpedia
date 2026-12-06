-- Prove2me | solution 1 for GlobalTheory.CrysCharJumps.adm20_of_fonOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:39:34.730458+00:00
-- url     : https://prove2.me/submissions/c272f595-cd71-4abf-92d4-f65fd23e41a7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_51.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInvAndHodgeTateJumpsNegStatement
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineCharJumpOneStatement
import Definitions.hex_d4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZeroStatement
import Definitions.hex_24.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwists
import Theorems.hex_44.hex_da.Thm_GlobalTheory_CrysCharJumps_hasJumps_prod
import Theorems.hex_b0.hex_96.Thm_GlobalTheory_CrysCharJumps_isJumpV_of_multV_ne
import Theorems.hex_51.hex_73.Thm_GlobalTheory_T_exists_crystalline_char_jump_one_alt
import Theorems.hex_33.hex_2d.Thm_GlobalTheory_T_unramifiedChar_isCrystalline_hodgeTate_zero
import Theorems.hex_cf.hex_f3.Thm_GlobalTheory_TwistRepCrys_isCrys_and_multV_twist
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory.CrysCharJumps Classical
theorem solution :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Formalism.MainNotions.tableLineDegreeTwo.adm20 D HW F := by
  intro D HW F l _ K LL hA
  refine ⟨fun a => ?_, ?_⟩
  · classical
    choose ψ hψ using fun τ₀ => GlobalTheory.T.exists_crystalline_char_jump_one_alt l (D.loc l) (D.locA l) (D.locT l) K LL hA τ₀
    haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
    haveI : Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) := Fintype.ofFinite _
    let c : (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → ℤ := fun τ =>
      if h : ∃ i, Formalism.MainNotions.tableLineDegreeTwo.Over ((HW l).W K 1 LL hA.2.2).emb i τ then a h.choose else 0
    have hp := hasJumps_prod (D.locA l) (D.locT l) ψ (fun τ₀ => hψ τ₀) c Finset.univ
    refine ⟨∏ τ, ψ τ ^ c τ, hp.1, hp.2.1, fun i τ hi b => ?_⟩
    rw [hp.2.2]
    have hex : ∃ i, Formalism.MainNotions.tableLineDegreeTwo.Over ((HW l).W K 1 LL hA.2.2).emb i τ := ⟨i, hi⟩
    have hc : c τ = a i := by
      simp only [c, dif_pos hex]
      congr 1
      apply ((HW l).W K 1 LL hA.2.2).emb_bij.1
      have h1 := hex.choose_spec
      unfold Formalism.MainNotions.tableLineDegreeTwo.Over at h1 hi
      exact h1.symm.trans hi
    simp [hc]
  · intro V _ _ _ _ _ _ _ ρ ρ' μ hρc hρ hμc hμI hρ'
    obtain ⟨hμcr, hμm⟩ := GlobalTheory.T.unramifiedChar_isCrystalline_hodgeTate_zero l (D.loc l) (D.locA l) (D.locT l) K LL μ hμc hμI
    have htw : IsTwistRep μ ρ ρ' := ⟨LinearEquiv.refl _ _, fun g x => by simp [hρ' g]⟩
    obtain ⟨h1, h2⟩ := GlobalTheory.TwistRepCrys.isCrys_and_multV_twist l (D.loc l) (D.locA l) (D.locT l) K LL
      V ρ V ρ' μ htw hμcr hρ
    refine ⟨h1, fun τ x => ?_⟩
    have hj : IsJumpV ((D.loc l).PD K) (charRep μ) τ 0 :=
      isJumpV_of_multV_ne _ τ 0 (by rw [hμm]; simp)
    simpa using h2 τ x 0 hj
