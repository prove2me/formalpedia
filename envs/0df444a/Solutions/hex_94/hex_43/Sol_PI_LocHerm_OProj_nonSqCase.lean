-- Prove2me | solution 1 for PI.LocHerm.OProj.nonSqCase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:15:46.352143+00:00
-- url     : https://prove2.me/submissions/f2a41875-eabb-42cb-b04e-6b8e17f18a1e

import Mathlib
import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_44.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_IsFieldOfNonsq
import Theorems.hex_2a.hex_eb.Thm_PI_LocHerm_OProj_isField_of_nonsq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj
namespace PI.LocHerm.OProj
theorem _root_.solution : NonSqCase := by
  intro F _ _ _ E _ _ _ _ M hOK θ _ hθc D hD0 hθD hns W _ _ P hP
  have := hOK.loc
  have := hOK.char0
  have hE : IsField E := isField_of_nonsq M.L θ hθc (D : F) hD0 hθD hns
  let _ : Field E := hE.toField
  have := M.L.free
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ M.L.rank
  have hO : (integralClosure 𝒪[F] E).toSubring = M.L.O := by
    ext x
    rw [M.L.O_def]
    rfl
  have : IsDedekindDomain (integralClosure 𝒪[F] E) := integralClosure.isDedekindDomain 𝒪[F] F E
  set C := integralClosure 𝒪[F] E with hC
  have : Module.IsTorsionFree 𝒪[F] C := .of_smul_eq_zero fun r c h => by
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have h' : ((r • c : C) : E) = 0 := by rw [h]; rfl
      rw [Subalgebra.coe_smul, Algebra.smul_def, mul_eq_zero] at h'
      have hr' : algebraMap 𝒪[F] E r ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply 𝒪[F] F E]
        refine (map_ne_zero _).mpr fun h0 => hr (Subtype.ext h0)
      exact Subtype.ext (h'.resolve_left hr')
  have hfinP : {I : Ideal C | I.IsPrime}.Finite := by
    have hm := IsDedekindDomain.primesOver_finite (IsLocalRing.maximalIdeal 𝒪[F]) C
    refine (hm.insert ⊥).subset fun I hI => ?_
    by_cases hI0 : I = ⊥
    · exact Or.inl hI0
    · right
      have hI : I.IsPrime := hI
      have hne : I.under 𝒪[F] ≠ ⊥ := fun h => hI0 (Ideal.eq_bot_of_comap_eq_bot h)
      have hmax : (I.under 𝒪[F]).IsMaximal := (Ideal.IsPrime.under 𝒪[F] I).isMaximal hne
      refine ⟨hI, ⟨(IsLocalRing.eq_maximalIdeal hmax).symm⟩⟩
  have : IsPrincipalIdealRing C := IsPrincipalIdealRing.of_finite_primes hfinP
  let e : C ≃+* M.L.O := RingEquiv.subringCongr hO
  have : IsPrincipalIdealRing M.L.O := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have : Module.Finite M.L.O P := Module.Finite.iff_fg.mpr hP
  have : Module.IsTorsionFree M.L.O P := .of_smul_eq_zero fun r p h => by
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have h' : ((r : E) • (p : W)) = 0 := by
        have h2 : r • (p : W) = 0 := by
          have := congrArg Subtype.val h
          simpa using this
        exact h2
      have hr' : (r : E) ≠ 0 := fun h0 => hr (Subtype.ext h0)
      exact Subtype.ext ((smul_eq_zero.mp h').resolve_left hr')
  infer_instance
end PI.LocHerm.OProj
