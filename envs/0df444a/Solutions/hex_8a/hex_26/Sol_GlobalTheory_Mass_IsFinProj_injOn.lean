-- Prove2me | solution 1 for GlobalTheory.Mass.IsFinProj.injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:12:55.635048+00:00
-- url     : https://prove2.me/submissions/2e2039aa-ee9a-4849-865e-8ab22bc712bc

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {σ J} {π : HA (AF F) σ J →* HA (Af F) σ J}
omit [NumberField E]
namespace GlobalTheory.Mass
namespace IsFinProj
theorem _root_.solution (h : IsFinProj σ J π) : Set.InjOn π (ratIn (AF F) σ J) := by
  haveI : Nontrivial (Af F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    exact (Formalism.UG.evalV F ⟨P, hP.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩).toRingHom.domain_nontrivial
  haveI : Nontrivial (Af F ⊗[F] E) :=
    (Algebra.TensorProduct.includeLeft_injective (R := F) (S := F) (A := Af F) (B := E)
      (algebraMap F E).injective).nontrivial
  rintro x ⟨u, -, hu⟩ y ⟨v, -, hv⟩ e
  have e1 : bc (inclR (F := F) (Af F)) u = bc (inclR (F := F) (Af F)) v := by
    have hx := h x
    have hy := h y
    rw [e, hy] at hx
    change bc _ ((HR (AF F) σ J).subtype y) = bc _ ((HR (AF F) σ J).subtype x) at hx
    rw [← hu, ← hv] at hx
    exact hx.symm
  have e2 : u = v := Units.ext (Matrix.map_injective (inclR (F := F) (E := E) (Af F)).injective (congrArg Units.val e1 :
    (u : Matrix (Fin M) (Fin M) E).map (inclR (F := F) (Af F)) = (v : Matrix (Fin M) (Fin M) E).map (inclR (F := F) (Af F))))
  exact Subtype.ext (hu.symm.trans (e2 ▸ hv))
end IsFinProj
end GlobalTheory.Mass
