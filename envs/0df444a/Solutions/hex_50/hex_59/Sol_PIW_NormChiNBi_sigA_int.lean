-- Prove2me | solution 1 for PIW.NormChiNBi.sigA_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:07:33.907771+00:00
-- url     : https://prove2.me/submissions/285eed98-2103-43c8-85e3-0524b6f542c6

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)
namespace PIW.NormChiNBi
theorem _root_.solution {c : I.E ⊗[I.F] Af I.F} (hc : c ∈ IntAf I.F I.E) : sigA I c ∈ IntAf I.F I.E := by
  have key : IntAf I.F I.E ≤ (IntAf I.F I.E).comap (sigA I) := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨⟨x, hx⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩)
    · obtain ⟨a, rfl⟩ := hx
      show Formalism.UG.sigR I.cm.sig (Af I.F) ((algebraMap (𝓞 I.E) I.E a) ⊗ₜ[I.F] (1 : Af I.F)) ∈ IntAf I.F I.E
      rw [Formalism.UG.sigR, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have hi : IsIntegral ℤ (I.cm.sig (algebraMap (𝓞 I.E) I.E a)) :=
        map_isIntegral_int I.cm.sig.toRingHom (RingOfIntegers.isIntegral_coe a)
      exact Subring.subset_closure (Or.inl ⟨⟨_, ⟨⟨_, hi⟩, rfl⟩⟩, rfl⟩)
    · show Formalism.UG.sigR I.cm.sig (Af I.F) ((1 : I.E) ⊗ₜ[I.F] y) ∈ IntAf I.F I.E
      rw [Formalism.UG.sigR, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
      exact Subring.subset_closure (Or.inr ⟨⟨y, hy⟩, rfl⟩)
  exact key hc
end PIW.NormChiNBi
