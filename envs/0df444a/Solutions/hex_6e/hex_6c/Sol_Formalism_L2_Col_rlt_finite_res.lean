-- Prove2me | solution 1 for Formalism.L2.Col.rlt_finite_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:34.42115+00:00
-- url     : https://prove2.me/submissions/a48a0c55-f681-4dd2-877f-e9ae4063b4ee

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_7b.hex_55.Thm_Formalism_UG_P_csGlobApprox_local
import Theorems.hex_15.hex_49.Thm_Formalism_UG_P_csGlobApprox_vD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Valued RestrictedProduct Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS oToS frGL intGL)
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.L2.Col
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : Finite 𝓀[v.adicCompletion F] := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let ψ : 𝓞 F →+* 𝓀[v.adicCompletion F] := (IsLocalRing.residue 𝒪[v.adicCompletion F]).comp (rlt_toInt v)
  have hlt : ∀ r : 𝓞 F, r ∈ v.asIdeal → Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) r) < 1 := by
    intro r hr
    rw [Formalism.UG.P.csGlobApprox_vD]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v r).2 hr
  have hker : ∀ r ∈ v.asIdeal, ψ r = 0 := by
    intro r hr
    show IsLocalRing.residue _ (rlt_toInt v r) = 0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact hlt r hr
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    obtain ⟨r, hr⟩ := Formalism.UG.P.csGlobApprox_local v D hD0 x.1 x.2
    refine ⟨r, ?_⟩
    show IsLocalRing.residue _ (rlt_toInt v r) = IsLocalRing.residue _ x
    rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact lt_of_le_of_lt hr (hlt D hD)
  exact Finite.of_surjective (Ideal.Quotient.lift v.asIdeal ψ hker) (Ideal.Quotient.lift_surjective_of_surjective _ hker hsurj)
end Formalism.L2.Col
