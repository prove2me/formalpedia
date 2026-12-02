-- Prove2me | solution 1 for GlobalTheory.StalkNoeth.stage_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:40:59.674644+00:00
-- url     : https://prove2.me/submissions/b8ac5358-2693-4028-8404-32238d66c207

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_fb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndEtaleAlgebraOfStrictlyHenselianEtaleStalkAf
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNoetherianRingOfDirectedPureUnionStatement
import Definitions.hex_a7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOverEtaleOfIsIndEtaleStatement
import Definitions.hex_08.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfEtaleOfIsIndEtale
import Theorems.hex_6d.hex_d6.Thm_GlobalTheory_StalkNoeth_isIndEtale_of_etale_of_isIndEtale
import Theorems.hex_c8.hex_4b.Thm_GlobalTheory_StalkNoeth_stageHom_algebraMap
import Theorems.hex_ba.hex_9c.Thm_GlobalTheory_IndEtaleLocal_flat_map_maximalIdeal_isSeparable
import Theorems.hex_d6.hex_73.Thm_GlobalTheory_StrictHensUnion_indEtale_over_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC IsLocalRing
open GlobalTheory GlobalTheory.StalkNoeth
namespace GlobalTheory.StalkNoeth
theorem _root_.solution {A W O : Type} [CommRing A] [CommRing W] [CommRing O] [IsLocalRing O] [Algebra A W] [Algebra A O]
    [Algebra.Etale A W] (hO : IndEt A O) (v : W →ₐ[A] O) :
    (∀ J : Ideal (Localization.AtPrime ((maximalIdeal O).comap (v : W →+* O))), (J.map (stageHom v)).comap (stageHom v) = J) ∧
      (maximalIdeal (Localization.AtPrime ((maximalIdeal O).comap (v : W →+* O)))).map (stageHom v) = maximalIdeal O := by
  set q := (maximalIdeal O).comap (v : W →+* O) with hq
  letI : Algebra W O := (v : W →+* O).toAlgebra
  haveI : IsScalarTower A W O := IsScalarTower.of_algebraMap_eq (fun a => (v.commutes a).symm)
  have h1 : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap W O) := isIndEtale_of_etale_of_isIndEtale A W O hO
  letI : Algebra (Localization.AtPrime q) O := (stageHom v).toAlgebra
  haveI : IsScalarTower W (Localization.AtPrime q) O :=
    IsScalarTower.of_algebraMap_eq (fun w => (stageHom_algebraMap v w).symm)
  have h2 : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap (Localization.AtPrime q) O) :=
    GlobalTheory.StrictHensUnion.indEtale_over_localization W (Localization.AtPrime q) O q.primeCompl h1
  haveI : IsLocalHom (algebraMap (Localization.AtPrime q) O) := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨⟨w, y⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl a
    rw [IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime q) q]
    have hu : IsUnit (v (y : W)) := by
      by_contra hy
      exact y.2 hy
    have h3 : algebraMap (Localization.AtPrime q) O (IsLocalization.mk' (Localization.AtPrime q) w y) * v y = v w := by
      rw [← stageHom_algebraMap v (y : W), ← stageHom_algebraMap v w]
      change stageHom v _ * stageHom v _ = stageHom v _
      rw [← map_mul, IsLocalization.mk'_spec]
    have h4 : IsUnit (v w) := h3 ▸ ha.mul hu
    intro hw
    exact hw h4
  obtain ⟨hfl, hmax, -⟩ := GlobalTheory.IndEtaleLocal.flat_map_maximalIdeal_isSeparable (Localization.AtPrime q) O h2
  haveI : Module.FaithfullyFlat (Localization.AtPrime q) O := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨fun J => Ideal.comap_map_eq_self_of_faithfullyFlat J, hmax⟩
end GlobalTheory.StalkNoeth
