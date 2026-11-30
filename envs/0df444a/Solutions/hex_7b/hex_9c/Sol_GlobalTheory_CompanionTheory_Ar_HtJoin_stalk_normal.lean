-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.stalk_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:33.646447+00:00
-- url     : https://prove2.me/submissions/6b9787ec-480b-4e62-ba97-478b7c229bc1

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_9b.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_exists_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution {κ : Type} {x : κ → Ω} (N : PModel ℤ x) (hN : Flat.NormalCpt N.ξ) (q : N.X) :
    IsDomain (N.X.presheaf.stalk q) ∧ IsIntegrallyClosed (N.X.presheaf.stalk q) := by
  let p : Cpt N.ξ := ⟨q, N.all q⟩
  have hinj : Function.Injective (genMap N.ξ p) := N.tie.gen.inj p
  haveI hd : IsDomain (N.X.presheaf.stalk q) := hinj.isDomain (genMap N.ξ p)
  refine ⟨hd, ?_⟩
  letI : Algebra (N.X.presheaf.stalk q) Ω := (genMap N.ξ p).toAlgebra
  haveI : FaithfulSMul (N.X.presheaf.stalk q) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  obtain ⟨c, hc⟩ := N.tie.cover p
  haveI : IsFractionRing (N.X.presheaf.stalk q) Ω := by
    refine IsFractionRing.of_field _ _ fun a => ?_
    obtain ⟨t, ht, h0, hta⟩ := exists_mul_mem N.tie hc.1 a
    obtain ⟨t', e⟩ := (N.tie.ring c hc.1 t).1 ht p hc
    obtain ⟨r', e'⟩ := (N.tie.ring c hc.1 _).1 hta p hc
    refine ⟨r', t', ?_⟩
    show a = genMap N.ξ p r' / genMap N.ξ p t'
    rw [e, e', mul_div_cancel_left₀ _ h0]
  refine (isIntegrallyClosed_iff Ω).2 fun {a} ha => ?_
  have ha' : IsIntegral (regAt N.ξ p) a :=
    IsIntegral.map_of_comp_eq (genMap N.ξ p).rangeRestrict (RingHom.id Ω) (RingHom.ext fun _ => rfl) ha
  obtain ⟨g, hg⟩ := hN p a ha'
  exact ⟨g, hg⟩
end GlobalTheory.CompanionTheory.Ar.HtJoin
