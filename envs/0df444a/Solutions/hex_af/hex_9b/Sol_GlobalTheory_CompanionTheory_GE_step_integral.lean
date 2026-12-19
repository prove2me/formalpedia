-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.step_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:58:11.54037+00:00
-- url     : https://prove2.me/submissions/827c45b2-62e3-4374-8c08-c92dc5882887

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_12.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedSystemKilledByIdealStatement
import Definitions.hex_08.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceTopIdealStatement
import Definitions.hex_00.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherianIdealIntegralOrSplitStatement
import Definitions.hex_62.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealSheafWellFoundedGtStatement
import Definitions.hex_c5.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystemStatement
import Definitions.hex_43.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProductIdealStatement
import Definitions.hex_3d.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChowCoverIntegralStatement
import Definitions.hex_51.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProjectiveOpenStatement
import Definitions.hex_d8.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProperPushforwardStatement
import Definitions.hex_62.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GrothendieckExistenceClosedAltBis
import Definitions.hex_99.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GrothendieckExistenceClosed
import Theorems.hex_82.hex_ce.Thm_GlobalTheory_T_artin_rees_closed_system
import Theorems.hex_b3.hex_ca.Thm_GlobalTheory_T_coherent_subobject_coherent
import Theorems.hex_bd.hex_c0.Thm_GlobalTheory_T_exists_chow_cover_integral
import Theorems.hex_f0.hex_cd.Thm_GlobalTheory_T_formal_existence_projective_open
import Theorems.hex_d4.hex_9d.Thm_GlobalTheory_T_formal_existence_proper_pushforward
import Theorems.hex_34.hex_c1.Thm_GlobalTheory_T_restricted_system_killed_by_ideal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_6e.hex_34.Thm_P2M_UpperTheory_Reformulated_B_LimitOfFinite_exists_limit_of_finite__77fbe7ded2da


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GroundTheory.Arith.SchemeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) (hI : IsAdicComplete I A)
    {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsSeparated (X ↘ Spec (.of A))]
    [LocallyOfFiniteType (X ↘ Spec (.of A))] [QuasiCompact (X ↘ Spec (.of A))]
    (J : X.IdealSheafData) [IsIntegral J.subscheme]
    (IH : ∀ J' : X.IdealSheafData, J < J' → Statement I J') : Statement I J := by
  intro E hE S hS hK hP
  have hln : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of A))
  letI : J.subscheme.Over (Spec (.of A)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of A))⟩
  have h1 : IsSeparated (J.subscheme ↘ Spec (.of A)) :=
    (inferInstance : IsSeparated (J.subschemeι ≫ (X ↘ Spec (.of A))))
  have h2 : LocallyOfFiniteType (J.subscheme ↘ Spec (.of A)) :=
    (inferInstance : LocallyOfFiniteType (J.subschemeι ≫ (X ↘ Spec (.of A))))
  have h3 : QuasiCompact (J.subscheme ↘ Spec (.of A)) :=
    (inferInstance : QuasiCompact (J.subschemeι ≫ (X ↘ Spec (.of A))))
  obtain ⟨N, Y, i, O, ψ, W, hi, hψ, hcomm, hW, hiso⟩ := GlobalTheory.T.exists_chow_cover_integral (A := A) (X := J.subscheme)
  letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ i ≫ ProjSpace.toSpecBase A N⟩
  have hZ : Statement I (⊥ : (O : Scheme.{0}).IdealSheafData) := GlobalTheory.T.formal_existence_projective_open I hI i hi O
  have hover : (ψ ≫ J.subschemeι) ≫ (X ↘ Spec (.of A)) = ((O : Scheme.{0}) ↘ Spec (.of A)) := by
    change (ψ ≫ J.subschemeι) ≫ (X ↘ Spec (.of A)) = O.ι ≫ i ≫ ProjSpace.toSpecBase A N
    rw [hcomm, Category.assoc]
    rfl
  obtain ⟨D, c, J', hDq, hDP, hc, hJ, hkill⟩ := GlobalTheory.T.formal_existence_proper_pushforward I hI J hZ ψ hψ hover W hW hiso hE hS hK hP
  obtain ⟨c', hS', hP', halg⟩ := GlobalTheory.T.artin_rees_closed_system I hE hS hP D hDq c hc
  exact halg (IH J' hJ _ (GlobalTheory.T.coherent_subobject_coherent hE D hDq) _ hS' (GlobalTheory.T.restricted_system_killed_by_ideal I J' D S c' hkill) hP') hDP
end GlobalTheory.CompanionTheory.GE
