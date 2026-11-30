-- Prove2me | solution 1 for GlobalTheory.FrameCmp.ext_genPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:18:24.885558+00:00
-- url     : https://prove2.me/submissions/b610b94c-354f-44ab-86d4-c2d40a2e2647

import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_4d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFrames
import Theorems.hex_a2.hex_c7.Thm_GlobalTheory_FrameCmp_genPt_iff
import Theorems.hex_22.hex_db.Thm_GlobalTheory_FrameCmp_fromSpec_mem
import Theorems.hex_52.hex_04.Thm_GlobalTheory_FrameCmp_gs_fromSpec
import Theorems.hex_44.hex_a2.Thm_GlobalTheory_FrameCmp_ev_field_injective
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_06.hex_dd.Thm_GlobalTheory_FrameCmp_exists_domain_chart
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_a9.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_fromSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {Z : Scheme.{0}} (P : Probes Z)
variable {P} {R R' : Type} [CommRing R] [CommRing R'] {l m n : ℕ}
variable {x : Sp R ⟶ Z} {b : Fin n → P.F} {b' : Fin m → P.F} {b'' : Fin l → P.F}
variable {Z : Scheme.{0}} {P : Probes Z} {n m : ℕ}
variable [IsLocallyNoetherian Z] (hZ : Geo.Tor.IsNormalScheme Z) (z : Z ⟶ Sp ℤ) [Flat z]
include hZ
namespace GlobalTheory.FrameCmp
theorem _root_.solution {V : Z.Opens} {a b : Γ(Z, V)}
    (h : ∀ (K : Type) [Field K] (x : Sp K ⟶ Z) (pt : Sp K), x pt ∈ V → GenPt (x pt) → gs x pt V a = gs x pt V b) : a = b := by
  refine fn_ext fun p hp => ?_
  obtain ⟨W, hW, hpW, hle, _, -⟩ := exists_domain_chart hZ hp
  have hi := IsFractionRing.injective Γ(Z, W) (FractionRing Γ(Z, W))
  let pt : Sp (FractionRing Γ(Z, W)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)
  have hm : (spMap (algebraMap Γ(Z, W) (FractionRing Γ(Z, W))) ≫ hW.fromSpec) pt ∈ W := fromSpec_mem hW _
  have v : ∀ c : Γ(Z, V), gs (spMap (algebraMap Γ(Z, W) (FractionRing Γ(Z, W))) ≫ hW.fromSpec) pt V c =
      ev (𝟙 _) pt (algebraMap Γ(Z, W) (FractionRing Γ(Z, W)) ((Z.presheaf.map (homOfLE hle).op).hom c)) := fun c => by
    rw [← gs_res _ pt hle hm, gs_fromSpec, ev_spMap]
  have e := h _ _ pt (hle hm) ((genPt_iff (R := Γ(Z, W)) hW.fromSpec _ pt).2 hi)
  rw [v, v] at e
  rw [← gs_res _ p hle hpW, ← gs_res _ p hle hpW, hi (ev_field_injective pt e)]
end GlobalTheory.FrameCmp
