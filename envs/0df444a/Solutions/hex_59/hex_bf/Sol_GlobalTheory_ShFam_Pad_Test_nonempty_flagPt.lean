-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.Test.nonempty_flagPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:33.658901+00:00
-- url     : https://prove2.me/submissions/1eccf823-90ed-485e-9f1c-a430d3994bbd

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_e2.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleStageOfPackage
import Theorems.hex_ad.hex_ff.Thm_GlobalTheory_ShFam_Pad_Test_exists_flagPt
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_44.hex_05.Thm_GlobalTheory_ShFam_Pad_Guard_exists_flagPt
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Test
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.Pad.Test
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
    (Z : Model Xo c β) [Nonempty (gen Z)] : Nonempty (FlagPt Z Qb) := by
  have := isProper_genStr Z
  have : CompactSpace (gen Z) := QuasiCompact.compactSpace_of_compactSpace (genStr Z)
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := gen Z)).exists_closed_singleton Set.univ_nonempty
  have := isClosed_singleton_iff_isClosedImmersion.1 hx
  let φ := Spec.preimage ((gen Z).fromSpecResidueField x ≫ genStr Z)
  have h1 : IsFinite (Spec.map φ) := by
    rw [Spec.map_preimage]
    exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance
  let k : Type := (gen Z).residueField x
  let _ : Algebra c.F k := φ.hom.toAlgebra
  have : Module.Finite c.F k := (IsFinite.SpecMap_iff φ).1 h1
  have : Algebra.IsAlgebraic ℚ c.F := have := c.fin; inferInstance
  let em : c.F →+* Qb := (IntermediateField.inclusion (le_algebraicClosure ℚ ℂ c.F)).toRingHom
  let _ : Algebra c.F Qb := em.toAlgebra
  have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  let ψ : k →ₐ[c.F] Qb := IsAlgClosed.lift
  obtain ⟨z, -⟩ := exists_flagPt Z Qb (spMap ψ.toRingHom ≫ (gen Z).fromSpecResidueField x)
  exact ⟨z⟩
end GlobalTheory.ShFam.Pad.Test
