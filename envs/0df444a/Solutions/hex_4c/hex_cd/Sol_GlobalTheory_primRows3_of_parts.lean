-- Prove2me | solution 1 for GlobalTheory.primRows3_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T20:59:21.730783+00:00
-- url     : https://prove2.me/submissions/0a033a5f-fe41-491b-9d91-380e8b860e51

import Mathlib
import Definitions.hex_ab.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointLiftRangeLeGoodBlockEigenspacesStatement
import Definitions.hex_97.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelGoodFormsDimsAgreePartwiseStatement
import Definitions.hex_0d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelRowsEqPrincipalRowsOfTypeStatement
import Definitions.hex_f0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelWFormsEqPrincipalFormsStatement
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelRowsOrthogonalSumOfPartsStatement
import Definitions.hex_37.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelWOrthogonalSumOfPartsStatement
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_6e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimRows3OfParts
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_DimPartsFull_dimParts
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_5a.hex_c9.Thm_GlobalTheory_PartDims_dimParts
import Theorems.hex_0d.hex_62.Thm_GlobalTheory_T_adjointLift_range_le_goodBlock_eigenspaces
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_T_baseLevelW_forms_eq_principalForms
import Theorems.hex_dc.hex_4a.Thm_GlobalTheory_T_baseLevelW_orthogonalSum_of_parts
import Theorems.hex_68.hex_c0.Thm_GlobalTheory_T_baseLevel_goodForms_dims_agree_partwise
import Theorems.hex_39.hex_f4.Thm_GlobalTheory_T_levelRows_eq_principalRows_of_type
import Theorems.hex_9e.hex_9a.Thm_GlobalTheory_T_levelRows_orthogonalSum_of_parts
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → HoweUnram → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) {s : ℕ}, GlobalTheory.Chain.LiftInteg D → A3.fam3.Ok3 s → R.WeakCharacterisation F → R.toRealDat.ExAt → ((∀ t (k : A3.okI t × List ℕ), A3.heckeRI t k = 0 ∨ ∃ y, Formalism.L2.Col.InertTypeOk (A3.A.fam.R t).n y ∧ A3.heckeRI t k = A3.heckeRI t (k.1, y)) ∧ ∀ j t (k : A3.okI t × List ℕ), A3.heckeLI j t k = 0 ∨ ∃ y, Formalism.L2.Col.InertTypeOk (A3.A.fam.L j t).n y ∧ A3.heckeLI j t k = A3.heckeLI j t (k.1, y)) → GoodStable A3.A.X → GlobalTheory.CuspMult.CuspDecomp D → GlobalTheory.CuspMult.MultEq R.toRealDat → (∀ t, (A3.A.fam.R t).OkH ∧ (A3.rowI t).InertRationalAdjoint) → (∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint) → R.PHecke F → R.PGUnit F → R.PGEquiv F → Formalism.IndefR.Rat.RowTest (R.toCx3 F) → Formalism.IndefR.Rat.LiftTest (R.toCx3 F) → Formalism.IndefR.Rat.LiftTestB (R.toCx3 F) false → (∀ hW, HeckeIntertwiningLifts A3 (R.toCx3 F) hW → U2.OntoC A3 (R.toCx3 F) F.P0 F.ψ0 F.P1 F.ψ1 hW) → (∀ b, (lv (F.fc (R.toCx3 F).zs) b).Pos) → R.PPos → R.PrincipalLevelBijective F → R.PThmB → R.toRealDat.LUnif → (R.toCx3 F).MLat false → R.PThmA → (R.toCx3 F).GalD F.cr false → PrimRows3 R F := by
  intro hCusp hHowe D G _ _ Pl0 I0 T A3 Ks _ _ _ R F s hLift hOk hC hEx hInert hGS hCD hME hR hL hHk hGU hGE hRT hLT hLTB hOnto hPos hPP hH2 hB hU hM hA hGal
  have hPP' : 0 < R.kap ∧ ∀ i t p, 0 < R.lam3 i t p A3.A.v0 := ⟨hPP.1, fun i t p => hPP.2 i t p _⟩
  exact
    { heckeR := hR
      heckeL := hL
      hecke := hHk
      gUnit := hGU
      gEquiv := hGE
      block := GlobalTheory.T.adjointLift_range_le_goodBlock_eigenspaces hCusp R F hLift hOk hC hEx hGE
      rowTest := hRT
      liftTest := hLT
      liftTestB := hLTB
      liftOnto := hOnto
      pos := hPos
      posScal := hPP
      levE := GlobalTheory.T.levelRows_eq_principalRows_of_type hCusp hHowe R F hLift hOk hC hEx hInert hGE hPos hPP' hB hRT
      h2P := hH2
      thmB := hB
      sumE := GlobalTheory.T.levelRows_orthogonalSum_of_parts hCusp hHowe R F hLift hOk hC hEx hInert hR hGE hPos hPP' hB
      unif := hU
      mLat := hM
      levW := GlobalTheory.T.baseLevelW_forms_eq_principalForms hCusp hHowe R F hLift hOk hC hEx hInert hGS hCD hME hGE hPos hPP' hA hLT hU
      thmA := hA
      sumW := GlobalTheory.T.baseLevelW_orthogonalSum_of_parts hCusp hHowe R F hLift hOk hC hEx hInert hGS hCD hME hR hGE hPos hPP' hB hU
      scalConj := hGal
      dimParts := GlobalTheory.T.baseLevel_goodForms_dims_agree_partwise hCusp R F hOk hC hEx hGS hCD hME hU }
end GlobalTheory
