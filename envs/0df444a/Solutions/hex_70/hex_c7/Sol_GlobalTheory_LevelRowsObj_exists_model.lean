-- Prove2me | solution 1 for GlobalTheory.LevelRowsObj.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:51.34839+00:00
-- url     : https://prove2.me/submissions/838fcbab-53a5-4d08-a939-22055f8fad82

import Mathlib
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TypedRowsIdempotent
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_63.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionIsAction
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Theorems.hex_eb.hex_88.Thm_Formalism_IndefR_Mult_goodPart_le
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_GardingVec_sm_ne_bot
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_HilbertModel_exists_hmod
import Theorems.hex_cd.hex_63.Thm_GlobalTheory_SchurConst_ipM_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelRowsObj
open GlobalTheory.IndefiniteRowSideFullHecke.TypeCharacterLevelRows
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks}
namespace GlobalTheory.LevelRowsObj
theorem _root_.solution (hθ : IsInfFam R.θ) (hν : R.models_ν0)
    (hfin : FiniteDimensional ℂ (Mult R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv))))
    (hS : SchurMult R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) R.ν0 R.fd0) :
    ∃ M : HMod (MMap (R.MY 0)), M.Is (R.EEat R.triv) (ipM (R.MY 0) R.ν0 R.fd0) := by
  obtain ⟨h1, h2⟩ := GlobalTheory.SchurConst.ipM_posDef D R.θ _ _ (R.MY 0) _ _ R.ν0 R.fd0 hθ hν.1.1 hν.2 hS
    (GlobalTheory.GardingVec.sm_ne_bot D _ _ _)
  exact GlobalTheory.HilbertModel.exists_hmod _ _ _ (Submodule.finiteDimensional_of_le (goodPart_le _ _ _ _ _))
    (fun x hx y hy z hz => h1 x hx.1 y hy.1 z hz.1) fun x hx => h2 x hx.1
end GlobalTheory.LevelRowsObj
