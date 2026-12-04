-- Prove2me | solution 1 for GlobalTheory.LevelRowsObj.mem_mult_withP_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:15.711959+00:00
-- url     : https://prove2.me/submissions/4677da7e-7624-42dd-b5e5-40d0668e4609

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
import Theorems.hex_fe.hex_a3.Thm_GlobalTheory_LevelRowsObj_hasType_flag1
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_31.hex_e1.Thm_Formalism_IndefR_Lev_IsPLevel_hasType
import Theorems.hex_60.hex_c9.Thm_GlobalTheory_LevelRows_levelType_eigenfunction_of_liftable_element
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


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
variable {V : HSp D} {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
namespace GlobalTheory.LevelRowsObj
theorem _root_.solution (hl : LiftsExist V β L) {S : D.what₂.Tau → SPar} (θ : InfFam D) (M : DSModel V S)
    (P : LevelP L.Pg L.r ℂ) (U : MMap M) :
    U ∈ Mult θ M (levS V β (withP L P)) (levChi V β (withP L P)) ↔
      U ∈ Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L)) ∧
        ∀ p : P.H, postOn M (actL V β L p.1) U = ((P.chi p : ℂˣ) : ℂ) • U := by
  rw [GlobalTheory.MultMem.mem_mult_iff, GlobalTheory.MultMem.mem_mult_iff]
  constructor
  · intro h
    have hT : ∀ v, HasType V β (withP L P) (U v) := fun v κ hκ y => h.lev v κ hκ y
    refine ⟨⟨h.aut, h.cusp, fun v κ hκ y => hasType_flag1 (hT v) κ hκ y, h.equiv, h.cont⟩, fun p => ?_⟩
    ext v y
    exact congrFun (GlobalTheory.LevelRows.levelType_eigenfunction_of_liftable_element (hT v) p (hl _)) y
  · rintro ⟨h, hP⟩
    refine ⟨h.aut, h.cusp, fun v κ hκ y => ?_, h.equiv, h.cont⟩
    exact IsPLevel.hasType (V := V) (β := β) (L := L) (P := P)
      ⟨fun κ hκ y => h.lev v κ hκ y, fun p => congrArg (fun W : MMap M => W v) (hP p)⟩ κ hκ y
end GlobalTheory.LevelRowsObj
