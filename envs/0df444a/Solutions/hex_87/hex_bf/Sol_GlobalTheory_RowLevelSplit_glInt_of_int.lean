-- Prove2me | solution 1 for GlobalTheory.RowLevelSplit.glInt_of_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:52:27.049962+00:00
-- url     : https://prove2.me/submissions/b2ef4936-521f-4f7e-bb83-859ed219470f

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_3a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameComponentEqOneOffSplitPlaceOfTrivOutsideStatement
import Definitions.hex_02.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardFrameConjugateCloseStatement
import Definitions.hex_a5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateIntoK1Statement
import Definitions.hex_b4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceOverSplitPlaceEqChosenOrConjugateStatement
import Definitions.hex_a8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameSplitPlaceEntriesOffPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RowLevelSplit
set_option maxHeartbeats 2000000
theorem solution {D : D7} {n : ℕ} (y : GL (Fin n) (EAf D))
    (i1 : ∀ a b, y.val a b ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (i2 : ∀ a b, (y⁻¹).val a b ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) :
    ∃ z : GL (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E), Formalism.L2.DIV.intGL D.host.F D.host.E n z = y ∧
      ∀ a b, ((z.val a b : Formalism.L2.Herm.intAf D.host.F D.host.E) : EAf D) = y.val a b := by
  let φ : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E) →+* Matrix (Fin n) (Fin n) (EAf D) :=
    RingHom.mapMatrix (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype
  have inj : Function.Injective φ := fun M N h => Matrix.ext fun a b => Subtype.ext (congrFun (congrFun h a) b)
  let zM : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E) := Matrix.of fun a b => ⟨_, i1 a b⟩
  let zI : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E) := Matrix.of fun a b => ⟨_, i2 a b⟩
  have e1 : φ zM = y.val := by ext a b; rfl
  have e2 : φ zI = (y⁻¹).val := by ext a b; rfl
  have m1 : zM * zI = 1 := inj (show φ (zM * zI) = φ 1 by rw [map_mul, map_one, e1, e2, Units.mul_inv])
  have m2 : zI * zM = 1 := inj (show φ (zI * zM) = φ 1 by rw [map_mul, map_one, e1, e2, Units.inv_mul])
  exact ⟨⟨zM, zI, m1, m2⟩, Units.ext e1, fun a b => rfl⟩
