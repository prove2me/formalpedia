-- Prove2me | solution 1 for GlobalTheory.SelTwistLe.rep_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:18:50.089728+00:00
-- url     : https://prove2.me/submissions/0f5aaf6b-cfbb-4c86-aba8-b9019cc51464

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_c8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsUnitReprOne
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_5a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotientMaximalIdealPowSmulTop
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions GlobalTheory.SelBaseChange GlobalTheory.BlochKatoBaseChangeLe
open scoped ENNReal
open GlobalTheory GlobalTheory.SelTwistLe
open Formalism.MainNotions.BlochKatoReduction
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ) (ψ : Formalism.MainNotions.N.GE D.nd →* (D.ntw.Ok i k)ˣ)
theorem solution (v : PlE D.host) (hv : v ∈ placesOver D.host.E (D.ntw.l i)) :
    matRep (Br.locM (D.ntwbr i v hv) ((latT D.ntw i s).comp (decS D.nd v))) =
      Gen.repV (bk0 D) i v hv (Gen.Tgl i s) := by
  refine MonoidHom.ext fun g => ?_
  change Matrix.toLinAlgEquiv' _ = Matrix.toLinAlgEquiv' _
  congr 1
  refine Matrix.ext fun a b => ?_
  change (D.ntwbr i v hv).toLL (latT D.ntw i s ((D.ntwbr i v hv).e.symm g).1 a b) =
    (D.ntwbr i v hv).toLL (((Gen.Tgl i s ((D.ntwbr i v hv).e.symm g).1 : GL _ _) : Matrix _ _ _) a b)
  congr 1
  generalize ((D.ntwbr i v hv).e.symm g).1 = γ
  change _ = (Matrix.scalar (Fin D.R.r) ((Gen.chiS i s γ)⁻¹).val * (D.ntw.rhoS i s γ).val :
    Matrix (Fin D.R.r) (Fin D.R.r) (D.ntw.O0 i)) a b
  simp [latT, twistM, Gen.chiS]
