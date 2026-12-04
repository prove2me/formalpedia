-- Prove2me | solution 1 for GlobalTheory.NormOneTwist.finQuot_incA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:28:16.076947+00:00
-- url     : https://prove2.me/submissions/a0f0f1d4-6543-4e4c-a742-c9fb2c73ceda

import Mathlib
import Definitions.hex_66.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_IntegralSeries
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMapNormEquivariantBasis
import Definitions.hex_dc.hex_ce.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsXiOKEvenRamified
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteIdeleCharAtDeterminantRoots
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_e8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDetRoot
import Definitions.hex_c4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharacterTwistProps
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormOneTwist
variable {D : D7}
namespace GlobalTheory.NormOneTwist
theorem _root_.solution (e : D.host.Eˣ) :
    ((finQuot D (Units.map (incA D).toMonoidHom e) : (GlobalTheory.FinalJoin.AfE D)ˣ) : GlobalTheory.FinalJoin.AfE D) =
      (1 : Af D.host.F) ⊗ₜ[D.host.F] ((e : D.host.E) * D.sp.cm.sig ((e⁻¹ : D.host.Eˣ) : D.host.E)) := by
  rw [finQuot_val]
  show finPart D (incA D (e : D.host.E)) * sigR (Af D.host.F) D.sp.cm.sig (finPart D (incA D ((e⁻¹ : D.host.Eˣ) : D.host.E))) = _
  show ((1 : Af D.host.F) ⊗ₜ[D.host.F] (e : D.host.E)) *
    ((1 : Af D.host.F) ⊗ₜ[D.host.F] D.sp.cm.sig ((e⁻¹ : D.host.Eˣ) : D.host.E)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
end GlobalTheory.NormOneTwist
