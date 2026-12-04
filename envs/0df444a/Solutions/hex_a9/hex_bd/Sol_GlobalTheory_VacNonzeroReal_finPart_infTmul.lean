-- Prove2me | solution 1 for GlobalTheory.VacNonzeroReal.finPart_infTmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:52:06.951754+00:00
-- url     : https://prove2.me/submissions/0579472e-29b1-43b1-85f6-85e7039d99f9

import Mathlib
import Definitions.hex_dc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramAtPosDef
import Definitions.hex_c3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeCharMulInv
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePartZeroNeOfIsVacuumOrientedModel
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.VacNonzeroReal
variable {D : D7}
namespace GlobalTheory.VacNonzeroReal
theorem _root_.solution (x : Ainf D.host.F) (e : D.host.E) :
    finPart D (pairA D.host.F x 0 ⊗ₜ[D.host.F] e) = 0 := by
  show (Algebra.TensorProduct.map (sndA D.host.F) (AlgHom.id D.host.F D.host.E)) (pairA D.host.F x 0 ⊗ₜ[D.host.F] e) = 0
  rw [Algebra.TensorProduct.map_tmul]
  show (0 : Af D.host.F) ⊗ₜ[D.host.F] _ = 0
  rw [TensorProduct.zero_tmul]
end GlobalTheory.VacNonzeroReal
