-- Prove2me | solution 1 for GlobalTheory.FrameMove.redFn_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:07:44.563841+00:00
-- url     : https://prove2.me/submissions/85bb28d9-a4bc-41c3-876d-13d954c2eccc

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_04.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSConjGen
import Definitions.hex_a4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OToSAlgebraMap
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralAdelicElementExists
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameMove
open Formalism.UG (bc cT)
namespace GlobalTheory.FrameMove
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (y h : GL (Fin n) (Formalism.L2.Herm.intAf F E)) (w : Pl E) :
    redFn (β * intGL F E n y) w (frGL β h) = bc (resS F w) (y⁻¹ * h * y) := by
  have e : frGL β h = frGL (β * intGL F E n y) (y⁻¹ * h * y) := by
    show β * intGL F E n h * β⁻¹ = (β * intGL F E n y) * intGL F E n (y⁻¹ * h * y) * (β * intGL F E n y)⁻¹
    rw [map_mul, map_mul, map_inv]; group
  rw [e, redFn_frGL]
end GlobalTheory.FrameMove
