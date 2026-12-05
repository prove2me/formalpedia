-- Prove2me | solution 1 for GlobalTheory.St.G.mlat_hT_lc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:13:52.241135+00:00
-- url     : https://prove2.me/submissions/8f236ea3-f0cd-42e4-8930-4ab8a9a97297

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_d2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MiddleLatticeSelfDualAnisotropicPairingStatement
import Definitions.hex_fe.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFactsStatement
import Definitions.hex_ef.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalHyperbolicFrameAnisotropicMemSpanTransStatement
import Definitions.hex_93.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDualVectorNormInvNotMemLocalStatement
import Definitions.hex_69.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedColumnLatticeHasLevelAndDualGenerator
import Theorems.hex_88.hex_ef.Thm_GlobalTheory_St_G_mlat_gram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word} {wt : (VS D).V ≃ₗ[D.host.E] (VS D).V}
theorem solution (hW : WittX X u wt) (d d' : Fin (D.R.N 0) → D.host.E) :
    (VS D).hT (Fintype.linearCombination D.host.E (qFr wt) d) (Fintype.linearCombination D.host.E (qFr wt) d') =
      Formalism.UG.hform (Formalism.L2.Forms.sigD D : D.host.E →+* D.host.E) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) d d' := by
  simp only [Fintype.linearCombination_apply, map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mlat_gram hW, Formalism.UG.hform, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RingHom.id_apply]
  have : ((Formalism.L2.Forms.sigD D : D.host.E →+* D.host.E)) (d i) = starRingEnd D.host.E (d i) := rfl
  rw [this]; ring
