-- Prove2me | solution 1 for GlobalTheory.FormInner.congSub_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:12:11.514618+00:00
-- url     : https://prove2.me/submissions/7aea536a-5667-4262-bc23-ca7de50be98b

import Mathlib
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_9f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabMono
import Definitions.hex_9f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetMassEqRelIndexMulMass
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDoubleCosetsConjMaxCompact
import Definitions.hex_6f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantHermitianWeightForm
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
import Definitions.hex_12.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_AddCharThetaLawRearrangementIdentity
import Definitions.hex_eb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabFrame
import Theorems.hex_f9.hex_87.Thm_P2M_GlobalTheory_FormInner_relIndex_ne_zero_of_cover__f13e0b53a30d
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_CongIndex_finite_index_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
  Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.CoefDuty GlobalTheory.TwoLattices GlobalTheory.ClassRefine GlobalTheory.ClassPet
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FormInner
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.FormInner
theorem _root_.solution {J : Subgroup (GAf L n)} (hJ : IsBounded J) {N : ℕ} (hN : 0 < N) : (congSub L n N).relIndex J ≠ 0 := by
  obtain ⟨F, hF⟩ := (GlobalTheory.CongIndex.finite_index_conj L n J hJ 1 N hN).2.1
  exact relIndex_ne_zero_of_cover' F hF
end GlobalTheory.FormInner
