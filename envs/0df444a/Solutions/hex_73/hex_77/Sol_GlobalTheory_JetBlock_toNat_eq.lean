-- Prove2me | solution 1 for GlobalTheory.JetBlock.toNat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:50:26.241826+00:00
-- url     : https://prove2.me/submissions/343e2c0c-3d84-421e-8f6a-c2f7e77850fd

import Mathlib
import Definitions.hex_73.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedWittNormSquare
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_59.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormLeOfCoord
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalRowWeight
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_c5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSubstLe
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFockLSqLe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_53.hex_57.Thm_GlobalTheory_JetDeg_natW_cast
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_LvT_PtNorm_eN_eq
import Theorems.hex_37.hex_ec.Thm_GlobalTheory_LvT_PtNorm_eN_pos
import Theorems.hex_eb.hex_75.Thm_GlobalTheory_LvT_PtNorm_fockF_eq
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_LvT_PtNorm_fockL_nonneg
import Theorems.hex_9b.hex_8a.Thm_GlobalTheory_LvT_PtNorm_gram_dot
import Theorems.hex_73.hex_34.Thm_GlobalTheory_LvT_PtNorm_gram_psd
import Theorems.hex_8e.hex_ab.Thm_GlobalTheory_LvT_PtNorm_gram_sub_psd
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LvT_PtNorm_psd_prod
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_WeylMinorDual_natW_cast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
open Formalism.REAL (fockF)
open GlobalTheory.SubstMem (padRows)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (substAdj sharp ptTable)
open GlobalTheory.IndefiniteRowSideFullHecke.PaddedWittNormSquare
open GlobalTheory.LvT.PtNorm (eN eN_pos eN_eq fockF_eq fockL_nonneg gram gram_dot gram_psd gram_sub_psd psd_prod)
open GlobalTheory.JetPoint (expL expR)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JetBlock
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetBlock
theorem _root_.solution {lam ν : DomWeight a} {lam' : DomWeight b} {s' s : ℤ} (h : IsStepWeight lam ν lam' s' s) (i : Fin a) :
    (ν.w i).toNat = lam.natW i + lastEntry ν := by
  have ha := i.pos
  have h1 := GlobalTheory.JetDeg.natW_cast lam i
  have h2 := h.1 i
  have h3 := h.1 ⟨a - 1, by omega⟩
  have h4 := h.2.1 ⟨a - 1, by omega⟩
  have h5 := h.2.1 i
  unfold lastEntry
  unfold DomWeight.detShift at h1 ⊢
  rw [dif_pos ha] at h1 ⊢
  omega
end GlobalTheory.JetBlock
