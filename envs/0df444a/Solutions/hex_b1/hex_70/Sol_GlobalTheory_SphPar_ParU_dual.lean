-- Prove2me | solution 1 for GlobalTheory.SphPar.ParU.dual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:44.038507+00:00
-- url     : https://prove2.me/submissions/5eb43ec2-e7a4-4d1d-9b58-37651ac30b1d

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_83.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceOffLevelSetProperties
import Definitions.hex_95.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRepresentativesOfSupportStatement
import Definitions.hex_9f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorSupportTransferRankStatement
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymmStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabelStatement
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabelStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_8c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiserStatement
import Definitions.hex_ce.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularWeightsOfGapTwo
import Definitions.hex_55.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetRowOfGaloisRow
import Theorems.hex_40.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PolarisedDualSystem_dualLab_dualLab
import Theorems.hex_2d.hex_20.Thm_GlobalTheory_SphPar_bcPar_map_inv
import Theorems.hex_da.hex_50.Thm_GlobalTheory_T_unitary_divisor_dual_label

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem GlobalTheory.HeckeParts
open Formalism.IndefR.Bridge (SplitOff)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphPar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ} {lab lab' : List ℤ → Prop}
  {c c' : List ℤ → ℂ} {s : Multiset ℂ}
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {ϖ : L} {σ : L →+* L} {q : ℕ}
theorem solution (hU : IsUnramInv ϖ σ q) (h : ParU σ q n lab (fun d => c (dualLab d)) s)
    (hl : ∀ d, lab' d → d.length = n ∧ lab (dualLab d)) : ParU σ q n lab' c (s.map (·⁻¹)) := by
  obtain ⟨α₀, hα₀⟩ := h.2.1
  have hs : s.map (·⁻¹) = s := by rw [← hα₀, bcPar_map_inv]
  rw [hs]
  refine ⟨h.1, h.2.1, fun α hα φ hφ d hd => ?_⟩
  have := h.2.2 α hα φ hφ _ (hl d hd).2
  beta_reduce at this
  rw [dualLab_dualLab] at this
  rw [← this]
  congr 1
  funext g
  have hiff : HasDiv (intL L) d (g : GL (Fin n) L) ↔ HasDiv (intL L) (dualLab d) (g : GL (Fin n) L) :=
    ⟨GlobalTheory.T.unitary_divisor_dual_label L σ n d g hU.2.1 (hl d hd).1 g.2, fun h1 => by
      have := GlobalTheory.T.unitary_divisor_dual_label L σ n _ g hU.2.1 (by simpa [dualLab] using (hl d hd).1) g.2 h1
      rwa [dualLab_dualLab] at this⟩
  classical
  simp only [divInd, Set.indicator_apply, Set.mem_ofPred_eq, hiff, Pi.one_apply]
