-- Prove2me | solution 1 for GlobalTheory.RootExch.PosLinear.eqv_perF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:25:31.996067+00:00
-- url     : https://prove2.me/submissions/3f7bbc82-2897-4422-92df-82ddc422622f

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_d7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffRational
import Definitions.hex_89.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActEEqOfConjRelated
import Definitions.hex_b6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffIntegrableContinuous
import Definitions.hex_91.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMap
import Definitions.hex_b1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBesselExchangeGroupIffRootExchange
import Definitions.hex_e9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRootExchangeMirrorIdentityStatement
import Definitions.hex_21.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnnihilatorSubsetCompact
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_ae.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBesselPeriodSesquilinear
import Theorems.hex_66.hex_3e.Thm_GlobalTheory_BesselConvDefinite_conj_mem_N
import Theorems.hex_fe.hex_07.Thm_GlobalTheory_CoeffRational_psiN_conj
import Theorems.hex_34.hex_06.Thm_GlobalTheory_Mem_BesselCoeffIndep_coeff_indep_and_equivariant
import Theorems.hex_78.hex_c6.Thm_GlobalTheory_RootExch_PosLinear_perF_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem solution (d : BesselDatum A B ι) {ψ} (hψ : IsStdChar D ψ (-1)) (μ 𝓕) {ν 𝓝} (hν : d.IsUnitPair ν 𝓝) {s}
    (hs : ∀ h, EmbRel B A ι (s h) h) (φ) {F : GA D B → ℂ} (hF : IsAutFun B F) (ε) :
    Eqv d ψ ε (perF d ψ μ 𝓕 ν 𝓝 s φ F) := by
  intro n hn _ g
  rw [perF_apply, perF_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  show φ h * d.coeff ψ ν 𝓝 F (s h * (n * g)) = _ * (φ h * d.coeff ψ ν 𝓝 F (s h * g))
  have e : s h * (n * g) = (s h * n * (s h)⁻¹) * (s h * g) := by simp only [mul_assoc, inv_mul_cancel_left]
  have e2 := GlobalTheory.CoeffRational.psiN_conj d ψ (hs h) (s h * n * (s h)⁻¹)
  have e3 : (s h)⁻¹ * (s h * n * (s h)⁻¹) * s h = n := by group
  rw [e3] at e2
  rw [e, (GlobalTheory.Mem.BesselCoeffIndep.coeff_indep_and_equivariant D A B ι d ψ hψ F hF.left ν 𝓝 hν).2 _
    (GlobalTheory.BesselConvDefinite.conj_mem_N d (hs h) hn), ← e2]
  ring
