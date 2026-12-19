-- Prove2me | solution 1 for UpperTheory.Gal.projectedFormsSystemPart.linkedUnlE_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:16:24.70999+00:00
-- url     : https://prove2.me/submissions/09b8f6ae-2511-4ea7-80c5-ece0e47ce184

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_69.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_LogarithmicNormBounds_LinkedUnitaryEndsOfInputs
import Definitions.hex_d7.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_PointTheoremBaseObject
import Definitions.hex_0e.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_LevelRelationTwoX
import Definitions.hex_00.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_SymUse
import Definitions.hex_35.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_SdStmt
import Definitions.hex_1a.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AutomorphicPointGalois
import Definitions.hex_f5.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_EndPtOf
import Definitions.hex_a2.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_ChainRankFourGood
import Definitions.hex_5b.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_IsSeed
import Definitions.hex_55.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_COpenEx
import Definitions.hex_69.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_PrSeedPtOf
import Definitions.hex_e3.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_UnitaryRankTwoFlags
import Theorems.hex_29.hex_d7.Thm_UpperTheory_Gal_projectedFormsSystemPart_UnitaryRankTwoFlagsAlt
import Theorems.hex_14.hex_97.Thm_UpperTheory_Gal_projectedFormsSystemPart_openEx2E_alt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_06.hex_21.Thm_GlobalTheory_nonempty_padicAlgCl_ringEquiv_complex
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_c3.hex_18.Thm_UpperTheory_GalN_V_AwV_tw
import Theorems.hex_c1.hex_e2.Thm_UpperTheory_GalN_V_Wit_tw
import Theorems.hex_84.hex_01.Thm_UpperTheory_Gal_projectedFormsSystemPart_red2_alt
import Theorems.hex_d3.hex_8a.Thm_UpperTheory_Lit_Car_RelA_tw
import Theorems.hex_e0.hex_2c.Thm_UpperTheory_V_J_endJ
import Theorems.hex_4f.hex_39.Thm_UpperTheory_V_J_unramified_algebraic_weights
import Theorems.hex_ca.hex_69.Thm_UpperTheory_V_J_xiArith
import Theorems.hex_d2.hex_b8.Thm_UpperTheory_V_J_xiEx
import Theorems.hex_7b.hex_07.Thm_UpperTheory_V_J_xiTI
import Theorems.hex_b8.hex_a3.Thm_UpperTheory_V_X_So_coefOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af

namespace UpperTheory.V.J

open UpperTheory.V.Pr

private theorem oe_norm {l : ℕ} [Fact l.Prime] {x : PadicAlgCl l} (h : IsIntegral ℤ_[l] x) : ‖x‖ ≤ 1 := by
  have hq : IsIntegral ℚ_[l] x := Algebra.IsIntegral.isIntegral x
  change spectralValue (minpoly ℚ_[l] x) ≤ 1
  rw [spectralValue_le_one_iff (minpoly.monic hq)]
  intro n
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[l] h, Polynomial.coeff_map]
  exact PadicInt.norm_le_one _

private theorem oe_field {l : ℕ} [Fact l.Prime] {R : Type} [CommRing R] [Algebra ℤ_[l] R] [Module.Finite ℤ_[l] R]
    (φ : R →ₐ[ℤ_[l]] PadicAlgCl l) :
    ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧ ∀ x, φ x ∈ E ∧ ‖φ x‖ ≤ 1 := by
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := ℤ_[l]) (M := R)
  haveI := (t.finite_toSet.image φ).to_subtype
  refine ⟨IntermediateField.adjoin ℚ_[l] (φ '' (t : Set R)),
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun x => ⟨?_,
      oe_norm ((Algebra.IsIntegral.isIntegral (R := ℤ_[l]) x).map φ)⟩⟩
  have hx : x ∈ Submodule.span ℤ_[l] (t : Set R) := ht ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb =>
    rw [map_smul, ← algebraMap_smul ℚ_[l] a]
    exact IntermediateField.smul_mem _ hb

private theorem oe_big {l : ℕ} [Fact l.Prime] (c : Coef l) (A : Subalgebra c.O (PadicAlgCl l)) [Module.Finite c.O A] :
    ∃ c₂ : Coef l, c.O ≤ c₂.O ∧ ∀ x ∈ A, x ∈ c₂.O := by
  haveI : Module.Finite ℤ_[l] A := Module.Finite.trans c.O A
  obtain ⟨E₁, f₁, m₁⟩ := oe_field c.O.val
  obtain ⟨E₂, f₂, m₂⟩ := oe_field (A.val.restrictScalars ℤ_[l])
  obtain ⟨c₂, hc⟩ := UpperTheory.V.X.So.coefOf l (E₁ ⊔ E₂)
  exact ⟨c₂, fun x hx => (hc x).2 ⟨(le_sup_left : E₁ ≤ E₁ ⊔ E₂) (m₁ ⟨x, hx⟩).1, (m₁ ⟨x, hx⟩).2⟩,
    fun x hx => (hc x).2 ⟨(le_sup_right : E₂ ≤ E₁ ⊔ E₂) (m₂ ⟨x, hx⟩).1, (m₂ ⟨x, hx⟩).2⟩⟩

private theorem oe_res {l : ℕ} [Fact l.Prime] {c c₁ : Coef l} (hle : c.O ≤ c₁.O) :
    ∃ f : ResidueField c.O →+* ResidueField c₁.O,
      ∀ (a : c.O) (b : c₁.O), a.1 = b.1 → f (residue c.O a) = residue c₁.O b := by
  let i : c.O →+* c₁.O := (Subalgebra.inclusion hle).toRingHom
  have hi : i.IsIntegral := by
    have e : i.comp (algebraMap ℤ_[l] c.O) = algebraMap ℤ_[l] c₁.O := (Subalgebra.inclusion hle).comp_algebraMap
    refine RingHom.IsIntegral.tower_top (algebraMap ℤ_[l] c.O) i ?_
    rw [e]
    exact fun x => Algebra.IsIntegral.isIntegral x
  haveI : IsLocalHom i := hi.isLocalHom (Subalgebra.inclusion_injective hle)
  exact ⟨ResidueField.map i, fun a b h => by
    rw [ResidueField.map_residue]
    exact congrArg _ (Subtype.ext h)⟩

end UpperTheory.V.J
end

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Alg
open UpperTheory.V.W UpperTheory.V.Pr UpperTheory.V.J
open UpperTheory UpperTheory.Gal UpperTheory.Gal.projectedFormsSystemPart
namespace UpperTheory.Gal.projectedFormsSystemPart
theorem _root_.solution (hG : GlobalTheory.Published.GlobalArtinReciprocity) (h1 : W.LocCFTAll) (h2 : _root_.UpperTheory.V.W.ModUAlt) (hN : _root_.UpperTheory.V.J.ModNAlt) (h3 : W.LevEx)
    (h4 : W.LamEx) (h5 : W.ProModularRingExists) (s3 : _root_.UpperTheory.V.Z.Sym.UnitaryThreeAutomorphyDense) (s2 : _root_.UpperTheory.V.Sd.Seed2Alt) (tw : Sd.Twist) (cy : Sd.AlgCyc) (re : Sd.AlgRes)
    (hT : TanA) (hC : _root_.UpperTheory.V.Th.DenseThresholdMainCase) : UpperTheory.V.Z.J.LinkedUnlE :=
  _root_.UpperTheory.Gal.projectedFormsSystemPart.UnitaryRankTwoFlagsAlt (_root_.UpperTheory.Gal.projectedFormsSystemPart.openEx2E_alt hG h1 h2 hN h3 h4 h5 s3 s2 tw cy re) xiEx xiTI (xiArith hG) hT (_root_.UpperTheory.Gal.projectedFormsSystemPart.red2_alt hG hC) _root_.UpperTheory.V.J.unramified_algebraic_weights endJ
    fun l _ => GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex l
end UpperTheory.Gal.projectedFormsSystemPart
