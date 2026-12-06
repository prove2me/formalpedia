-- Prove2me | solution 1 for GlobalTheory.SplitLinear.splitLinearModelConj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:29:21.185159+00:00
-- url     : https://prove2.me/submissions/be7c9a1f-1011-4f19-a8a5-bcba89a407f1

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Theorems.hex_d2.hex_e6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitLinearModelNorm_absFin_pos
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_e3.hex_19.Thm_GlobalTheory_SplitDetCharacter_char_eq_of_mul_conj
import Theorems.hex_98.hex_ec.Thm_GlobalTheory_SplitLinear_absFin_of_mul_conj
import Theorems.hex_02.hex_e6.Thm_GlobalTheory_SplitLinear_det_conj
import Theorems.hex_26.hex_4a.Thm_GlobalTheory_SplitLinear_law_orth
import Theorems.hex_b9.hex_23.Thm_GlobalTheory_SplitLinear_subst_eq
import Theorems.hex_c5.hex_b7.Thm_GlobalTheory_SplitOnto_cA_cA
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove GlobalTheory.VecInv
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {D : D7} {S T : HSp D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {a : AE D} {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
variable {χS χT : (AE D)ˣ →* Circle}
variable {ψ : AddChar (AF D.host.F) ℂ} {f₀ : WO S T → ℂ}
theorem solution : ∀ D : D7, SplitLinearModelConj D := by
  intro D ψ S T χS χT om hW ΛS ΛT hS hT P e he f₀ hf hv c hc Tm hTm g h hg hh x y hx hy Φ hΦ
  have ho := (GlobalTheory.PlaceModelSum.isOrthSum_of_isIdemSum he).conj
  have sc : ∀ (V : HSp D) (k : GA D V), SuppAt e V k → SuppAt (cA D e) V k := fun V k hk i j => by
    rw [GlobalTheory.SplitOnto.cA_cA, add_comm]; exact hk i j
  have dx := det_conj ho.idem hx
  have dy := det_conj ho.idem hy
  rw [law_orth hW hS hT ho (by rw [GlobalTheory.SplitOnto.cA_cA, mul_comm, he.2]) hf hv hc hTm (sc S g hg) (sc T h hh)
    (isDetAt_detAt _ ho.idem S g) (isDetAt_detAt _ ho.idem T h) Φ hΦ, ← map_smul]
  have e1 : fac S T χS χT (detAt _ ho.idem S g) (detAt _ ho.idem T h) =
      (splitFacO χS χT x y : ℂ) * ((modFac S T x y)⁻¹ : ℝ) := by
    rw [fac, splitFacO, splitFacO, GlobalTheory.SplitDetCharacter.char_eq_of_mul_conj hW.resT _ _ dx,
      GlobalTheory.SplitDetCharacter.char_eq_of_mul_conj hW.resS _ _ dy, modFac, modFac, absFin_of_mul_conj dx,
      absFin_of_mul_conj dy, Real.inv_rpow (absFin_pos D x).le, Real.inv_rpow (absFin_pos D y).le, mul_inv]
  rw [e1]
  simp only [subst_eq]
  rfl
