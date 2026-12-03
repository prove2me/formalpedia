-- Prove2me | solution 1 for GlobalTheory.Ker.SignVac.char_sympl_hatA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:03:01.260785+00:00
-- url     : https://prove2.me/submissions/49f132bc-1173-404a-aebd-cfed2c48ca5b

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompactStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwoStatement
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Theorems.hex_f6.hex_9e.Thm_GlobalTheory_Ker_SignVac_hatA_induction
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_Ker_SignVac_finW_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_41.hex_c5.Thm_GlobalTheory_IntDense_addChar_eq_one_of_integral
import Theorems.hex_da.hex_1a.Thm_GlobalTheory_LatVac_hRat_smul
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_LatVac_mul_mem_intAf
import Theorems.hex_37.hex_8f.Thm_GlobalTheory_LatVac_symplO_finTens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.SignVac
open GlobalTheory.LatVac GlobalTheory.SplitScalar
variable {D : D7} {S T : HSp D}
variable {A : AddSubgroup (Matrix (Fin S.rank) (Fin T.rank) D.host.E)}
namespace GlobalTheory.Ker.SignVac
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : Continuous ψ)
    (hA : ∀ o : 𝓞 D.host.E, ∀ y ∈ A, (o : D.host.E) • y ∈ A)
    (h : ∀ y ∈ A, ∀ y' ∈ A, ψ (symplO S T (finW S T y) (finW S T y')) = 1) {u u' : WO S T}
    (hu : u ∈ hatA S T A) (hu' : u' ∈ hatA S T A) : ψ (symplO S T u u') = 1 := by
  change symplHom S T u u' ∈ kerChar ψ
  refine hatA_induction (p := fun u => symplHom S T u u' ∈ kerChar ψ) ?_ ?_ ?_ ?_ hu
  · intro α hα M hM
    refine hatA_induction (p := fun u' => symplHom S T (finTens α Mᵀ) u' ∈ kerChar ψ) ?_ ?_ ?_ ?_ hu'
    · intro β hβ N hN
      change ψ (symplO S T _ _) = 1
      rw [symplO_finTens]
      refine GlobalTheory.IntDense.addChar_eq_one_of_integral D.host.F ψ hψ _ (fun a => ?_) _ (mul_mem_intAf hα hβ)
      have h1 := h _ (hA (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) M hM) N hN
      rw [finW_eq, finW_eq, symplO_finTens, Matrix.transpose_smul, hRat_smul, one_mul, one_mul] at h1
      rw [← h1, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_left_comm]
      rfl
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy
    · intro x hx; rw [map_neg]; exact neg_mem hx
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  · intro x hx; rw [map_neg]; exact neg_mem hx
end GlobalTheory.Ker.SignVac
