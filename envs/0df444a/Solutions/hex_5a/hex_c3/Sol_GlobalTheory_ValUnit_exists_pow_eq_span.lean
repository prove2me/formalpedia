-- Prove2me | solution 1 for GlobalTheory.ValUnit.exists_pow_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:32:03.912146+00:00
-- url     : https://prove2.me/submissions/da60eca8-044d-4e05-bf30-faa5b1f6f87f

import Mathlib
import Definitions.hex_99.hex_3e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CentralInvolutionRing
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_39.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRamifiedPlacesHeckeCharacter
import Definitions.hex_ee.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowEqSpan
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem portHelperf603adf7bc0b {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) :
    ∃ h : ℕ, 0 < h ∧ (v.asIdeal ^ h).IsPrincipal := by
  have hv0 : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 L)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  refine ⟨orderOf (ClassGroup.mk0 ⟨v.asIdeal, hv0⟩), orderOf_pos _, ?_⟩
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem hv0 _)]
  have h1 := pow_orderOf_eq_one (ClassGroup.mk0 ⟨v.asIdeal, hv0⟩)
  rwa [← map_pow, SubmonoidClass.mk_pow] at h1
end GlobalTheory.ValUnit
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host

theorem solution {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) :
    ∃ (h : ℕ) (a : 𝓞 L), 0 < h ∧ a ≠ 0 ∧ v.asIdeal ^ h = Ideal.span {a} := by
  obtain ⟨h, hh, hp⟩ := GlobalTheory.ValUnit.portHelperf603adf7bc0b v
  obtain ⟨a, ha⟩ := hp.principal
  have hne : v.asIdeal ^ h ≠ ⊥ :=
    nonZeroDivisors.ne_zero (pow_mem (mem_nonZeroDivisors_of_ne_zero v.ne_bot) h)
  refine ⟨h, a, hh, ?_, ha⟩
  rintro rfl
  exact hne (by rw [ha]; exact Ideal.span_singleton_eq_bot.2 rfl)
