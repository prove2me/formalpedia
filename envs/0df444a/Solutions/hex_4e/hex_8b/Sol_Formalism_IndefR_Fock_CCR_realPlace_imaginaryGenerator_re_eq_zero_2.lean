-- Prove2me | solution 2 for Formalism.IndefR.Fock.CCR.realPlace_imaginaryGenerator_re_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:35:19.868324+00:00
-- url     : https://prove2.me/submissions/ff3c1985-b1cb-499d-ae3a-8981b082e09f

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.CCR
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem star_sqd_aux (D : D7) : star D.host.sqrtMinusD = -D.host.sqrtMinusD := by
  haveI : NumberField.IsCMField D.host.E := D.host.isCMField_hostE
  apply D.host.φ₀.injective
  have h := D.host.φ₀_mem
  simp only [Formalism.HC.HostRaw.cmType, Set.mem_setOf_eq] at h
  rw [map_neg]
  show D.host.φ₀ (NumberField.IsCMField.complexConj D.host.E D.host.sqrtMinusD) = -(D.host.φ₀ D.host.sqrtMinusD)
  rw [NumberField.IsCMField.complexEmbedding_complexConj]
  have h' : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := h
  rw [h']
  simp [Complex.conj_ofReal]

theorem star_xi0_aux (D : D7) : star D.host.xi0 = -D.host.xi0 := by
  simp only [Formalism.BasicNotions.Host.xi0, star_neg, star_div₀, star_one, star_mul', star_natCast, star_sqd_aux]
  rw [mul_neg, div_neg]

theorem solution (D : D7) (τ : D.what₂.Tau) : (tauE D τ D.host.xi0).re = 0 := by
  have : NumberField.IsCMField D.host.E := D.host.isCMField_hostE
  have hτ : ∀ e : D.host.E, tauE D τ (star e) = starRingEnd ℂ (tauE D τ e) := by
    intro e; exact NumberField.IsCMField.complexEmbedding_complexConj D.host.E (tauE D τ) e
  have h1 : starRingEnd ℂ (tauE D τ D.host.xi0) = -tauE D τ D.host.xi0 := by
    rw [← hτ, star_xi0_aux, map_neg]
  have h2 := congrArg Complex.re h1
  simp only [Complex.conj_re, Complex.neg_re] at h2
  linarith

