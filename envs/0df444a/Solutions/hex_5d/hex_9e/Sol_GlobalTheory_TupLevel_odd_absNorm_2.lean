-- Prove2me | solution 2 for GlobalTheory.TupLevel.odd_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:26:31.32584+00:00
-- url     : https://prove2.me/submissions/23f3cb37-1d1d-4d26-aa5c-a9e5b2d2d93f

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypothesesProof
import Definitions.hex_10.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleLevelPosOddBadPrimesPrimeToLevel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TupLevel
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (h : (2 : 𝓞 E) ∉ P.asIdeal) :
    Odd (Ideal.absNorm P.asIdeal) := by
  classical
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  apply h
  haveI hmax : P.asIdeal.IsMaximal := P.isMaximal
  letI : Field (𝓞 E ⧸ P.asIdeal) := Ideal.Quotient.field _
  have hne : P.asIdeal ≠ ⊥ := P.ne_bot
  haveI : Finite (𝓞 E ⧸ P.asIdeal) := by
    first
    | infer_instance
    | exact Ideal.finiteQuotientOfFreeOfNeBot _ hne
  letI := Fintype.ofFinite (𝓞 E ⧸ P.asIdeal)
  obtain ⟨p, hchar⟩ := CharP.exists (𝓞 E ⧸ P.asIdeal)
  haveI := hchar
  have hp : p.Prime := CharP.char_is_prime (𝓞 E ⧸ P.asIdeal) p
  obtain ⟨n, -, hcard⟩ := FiniteField.card (𝓞 E ⧸ P.asIdeal) p
  have hN : Ideal.absNorm P.asIdeal = p ^ (n : ℕ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
  rw [hN, Nat.even_pow] at hodd
  have hp2 : p = 2 := (hp.even_iff).1 hodd.1
  subst hp2
  have h2 : ((2 : ℕ) : 𝓞 E ⧸ P.asIdeal) = 0 := CharP.cast_eq_zero _ 2
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  rw [show (2 : 𝓞 E) = ((2 : ℕ) : 𝓞 E) by norm_num, map_natCast]
  exact h2
