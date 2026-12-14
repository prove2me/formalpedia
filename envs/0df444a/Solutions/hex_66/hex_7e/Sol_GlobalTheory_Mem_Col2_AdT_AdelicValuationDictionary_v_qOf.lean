-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.AdelicValuationDictionary.v_qOf
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:16:42.234462+00:00
-- url     : https://prove2.me/submissions/3f10e4b5-3471-4a85-9cab-452e5e2b7949

import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.AdelicValuationDictionary

theorem solution {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (hp : (qOf P).Prime)
    (h2 : ((qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) :
    Valued.v ((qOf P : ℕ) : P.adicCompletion E) = WithZero.exp (-1 : ℤ) := by
  have hmem : ((qOf P : ℕ) : 𝓞 E) ∈ P.asIdeal := Ideal.absNorm_mem P.asIdeal
  have hcast : ((qOf P : ℕ) : P.adicCompletion E) =
      algebraMap (𝓞 E) (P.adicCompletion E) ((qOf P : ℕ) : 𝓞 E) := by
    rw [map_natCast]
  have hv : Valued.v (algebraMap (𝓞 E) (P.adicCompletion E) ((qOf P : ℕ) : 𝓞 E)) =
      P.valuation E (algebraMap (𝓞 E) E ((qOf P : ℕ) : 𝓞 E)) :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation P _
  rw [hcast, hv, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have h1 : P.intValuation ((qOf P : ℕ) : 𝓞 E) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
    (P.intValuation_le_pow_iff_mem _ 1).2 (by rwa [pow_one])
  have h2' : ¬ P.intValuation ((qOf P : ℕ) : 𝓞 E) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
    fun h => h2 ((P.intValuation_le_pow_iff_mem _ 2).1 h)
  have hr0 : ((qOf P : ℕ) : 𝓞 E) ≠ 0 := by
    intro h0
    apply h2
    rw [h0]
    exact Ideal.zero_mem _
  have hne : P.intValuation ((qOf P : ℕ) : 𝓞 E) ≠ 0 := P.intValuation_ne_zero _ hr0
  rw [← WithZero.exp_log hne] at h1 h2' ⊢
  rw [WithZero.exp_le_exp] at h1 h2'
  rw [WithZero.exp_inj]
  push_cast at h1 h2'
  omega
