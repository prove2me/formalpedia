-- Prove2me | solution 1 for GlobalTheory.UniLevelIndex.coprime_prod_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:36:30.209423+00:00
-- url     : https://prove2.me/submissions/86c606e0-5bc9-4601-9629-a9ac644dbef4

import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
noncomputable section
open GlobalTheory GlobalTheory.UniLevelIndex
open IsDedekindDomain.HeightOneSpectrum
theorem solution {q p : ℕ} (n : ℕ) (hp : p.Prime) (hpq : p ∣ q) (hq : 0 < q) :
    Nat.Coprime (∏ i : Fin n, (q ^ (n - i) - 1)) p := by
  refine Nat.Coprime.prod_left fun i _ => ?_
  have hm : n - (i : ℕ) ≠ 0 := by have := i.2; omega
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  have h2 : p ∣ q ^ (n - i) := dvd_pow hpq hm
  have h1 : 1 ≤ q ^ (n - i) := Nat.one_le_pow _ _ hq
  have h3 := Nat.dvd_sub h2 hd
  rw [Nat.sub_sub_self h1] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
