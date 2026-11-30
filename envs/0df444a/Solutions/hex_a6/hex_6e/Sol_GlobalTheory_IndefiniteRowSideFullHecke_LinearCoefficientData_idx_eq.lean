-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LinearCoefficientData.idx_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:01:01.947072+00:00
-- url     : https://prove2.me/submissions/555adf45-9150-4199-8fdc-0effbff37dad

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.L2.DIV
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LinearCoefficientData
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.LinearCoefficientData
theorem _root_.solution {Pg : Finset (Pl D.host.E)} (h : IsRecPlaces D Pg) (PP : ↥Pg) (kv : Σ k : Fin 2, D.nd.PlG k)
    (e : D.naut.plGw kv.1 kv.2 = PP.1) : idx h PP = kv := by
  have h1 := idx_mem h PP
  have h2 : ((D.host.g kv.1 : ℕ) : 𝓞 D.host.E) ∈ PP.1.asIdeal := by
    have := D.naut.plGw_over kv.1 kv.2
    rw [e] at this
    exact this
  have h3 := idx_spec h PP
  generalize idx h PP = a at h1 h3
  obtain ⟨k, v⟩ := a
  obtain ⟨k', v'⟩ := kv
  have hk : k = k' := by
    by_contra hne
    have hg : D.host.g k ≠ D.host.g k' := by
      have := D.host.g_ne
      fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hne | exact this | exact this.symm
    have hc : IsCoprime ((D.host.g k : ℕ) : 𝓞 D.host.E) ((D.host.g k' : ℕ) : 𝓞 D.host.E) :=
      Nat.Coprime.cast ((Nat.coprime_primes (D.host.g_prime k) (D.host.g_prime k')).2 hg)
    obtain ⟨a, b, hab⟩ := hc
    refine PP.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  subst hk
  have hv : v = v' := D.naut.plGw_inj k (h3.trans e.symm)
  rw [hv]
end GlobalTheory.IndefiniteRowSideFullHecke.LinearCoefficientData
