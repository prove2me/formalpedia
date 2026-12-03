-- Prove2me | solution 1 for Formalism.L2.Col.piT_notMem_vGs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:45.237434+00:00
-- url     : https://prove2.me/submissions/66d1f8b1-7a43-4149-b300-296a30a9792b

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_de.hex_cd.Thm_Formalism_L2_Col_exists_g_mem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Fin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Fin
section Orbits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Orbits
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
section Moves2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Moves2
section Up
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Up
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Til
section LLsh
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end LLsh
section Equivariance
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Equivariance
section Adjoint
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Adjoint
section UpIndex
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end UpIndex
section TilL
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end TilL
section AtBase
variable {X : Fields} {Pr : Primes X}
private theorem natCast_coprime_lemma_7 {R : Type} [CommRing R] {I : Ideal R} (hI : I ≠ ⊤) {a b : ℕ}
    (hab : Nat.Coprime a b) (ha : (a : R) ∈ I) (hb : (b : R) ∈ I) : False := by
  apply hI
  rw [Ideal.eq_top_iff_one]
  have h1 : (((Nat.gcd a b : ℕ) : ℤ) : R) ∈ I := by
    rw [Nat.gcd_eq_gcd_ab]
    push_cast
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
  rwa [Nat.Coprime.gcd_eq_one hab, Nat.cast_one, Int.cast_one] at h1
end AtBase
section TilEquiv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end TilEquiv
section Index
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Index
section Misc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Misc
section AtBase2
variable {X : Fields} {Pr : Primes X}
end AtBase2
section Bridge
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Bridge
section TilClasses
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end TilClasses
section AtBase3
variable {X : Fields} {Pr : Primes X}
end AtBase3
section DnNonempty
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end DnNonempty
end Formalism.L2.Col
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (w : Pr.vGs) : Pr.piT u ∉ w.1.asIdeal := by
  intro h
  obtain ⟨i, hi⟩ := exists_g_mem hPr w
  have hT : (Pr.T u : 𝓞 X.E) ∈ w.1.asIdeal := by
    rw [← hPr.piT_norm u]
    exact Ideal.mul_mem_right _ _ h
  exact natCast_coprime_lemma_7 w.1.isPrime.ne_top
    ((Nat.coprime_primes (hPr.T_prime u) (hPr.g_prime i)).mpr (hPr.T_ne_g u i)) hT hi
end Formalism.L2.Col
