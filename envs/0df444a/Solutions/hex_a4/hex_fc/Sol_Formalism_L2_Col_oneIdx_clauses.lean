-- Prove2me | solution 1 for Formalism.L2.Col.oneIdx_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:28:41.762735+00:00
-- url     : https://prove2.me/submissions/ebe7ad36-fe09-48cb-9d65-600630a06416

import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
variable {Ch sel mu cst Λ}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (h : OneCosetSym Ch sel mu cst Λ m2) (hn : NonVanSym Ch sel mu cst m2) :
    (∀ i, i < m2 → ∀ (b : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β (i + 1)) (P : rowSG Pr sel mu),
      ∃ al : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β i,
        FiniteSumNonzeroLargeDepth Ch sel mu cst i P ((oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).h i al P) ((oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).h (i + 1) b P)) ∧
    (∀ i, i < m2 → ∀ b b' : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β (i + 1), b = b') ∧
    (∀ i, i < m2 → ∀ hh : rowSG Pr sel mu → AutY X R (i + 1),
      (∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → hh P ∈ stabL X.E _ (lamYat (Pr := Pr) (i + 1) P.1)) →
      (∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → (∀ x ∈ lamYat (Pr := Pr) (R := R) (i + 1) P.1, (hh P)⁻¹ x ∈ lamYat (Pr := Pr) (R := R) (i + 1) P.1 ∧ ((qOf P.1 : X.E) ^ (i + 1)) • (hh P) x ∈ lamYat (Pr := Pr) (R := R) (i + 1) P.1)) →
      (∀ P, ∃ al : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β i, FiniteSumNonzeroLargeDepth Ch sel mu cst i P ((oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).h i al P) (hh P)) →
      ∃ b : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β (i + 1),
        ∀ P, SameDC (Pr := Pr) cst.sharp (i + 1) P.1 ((oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).h (i + 1) b P) (hh P)) := by
  refine ⟨fun i hi b P => ⟨(⟨(), by omega⟩ : {_u : Unit // i ≤ m2 + 1}), hn i hi P⟩,
    fun i _ b b' => by cases b; cases b'; rfl,
    fun i hi hh hstab _ hE => ⟨(⟨(), by omega⟩ : {_u : Unit // i + 1 ≤ m2 + 1}), h.surj i hi hh hstab fun P => ?_⟩⟩
  obtain ⟨_, hP⟩ := hE P
  exact hP
end Formalism.L2.Col
