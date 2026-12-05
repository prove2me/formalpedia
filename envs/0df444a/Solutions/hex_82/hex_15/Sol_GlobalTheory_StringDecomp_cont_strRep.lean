-- Prove2me | solution 1 for GlobalTheory.StringDecomp.cont_strRep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:33.188821+00:00
-- url     : https://prove2.me/submissions/b4a05df1-490e-4462-a691-a317b1c5c134

import Mathlib
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_01.hex_88.Thm_P2M_GlobalTheory_StringDecomp_twGL_val__ae98591641f9
import Theorems.hex_9d.hex_47.Thm_GlobalTheory_BCGal_cont_sumRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {Γ : Type} [Group Γ] {K : Type} [Field K]

theorem solution [TopologicalSpace Γ] [TopologicalSpace K] [IsTopologicalRing K] {a : ℕ}
    (ρ : Γ →* GL (Fin a) K) (e : Γ →* Kˣ)
    (hρ : Continuous fun g => ((ρ g : GL _ K) : Matrix (Fin a) (Fin a) K))
    (he : Continuous fun g => ((e g : Kˣ) : K)) :
    ∀ d, Continuous fun g => ((strRep ρ e d g : GL _ K) : Matrix (Fin (a * d)) (Fin (a * d)) K) := by
  intro d
  induction d with
  | zero =>
    show Continuous fun g => (((1 : Γ →* GL (Fin (a * 0)) K) g : GL _ K) : Matrix (Fin (a * 0)) (Fin (a * 0)) K)
    simp only [MonoidHom.one_apply, Units.val_one]
    exact continuous_const
  | succ d ih =>
    show Continuous fun g => ((sumRep (strRep ρ e d) (twGL ρ (e ^ d)) g : GL _ K) :
      Matrix (Fin (a * d + a)) (Fin (a * d + a)) K)
    refine GlobalTheory.BCGal.cont_sumRep _ _ ih ?_
    simp only [GlobalTheory.StringDecomp.twGL_val', MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    exact (he.pow d).smul hρ
