-- Prove2me | solution 1 for GlobalTheory.StringDecomp.cont_listRep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:30.597656+00:00
-- url     : https://prove2.me/submissions/79d08ef1-75c7-4f23-9677-3de074b2767b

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

private theorem continuousString [TopologicalSpace Γ] [TopologicalSpace K] [IsTopologicalRing K] {a : ℕ}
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

theorem solution [TopologicalSpace Γ] [TopologicalSpace K] [IsTopologicalRing K] {CG : ℕ → Type}
    (Rp : ∀ p : Part CG, Γ →* GL (Fin p.a) K) (e : Γ →* Kˣ) (he : Continuous fun g => ((e g : Kˣ) : K)) :
    ∀ L : List (Part CG), (∀ p ∈ L, Continuous fun g => ((Rp p g : GL _ K) : Matrix (Fin p.a) (Fin p.a) K)) →
      Continuous fun g => ((listRep Rp e L g : GL _ K) : Matrix (Fin (rkL L)) (Fin (rkL L)) K) := by
  intro L
  induction L with
  | nil =>
    intro _
    show Continuous fun g => (((1 : Γ →* GL (Fin 0) K) g : GL _ K) : Matrix (Fin 0) (Fin 0) K)
    simp only [MonoidHom.one_apply, Units.val_one]
    exact continuous_const
  | cons p L ih =>
    intro h
    show Continuous fun g => ((sumRep (strRep (Rp p) e p.d) (listRep Rp e L) g : GL _ K) :
      Matrix (Fin (p.a * p.d + rkL L)) (Fin (p.a * p.d + rkL L)) K)
    exact GlobalTheory.BCGal.cont_sumRep _ _ (continuousString _ e (h p List.mem_cons_self) he p.d)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
