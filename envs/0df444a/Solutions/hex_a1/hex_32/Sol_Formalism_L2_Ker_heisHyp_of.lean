-- Prove2me | solution 1 for Formalism.L2.Ker.heisHyp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:32:19.099573+00:00
-- url     : https://prove2.me/submissions/de3c206b-63b4-41b3-8cab-87c72b635031

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_f7.hex_2d.Thm_Formalism_L2_Ker_hh_tw_of
import Theorems.hex_89.hex_99.Thm_Formalism_L2_Ker_hh_of_tw
import Theorems.hex_bb.hex_f8.Thm_Formalism_L2_Ker_hh_tw_lattice
import Theorems.hex_81.hex_db.Thm_Formalism_L2_Ker_hh_perO_fg
import Theorems.hex_de.hex_4e.Thm_Formalism_L2_Ker_hh_cover
import Theorems.hex_58.hex_c6.Thm_Formalism_L2_Ker_expS_cases
import Theorems.hex_96.hex_6b.Thm_Formalism_L2_Ker_exponent_set_conjugate
import Theorems.hex_3e.hex_98.Thm_Formalism_L2_Ker_fg_of_scale
import Theorems.hex_4f.hex_53.Thm_Formalism_L2_Ker_half_periods_of_lattice
import Theorems.hex_f0.hex_f6.Thm_Formalism_L2_Ker_relIndex_ne_zero_of_cover
import Theorems.hex_c5.hex_37.Thm_Formalism_L2_Ker_twist_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
namespace Formalism.L2.Ker
theorem _root_.solution {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (h : A.LaHyp a b Sall) :
    A.HeisHyp a b Sall := by
  obtain ⟨hδ, hne, hSS, hAA, hFG, hall⟩ := h
  refine ⟨hδ, hne, hSS, hAA, fun N N' hN hN' => ⟨(hall N N' hN hN').1, fun c hc => ?_⟩⟩
  have := hne
  have hc0 : (c : 𝓞 X.E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have he1 : ∀ Q, expS Sall Q = 1 ∨ expS Sall Q = 0 ∨ expS Sall Q = -1 := expS_cases Sall
  have he2 : ∀ Q, (fun Q => -expS Sall Q) Q = 1 ∨ (fun Q => -expS Sall Q) Q = 0 ∨ (fun Q => -expS Sall Q) Q = -1 := by
    intro Q
    have := he1 Q
    show -expS Sall Q = 1 ∨ -expS Sall Q = 0 ∨ -expS Sall Q = -1
    omega
  have hconj1 : ∀ Q, expS Sall (conjPrime₂ Q) = -expS Sall Q := exponent_set_conjugate X.E Sall hSS
  have hconj2 : ∀ Q, (fun Q => -expS Sall Q) (conjPrime₂ Q) = -(fun Q => -expS Sall Q) Q := by
    intro Q
    show -expS Sall (conjPrime₂ Q) = - -expS Sall Q
    rw [hconj1 Q]
  have sdB : IsSdLat (twist₂ N' c (expS Sall)) :=
    ⟨hh_tw_lattice N' hN'.1 hc _ he1, twist_selfDual X.E b N' c _ hN'.1.fg hc hconj1 hN'.2⟩
  have sdA : IsSdLat (twist₂ N' c fun Q => -expS Sall Q) :=
    ⟨hh_tw_lattice N' hN'.1 hc _ he2, twist_selfDual X.E b N' c _ hN'.1.fg hc hconj2 hN'.2⟩
  have hS := half_periods_of_lattice X.E X.Tau a b (X.embC A.σ₀) A.δ A.d A.sc A.AA Sall N N' c hδ hc hSS hN.1.fg (hall N N' hN hN').2
    (hall N _ hN sdB).2 (hall N _ hN sdA).2
  have hP := hh_perO_fg A.AA hFG N N' hN.1 hN'.1
  have hBfg : (halfBO Sall (perO A.AA N N') c).FG := fg_of_scale _ _ hP (c : 𝓞 X.E) hc0 fun x hx => hh_of_tw _ hc _ he1 hx
  have hAfg : (halfAO Sall (perO A.AA N N') c).FG := fg_of_scale _ _ hP (c : 𝓞 X.E) hc0 fun x hx => hh_of_tw _ hc _ he2 hx
  refine ⟨hS, ?_, ?_, ?_⟩
  · obtain ⟨R, hR, hcov⟩ := hh_cover (X.embC A.σ₀) A.δ (halfBO Sall (perO A.AA N N') c) (perO A.AA N N') hP _ hc0
      (fun x hx => hh_tw_of _ hc _ he1 hx)
    exact relIndex_ne_zero_of_cover _ _ R hR fun x hx => hcov x hx.1
  · obtain ⟨R, hR, hcov⟩ := hh_cover (X.embC A.σ₀) A.δ (perO A.AA N N') (halfBO Sall (perO A.AA N N') c) hBfg _ hc0
      (fun x hx => hh_of_tw _ hc _ he1 hx)
    exact relIndex_ne_zero_of_cover _ _ R hR hcov
  · obtain ⟨R, hR, hcov⟩ := hh_cover (X.embC A.σ₀) A.δ (perO A.AA N N') (halfAO Sall (perO A.AA N N') c) hAfg _ hc0
      (fun x hx => hh_of_tw _ hc _ he2 hx)
    exact relIndex_ne_zero_of_cover _ _ R hR hcov
end Formalism.L2.Ker
