-- Prove2me | solution 1 for GlobalTheory.PhiTLat.mem_localization_lattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:22:40.077218+00:00
-- url     : https://prove2.me/submissions/386ff07d-79c7-4dbb-ba7d-4ac859c0c527

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_da.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEqStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEqStatement
import Definitions.hex_90.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFullStatement
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsSameBadComponentsSameLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
open Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhiTLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Fields} (s : Seam D X) {n : ℕ}

theorem solution (P : HeightOneSpectrum (𝓞 X.E)) (N : Submodule (𝓞 X.E) (Sp X.E n)) (x : Sp X.E n) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N ↔ (fun i => s.iE (x i)) ∈ Formalism.HermitianLatticesTheory.localization₂ (seamP s P).asIdeal (s.lat N) := by
  have hsmul : ∀ (r : 𝓞 X.E) (y : Sp X.E n),
      (fun i => s.iE ((r • y) i)) = RingOfIntegers.mapRingEquiv s.iE r • (fun i => s.iE (y i)) := by
    intro r y
    funext i
    simp only [Pi.smul_apply]
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl
  have hlat : ∀ z, z ∈ s.lat N ↔ ∃ y ∈ N, (fun i => s.iE (y i)) = z := by
    intro z
    constructor
    · intro hz
      unfold Formalism.L2.Ker.Seam.lat at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨y, hy, rfl⟩
      | zero => exact ⟨0, N.zero_mem, by funext i; simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨ya, hya, rfl⟩ := ha
        obtain ⟨yb, hyb, rfl⟩ := hb
        exact ⟨ya + yb, N.add_mem hya hyb, by funext i; simp⟩
      | smul r a _ ha =>
        obtain ⟨ya, hya, rfl⟩ := ha
        refine ⟨(RingOfIntegers.mapRingEquiv s.iE).symm r • ya, N.smul_mem _ hya, ?_⟩
        rw [hsmul, RingEquiv.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hprime : ∀ t : 𝓞 D.host.E, t ∈ (seamP s P).asIdeal.primeCompl ↔
      (RingOfIntegers.mapRingEquiv s.iE).symm t ∈ P.asIdeal.primeCompl := by
    intro t
    simp only [Ideal.mem_primeCompl_iff, GlobalTheory.TwU.seamP, HeightOneSpectrum.equivOfRingEquiv_apply]
    rfl
  constructor
  · rintro ⟨r, hr, hrx⟩
    refine ⟨RingOfIntegers.mapRingEquiv s.iE r, ?_, ?_⟩
    · rw [hprime, RingEquiv.symm_apply_apply]
      exact hr
    · rw [← hsmul, hlat]
      exact ⟨_, hrx, rfl⟩
  · rintro ⟨t, ht, htx⟩
    rw [hlat] at htx
    obtain ⟨y, hy, hyx⟩ := htx
    refine ⟨(RingOfIntegers.mapRingEquiv s.iE).symm t, (hprime t).1 ht, ?_⟩
    have h1 : (fun i => s.iE (((RingOfIntegers.mapRingEquiv s.iE).symm t • x) i)) =
        (fun i => s.iE (y i)) := by
      rw [hsmul, RingEquiv.apply_symm_apply, hyx]
    have hinj : (RingOfIntegers.mapRingEquiv s.iE).symm t • x = y := by
      funext i
      exact s.iE.injective (congrFun h1 i)
    rw [hinj]
    exact hy
