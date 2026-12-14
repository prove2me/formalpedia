-- Prove2me | solution 1 for P2M_GlobalTheory_PhiTLat_localization_eq_of_semilocalization_eq__68a7a908d9fd
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:07:06.246696+00:00
-- url     : https://prove2.me/submissions/264ad1de-913e-44d6-9631-bf67b40b2068

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_da.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEqStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEqStatement
import Definitions.hex_90.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFullStatement
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsSameBadComponentsSameLocalization
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc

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

theorem solution {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E)) {n : ℕ}
    {Λ Λ₁ : Submodule (𝓞 E) (Fin n → E)} (h : Formalism.HermitianLatticesTheory.loc (K := E) Q.asIdeal Λ = Formalism.HermitianLatticesTheory.loc (K := E) Q.asIdeal Λ₁) :
    Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ = Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ₁ := by
  have hsub : Formalism.HermitianLatticesTheory.hcompl (K := E) Q.asIdeal ≤ Q.asIdeal.primeCompl := by
    unfold Formalism.HermitianLatticesTheory.hcompl
    rw [Submonoid.closure_le]
    intro s hs
    exact hs.1
  have hL : ∀ L : Submodule (𝓞 E) (Fin n → E),
      L ≤ Formalism.HermitianLatticesTheory.loc (K := E) Q.asIdeal L := by
    intro L x hx
    exact ⟨1, Submonoid.one_mem _, by rwa [one_smul]⟩
  have hR : ∀ L : Submodule (𝓞 E) (Fin n → E),
      Formalism.HermitianLatticesTheory.loc (K := E) Q.asIdeal L ≤
        Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal L := by
    intro L x hx
    obtain ⟨s, hs, hsx⟩ := hx
    exact ⟨s, hsub hs, hsx⟩
  have key : ∀ L N : Submodule (𝓞 E) (Fin n → E),
      L ≤ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal N →
        Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal L ≤
          Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal N := by
    intro L N hLN x hx
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, htx⟩ := hLN hsx
    exact ⟨t * s, Q.asIdeal.primeCompl.mul_mem ht hs, by rwa [mul_smul]⟩
  apply le_antisymm
  · apply key
    exact (hL Λ).trans (h ▸ hR Λ₁)
  · apply key
    exact (hL Λ₁).trans (h.symm ▸ hR Λ)
