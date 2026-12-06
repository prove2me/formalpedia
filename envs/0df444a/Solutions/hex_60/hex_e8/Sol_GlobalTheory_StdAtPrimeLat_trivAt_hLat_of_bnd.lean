-- Prove2me | solution 1 for GlobalTheory.StdAtPrimeLat.trivAt_hLat_of_bnd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:24:40.136648+00:00
-- url     : https://prove2.me/submissions/c6bbe8a8-2dce-4277-92b1-e9653a1e62f2

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_3d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGood
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentComponentsConjValuationStatement
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BndMul
import Definitions.hex_8b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedEntriesIntegral
import Theorems.hex_bf.hex_e9.Thm_GlobalTheory_ClassScalarValue_mem_hLat
import Theorems.hex_ab.hex_62.Thm_GlobalTheory_StdAtPrimeLat_val_smul_mulVec_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.StdAtPrime
open GlobalTheory.StdAtPrimeLat
theorem solution : ∀ (D : D7) (ι : (Af D.host.F ⊗[D.host.F] D.host.E) ≃+* FiniteAdeleRing (𝓞 D.host.E) D.host.E), (∀ x : D.host.E, ι ((1 : Af D.host.F) ⊗ₜ[D.host.F] x) = algebraMap D.host.E _ x) → (∀ y, y ∈ intAE D ↔ ∀ P : HeightOneSpectrum (𝓞 D.host.E), Valued.v (ι y P) ≤ 1) → ∀ (V : HSp D), Bridge.hLat V 1 = Formalism.L2.Pj.stdLat D.host.E V.rank → ∀ (p : ℕ) (g : Bridge.Gf V), Bnd p (Matrix.GeneralLinearGroup.map ι.toRingHom g.1).1 → Bnd p (Matrix.GeneralLinearGroup.map ι.toRingHom g.1)⁻¹.1 → (⟨Bridge.hLat V g⟩ : GenLat D.host.E V.rank).TrivAt p := by
  intro D ι h1 h2 V hL p g hA hB
  obtain ⟨m₁, hm₁, hA⟩ := hA
  obtain ⟨m₂, hm₂, hB⟩ := hB
  set A := (Matrix.GeneralLinearGroup.map ι.toRingHom g.1).1 with hAdef
  set B := (Matrix.GeneralLinearGroup.map ι.toRingHom g.1)⁻¹.1 with hBdef
  have hAB : A * B = 1 := Units.mul_inv _
  have memH := fun x => GlobalTheory.ClassScalarValue.mem_hLat ι h1 h2 V hL g x
  have memS : ∀ x : Fin V.rank → D.host.E, x ∈ Formalism.L2.Pj.stdLat D.host.E V.rank ↔
      ∀ i Q, Valued.v ((fun j => algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) (x j)) i Q) ≤ 1 := by
    intro x
    rw [← hL, GlobalTheory.ClassScalarValue.mem_hLat ι h1 h2 V hL 1 x]
    simp
  have hsm : ∀ (r : 𝓞 D.host.E) (x : Fin V.rank → D.host.E),
      (fun j => algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) ((r • x) j)) =
        algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) (r : D.host.E) •
          fun j => algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) (x j) :=
    fun r x => funext fun j => map_mul _ (r : D.host.E) (x j)
  refine ⟨m₁ * m₂, Nat.Coprime.mul hm₁ hm₂, ?_, ?_⟩
  · rw [Submodule.smul_le]
    intro r hr x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [memS, hsm]
    rw [memH] at hx
    have ex : (fun j => algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) (x j)) =
        A *ᵥ (B *ᵥ fun j => algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) (x j)) := by
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    have ec : algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) ((a * ((m₁ * m₂ : ℕ) : 𝓞 D.host.E) : 𝓞 D.host.E) : D.host.E) =
        algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) ((a * (m₂ : 𝓞 D.host.E) : 𝓞 D.host.E) : D.host.E) *
          (m₁ : FiniteAdeleRing (𝓞 D.host.E) D.host.E) := by
      push_cast
      ring
    intro i Q
    rw [ec, ex]
    exact val_smul_mulVec_le_one A m₁ hA _ hx _ i Q
  · rw [Submodule.smul_le]
    intro r hr x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [memH, hsm]
    rw [memS] at hx
    have ec : algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) ((a * ((m₁ * m₂ : ℕ) : 𝓞 D.host.E) : 𝓞 D.host.E) : D.host.E) =
        algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) ((a * (m₁ : 𝓞 D.host.E) : 𝓞 D.host.E) : D.host.E) *
          (m₂ : FiniteAdeleRing (𝓞 D.host.E) D.host.E) := by
      push_cast
      ring
    intro i Q
    rw [ec, Matrix.mulVec_smul]
    exact val_smul_mulVec_le_one B m₂ hB _ hx _ i Q
