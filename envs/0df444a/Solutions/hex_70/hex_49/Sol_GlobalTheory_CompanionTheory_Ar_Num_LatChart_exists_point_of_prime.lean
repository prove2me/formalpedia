-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatChart.exists_point_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:32:03.293733+00:00
-- url     : https://prove2.me/submissions/867d01ac-36b3-479c-90a1-ce9ad8a4b16a

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}
namespace GlobalTheory.CompanionTheory.Ar.Num.LatChart
theorem _root_.solution {W : Set (Cpt ξ)} (Z : Subalgebra ℤ Ω) (R : Subring Ω) (S : Set Ω)
    (hZR : ∀ z ∈ Z, z ∈ R) (hZreg : ∀ q ∈ W, ∀ z ∈ Z, z ∈ regAt ξ q)
    (hSZ : ∀ s ∈ S, s ∈ Z) (hSinv : ∀ s ∈ S, ∃ u ∈ R, u * s = 1)
    (hloc : ∀ t ∈ R, ∃ s ∈ S, s * t ∈ Z)
    (hpt : ∀ I : Ideal Z, I.IsPrime → ∃ q ∈ W, ∀ s : Z, s ∉ I ↔ unitAt ξ q (s : Ω))
    (P : Ideal R) (hP : P.IsPrime) :
    ∃ q ∈ W, (∀ s ∈ S, unitAt ξ q s) ∧ ∀ t : R, t ∉ P ↔ unitAt ξ q (t : Ω) := by
  let ι : Z →+* R :=
    { toFun := fun z => ⟨z, hZR z z.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  haveI := hP
  obtain ⟨q, hqW, hqu⟩ := hpt (P.comap ι) inferInstance
  have hnot : ∀ s (hs : s ∈ S), (⟨s, hZR s (hSZ s hs)⟩ : R) ∉ P := by
    intro s hs hsP
    obtain ⟨u, hu, hus⟩ := hSinv s hs
    have h1 : (⟨u, hu⟩ : R) * ⟨s, hZR s (hSZ s hs)⟩ = 1 := Subtype.ext hus
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ P.mul_mem_left _ hsP))
  have hSu : ∀ s ∈ S, unitAt ξ q s := fun s hs =>
    (hqu ⟨s, hSZ s hs⟩).1 fun h => hnot s hs h
  refine ⟨q, hqW, hSu, fun t => ?_⟩
  obtain ⟨b, hb, hz⟩ := hloc t t.2
  have hbu := hSu b hb
  have htr : (t : Ω) ∈ regAt ξ q := by
    have e : (t : Ω) = b⁻¹ * (b * t) := by
      rw [← _root_.mul_assoc, inv_mul_cancel₀ hbu.1, _root_.one_mul]
    rw [e]
    exact mul_mem hbu.2.2 (hZreg q hqW _ hz)
  have hιz : ι ⟨_, hz⟩ = ⟨b, hZR b (hSZ b hb)⟩ * t := Subtype.ext rfl
  have hzu := hqu ⟨_, hz⟩
  constructor
  · intro htP
    refine unitAt_of_mul htr hbu.2.1 ?_
    rw [mul_comm]
    refine hzu.1 fun h => ?_
    have h' : ι ⟨_, hz⟩ ∈ P := h
    rw [hιz] at h'
    exact (hP.mem_or_mem h').elim (hnot b hb) htP
  · intro hu htP
    have h1 : ι ⟨_, hz⟩ ∈ P := by
      rw [hιz]
      exact P.mul_mem_left _ htP
    refine hzu.2 ?_ h1
    exact ⟨mul_ne_zero hbu.1 hu.1, mul_mem hbu.2.1 hu.2.1, by
      rw [mul_inv]
      exact mul_mem hbu.2.2 hu.2.2⟩
end GlobalTheory.CompanionTheory.Ar.Num.LatChart
