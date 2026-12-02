-- Prove2me | solution 1 for P2M_GlobalTheory_TorsionBoundCompare_act___4eef974d86d1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:00:27.199656+00:00
-- url     : https://prove2.me/submissions/f851393a-c64c-460f-9baa-f5e3f19fa19b

import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Mathlib
import Mathlib.Tactic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)
theorem _root_.solution (hO : Function.Injective (algebraMap O LL)) (g : G) :
    ∃ u, inclR πA * sc E u = gR g (inclR πA)  := by
  obtain ⟨e, e₀, hspan, hje, hN⟩ := E.one_e
  have he0 : e₀ ≠ 0 := by
    intro h0
    obtain ⟨e', he', hT⟩ := W.one_line
    have h1 : (⊤ : Submodule O ↥W.one.L.T) = ⊥ := by
      rw [← hspan, h0]; simp
    have hmem : (⟨e', by rw [hT]; exact Submodule.mem_span_singleton_self e'⟩ : ↥W.one.L.T) ∈ (⊥ : Submodule O ↥W.one.L.T) := by
      rw [← h1]; trivial
    exact he' (congrArg Subtype.val (Submodule.mem_bot O |>.mp hmem))
  have hinj : Function.Injective (LinearMap.toSpanSingleton O ↥W.one.L.T e₀) := by
    intro c d hcd
    have h1 : (c - d) • e₀ = 0 := by
      have : c • e₀ = d • e₀ := hcd
      rw [sub_smul, this, sub_self]
    have h2 : (algebraMap O LL (c - d)) • (e₀ : W.one.V) = 0 := by
      have := congrArg Subtype.val h1
      rw [algebraMap_smul LL (c - d) (e₀ : W.one.V)]
      simpa using this
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have := hO (h3.trans (map_zero _).symm)
      exact sub_eq_zero.mp this
    · exact absurd (Subtype.ext h3) he0
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton O ↥W.one.L.T e₀) := by
    intro y
    have : y ∈ Submodule.span O {e₀} := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨c, hc⟩
  have hC : ∀ x y : RW, x ⊗ₜ[O] e₀ = y ⊗ₜ[O] e₀ → x = y := by
    intro x y h
    let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton O ↥W.one.L.T e₀) ⟨hinj, hsurj⟩
    have h1 : ε.symm e₀ = 1 := by
      rw [LinearEquiv.symm_apply_eq]
      exact (one_smul O e₀).symm
    have h' := congrArg (LinearEquiv.lTensor RW ε.symm) h
    simp only [LinearEquiv.lTensor_tmul, h1] at h'
    have h'' := congrArg (TensorProduct.rid O RW) h'
    simpa using h''
  have hA : ∀ a : W.EE, E.jD W.one (a • e) = E.ioE a ⊗ₜ[O] e₀ := by
    intro a
    rw [E.jD_smul, hje, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hB : W.φD W.one e = e := by
    apply E.jD_inj W.one
    rw [E.jD_φ, hje]
    simp [TWmap]
  have hφ : ∀ a : W.EE, E.ioE (W.φE a) = φR (E.ioE a) := by
    intro a
    have h1 : E.jD W.one (W.φD W.one (a • e)) = TWmap φR W.one (E.jD W.one (a • e)) := E.jD_φ _ _
    rw [W.φD_smul, hB, hA, hA] at h1
    apply hC
    simpa [TWmap] using h1
  have hact : ∀ t : ↥W.one.L.T, W.one.actT g t = t := fun t => Subtype.ext (W.one_triv g t)
  have hB' : W.γD W.one (W.resΓ g) e = e := by
    apply E.jD_inj W.one
    rw [E.jD_act, hje]
    simp [TWact, hact]
  have hγ : ∀ a : W.EE, E.ioE (W.γE (W.resΓ g) a) = gR g (E.ioE a) := by
    intro a
    have h1 : E.jD W.one (W.γD W.one (W.resΓ g) (a • e)) = TWact (gR g) W.one g (E.jD W.one (a • e)) := E.jD_act _ _ _
    rw [W.γD_smul, hB', hA, hA] at h1
    apply hC
    simpa [TWact, hact] using h1
  have hx := hγ (algebraMap (LetA O n) W.EE letπ)
  rw [W.γE_ext, E.ioE_ext, E.ioE_ext] at hx
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, W.γ₀ (W.resΓ g) PowerSeries.X = PowerSeries.X * u₀ :=
    PowerSeries.X_dvd_iff.mpr (W.γ₀_X (W.resΓ g)).1
  refine ⟨fun _ => u₀, ?_⟩
  have h2 : letγ (n := n) (W.γ₀ (W.resΓ g)) (letπ : LetA O n) = letπ * (fun _ => u₀) := by
    funext i
    simp [letγ, letπ, hu₀]
  rw [h2, map_mul, map_mul] at hx
  have hπ := E.io_π
  rw [hπ] at hx
  exact hx



