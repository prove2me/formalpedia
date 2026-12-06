-- Prove2me | solution 1 for GlobalTheory.Mass.RowMean.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:02:57.922557+00:00
-- url     : https://prove2.me/submissions/8ec6190e-21bc-4163-92b9-2d07514d024d

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_f9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibres
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumTransportEquivariant
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProd
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmDataMaximalRealSubfield
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbSumFibreEquiv
import Theorems.hex_4c.hex_9d.Thm_Formalism_HermitianLatticesTheory_isomAct
import Theorems.hex_2e.hex_f4.Thm_GlobalTheory_Mass_RowMean_cyclic_of_genus
import Theorems.hex_06.hex_81.Thm_GlobalTheory_Mass_RowMean_fibre_card
import Theorems.hex_51.hex_b1.Thm_GlobalTheory_Mass_RowMean_orbSum_fibre_equiv
import Theorems.hex_a2.hex_7b.Thm_GlobalTheory_Mass_RowMean_resZ_bijective
import Theorems.hex_d9.hex_58.Thm_GlobalTheory_Mass_StabSplit_latIn_smul
import Theorems.hex_e4.hex_18.Thm_GlobalTheory_Mass_Transp_genus_stable
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace GlobalTheory.Mass.RowMean
section Stabiliser
open GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.StabSplit
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) {T : ℕ} (hT : T.Prime) {z : V} {U : Submodule K V}
  (hz : h z z = -(T : K)) (hU : ∀ v, v ∈ U ↔ h z v = 0)
include hU
end Stabiliser
end GlobalTheory.Mass.RowMean
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.StabSplit
section
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
end
end GlobalTheory.Mass.StabSplit
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowMean
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
theorem solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), Formalism.HermitianLatticesTheory.IsCMUnram K → h.IsSymm → ∀ (T : ℕ) (z : V) (U : Submodule K V), T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → h z z = -(T : K) → U = GlobalTheory.Mass.perp h (Submodule.span K {z}) → GlobalTheory.Mass.PD (GlobalTheory.Mass.hRes h U) → ∀ L₀ : Submodule (𝓞 K) U, GlobalTheory.Mass.IsIntLat (GlobalTheory.Mass.hRes h U) L₀ → Nonempty ((↥(Formalism.HermitianLatticesTheory.dual (GlobalTheory.Mass.hRes h U) L₀) ⧸ L₀.comap (Formalism.HermitianLatticesTheory.dual (GlobalTheory.Mass.hRes h U) L₀).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → ∀ φ : Submodule (𝓞 K) U → ℝ≥0∞, (∀ (s : Formalism.HermitianLatticesTheory.isom (GlobalTheory.Mass.hRes h U)) (M : Submodule (𝓞 K) U), φ (s • M) = φ M) → GlobalTheory.Mass.orbSum (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom h) z) {L : Submodule (𝓞 K) V | Submodule.IsLattice K L ∧ Formalism.HermitianLatticesTheory.IsUnimodular h L ∧ (∀ t : K, t • z ∈ L ↔ t ∈ (1 : Submodule (𝓞 K) K)) ∧ GlobalTheory.Mass.latIn U L ∈ Formalism.HermitianLatticesTheory.genus (GlobalTheory.Mass.hRes h U) L₀} (fun L => φ (GlobalTheory.Mass.latIn U L)) = ((T - 1 : ℕ) : ℝ≥0∞) ^ Formalism.HermitianLatticesTheory.fDeg K * GlobalTheory.Mass.orbSum (Formalism.HermitianLatticesTheory.isom (GlobalTheory.Mass.hRes h U)) (Formalism.HermitianLatticesTheory.genus (GlobalTheory.Mass.hRes h U) L₀) φ := by
  intro K V _ _ _ _ _ _ _ _ h hK hs T z U hT hsp hz hU' hp L₀ hL₀ e φ hφ
  have hU : ∀ v, v ∈ U ↔ h z v = 0 := by
    intro v
    rw [hU', StabSplit.mem_perp]
    refine ⟨fun H => H z (Submodule.mem_span_singleton_self z), fun H x hx => ?_⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, H, smul_zero]
  have hsU : (hRes h U).IsSymm := ⟨fun a b => hs.eq (a : V) (b : V)⟩
  have hn : (hRes h U).Nondegenerate := by
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    constructor <;>
    · intro x hx
      by_contra h0
      have := hp τ x h0
      rw [hx x] at this
      simp at this
  have hπ : ∀ (g : MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom h) z) (L : Submodule (𝓞 K) V),
      latIn U (g • L) = MulEquiv.ofBijective _ (resZ_bijective h hs hT hz hU) g • latIn U L :=
    fun g L => StabSplit.latIn_smul h U g.1 (smul_compl h hU g) L
  have hY := Transp.genus_stable (h := hRes h U) L₀
  rw [← Nat.cast_pow]
  refine orbSum_fibre_equiv (MulEquiv.ofBijective _ (resZ_bijective h hs hT hz hU)) _ _ (latIn U) hπ ?_ hY
    (fun L hL => hL.2.2.2) _ (fun M hM => ?_) φ hφ
  · rintro g L ⟨h1, h2, h3, h4⟩
    have H := Formalism.HermitianLatticesTheory.isomAct (𝓞 K) K V h g.1.1 g.1.2 L
    refine ⟨H.2.2.2.2.2 h1, H.2.2.2.1.2 h2, fun t => ?_, hπ g L ▸ hY _ _ h4⟩
    have hg : g.1.1 z = z := g.2
    rw [← h3]
    constructor
    · rintro ⟨w, hw, e'⟩
      have : w = t • z := g.1.1.injective (by rw [map_smul, hg]; exact e')
      exact this ▸ hw
    · intro hw
      exact ⟨t • z, hw, by change g.1.1 (t • z) = _; rw [map_smul, hg]⟩
  · obtain ⟨hMi, x, hx, g1, g2⟩ := cyclic_of_genus _ hK hsU hn hT hsp L₀ hL₀ e M hM
    rw [← fibre_card h hs hT hz hU hMi hx g1 g2 hK hn hsp]
    congr 1
    ext L
    constructor
    · rintro ⟨⟨h1, h2, h3, -⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3, h4 ▸ hM⟩, h4⟩
