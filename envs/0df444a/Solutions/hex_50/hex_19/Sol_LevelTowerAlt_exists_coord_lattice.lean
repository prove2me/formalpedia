-- Prove2me | solution 1 for LevelTowerAlt.exists_coord_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:51.599375+00:00
-- url     : https://prove2.me/submissions/1d671bb5-4862-49d0-8cb2-b2ca14c8c596

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RatProductFormulaStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_ff.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelicStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealMulSpanMapStatement
import Definitions.hex_9b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogIdealEqLogAbsNormStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_02.hex_ef.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCoordLattice
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_df.Thm_P2M_GroundTheory_Heights__Heights_card_quotient_eq_absNorm_detIdeal_e8554bb5dd16
import Theorems.hex_ec.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GroundTheory.Heights₂.Heights
variable {L : Type} [Field L] [NumberField L]
namespace LevelTowerAlt
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (𝓞 L) M] [Module.IsTorsionFree (𝓞 L) M]
    (F : Submodule (𝓞 L) M) {n : ℕ} (x : Fin n → M) (hx : ∀ i, x i ∈ F) (hli : LinearIndependent (𝓞 L) x)
    (c : 𝓞 L) (hc : c ≠ 0) (hF : ∀ z ∈ F, c • z ∈ Submodule.span (𝓞 L) (Set.range x)) :
    ∃ E : Submodule (𝓞 L) (Fin n → 𝓞 L), (∀ w, w ∈ E ↔ ∃ z ∈ F, c • z = ∑ k, w k • x k) ∧ detIdeal E ≠ ⊥ ∧
      Ideal.absNorm (Ideal.span {c ^ n}) =
        (Submodule.span (𝓞 L) (Set.range x)).toAddSubgroup.relIndex F.toAddSubgroup * Ideal.absNorm (detIdeal E) := by
  set Φ : (Fin n → 𝓞 L) →ₗ[𝓞 L] M := Fintype.linearCombination (𝓞 L) x with hΦ
  have hΦa : ∀ w, Φ w = ∑ k, w k • x k := fun w => Fintype.linearCombination_apply _ _ _
  have hΦi : Function.Injective Φ := by
    intro a b h
    have h' := Fintype.linearIndependent_iff.1 hli (a - b) (by
      rw [← hΦa, map_sub, h, sub_self])
    funext i
    exact sub_eq_zero.1 (h' i)
  have hrange : Submodule.span (𝓞 L) (Set.range x) = LinearMap.range Φ := by
    rw [hΦ, Fintype.range_linearCombination]
  set ψ : M →ₗ[𝓞 L] M := c • LinearMap.id with hψ
  have hψa : ∀ z, ψ z = c • z := fun z => rfl
  have hψi : Function.Injective ψ := by
    intro a b h
    rw [hψa, hψa] at h
    exact smul_right_injective M hc h
  set E : Submodule (𝓞 L) (Fin n → 𝓞 L) := (F.map ψ).comap Φ with hE
  have hmem : ∀ w, w ∈ E ↔ ∃ z ∈ F, c • z = ∑ k, w k • x k := by
    intro w
    simp only [hE, Submodule.mem_comap, Submodule.mem_map, hψa, hΦa]
  set A : Submodule (𝓞 L) (Fin n → 𝓞 L) :=
    LinearMap.range (c • (1 : Matrix (Fin n) (Fin n) (𝓞 L))).mulVecLin with hA
  have hAmem : ∀ w, w ∈ A ↔ ∃ v, c • v = w := by
    intro w
    simp [hA, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAE : A ≤ E := by
    intro w hw
    obtain ⟨v, rfl⟩ := (hAmem w).1 hw
    rw [hmem]
    refine ⟨Φ v, ?_, ?_⟩
    · rw [hΦa]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hx k)
    · rw [hΦa, Finset.smul_sum]
      simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  have hdet : detIdeal E ≠ ⊥ := by
    intro hb
    have h1 := det_mem_detIdeal E (fun i => c • Pi.single i (1 : 𝓞 L)) (fun i => hAE ((hAmem _).2 ⟨_, rfl⟩))
    rw [hb, Ideal.mem_bot] at h1
    have e1 : Matrix.of (fun i => c • Pi.single i (1 : 𝓞 L)) = c • (1 : Matrix (Fin n) (Fin n) (𝓞 L)) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e1, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h1
    exact pow_ne_zero n hc h1
  refine ⟨E, hmem, hdet, ?_⟩
  have iA : A.toAddSubgroup.index = Ideal.absNorm (Ideal.span {c ^ n}) := by
    rw [Ideal.absNorm_span_singleton]
    have := card_quotient_mulVecLin (K := L) (c • (1 : Matrix (Fin n) (Fin n) (𝓞 L)))
      (by rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; exact pow_ne_zero n hc)
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    exact this
  have iE : E.toAddSubgroup.index = Ideal.absNorm (detIdeal E) := card_quotient_eq_absNorm_detIdeal n E
  have m1 : A.toAddSubgroup.map Φ.toAddMonoidHom =
      (Submodule.span (𝓞 L) (Set.range x)).toAddSubgroup.map ψ.toAddMonoidHom := by
    ext z
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.toAddMonoidHom_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, rfl⟩ := (hAmem w).1 hw
      exact ⟨Φ v, by rw [hrange]; exact ⟨v, rfl⟩, by rw [hψa, map_smul]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [hrange] at hy
      obtain ⟨v, rfl⟩ := hy
      exact ⟨c • v, (hAmem _).2 ⟨v, rfl⟩, by rw [hψa, map_smul]⟩
  have m2 : E.toAddSubgroup.map Φ.toAddMonoidHom = F.toAddSubgroup.map ψ.toAddMonoidHom := by
    ext z
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.toAddMonoidHom_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hy, he⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hw)
      exact ⟨y, hy, he⟩
    · rintro ⟨y, hy, rfl⟩
      have h2 := hF y hy
      rw [hrange] at h2
      obtain ⟨w, hw⟩ := h2
      refine ⟨w, ?_, by rw [hw, hψa]⟩
      exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨y, hy, by rw [hw, hψa]⟩)
  have hrel : A.toAddSubgroup.relIndex E.toAddSubgroup =
      (Submodule.span (𝓞 L) (Set.range x)).toAddSubgroup.relIndex F.toAddSubgroup := by
    rw [← AddSubgroup.relIndex_map_map_of_injective (f := Φ.toAddMonoidHom) _ _ hΦi, m1, m2,
      AddSubgroup.relIndex_map_map_of_injective _ _ hψi]
  rw [← iA, ← AddSubgroup.relIndex_mul_index (show A.toAddSubgroup ≤ E.toAddSubgroup from hAE), hrel, iE]
end LevelTowerAlt
