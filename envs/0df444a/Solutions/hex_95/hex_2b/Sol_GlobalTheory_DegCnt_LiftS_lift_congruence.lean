-- Prove2me | solution 1 for GlobalTheory.DegCnt.LiftS.lift_congruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:30:49.862823+00:00
-- url     : https://prove2.me/submissions/5c6064fd-526b-4016-9ec6-5627a1387673

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormCongruenceLiftSmallGroup
import Theorems.hex_1f.hex_3c.Thm_GlobalTheory_DegCnt_LiftS_e_mem_Xa
import Theorems.hex_df.hex_34.Thm_GlobalTheory_DegCnt_LiftS_isotropicSpan_le_jointSpan_left
import Theorems.hex_b3.hex_97.Thm_GlobalTheory_DegCnt_LiftS_isotropicSpan_le_jointSpan_right
import Theorems.hex_1c.hex_26.Thm_GlobalTheory_DegCnt_LiftS_lastVector_mem_jointSpan_left
import Theorems.hex_41.hex_b4.Thm_GlobalTheory_DegCnt_LiftS_mem_line
import Theorems.hex_9c.hex_9a.Thm_GlobalTheory_DegCnt_LiftS_mem_Pst
import Theorems.hex_97.hex_78.Thm_GlobalTheory_DegCnt_LiftS_hermFramePairNormalForm_smul_frame_mem_referenceLattice
import Theorems.hex_e4.hex_f7.Thm_GlobalTheory_DegCnt_LiftS_hermFramePairNormalForm_anisotropic_mem_referenceLattice
import Theorems.hex_27.hex_78.Thm_GlobalTheory_DegCnt_LiftS_normalForm_baseLattice_le_dualSpan_sup_line
import Theorems.hex_84.hex_fe.Thm_GlobalTheory_DegCnt_LiftS_symm_mem
import Theorems.hex_2d.hex_a7.Thm_GlobalTheory_DegCnt_LiftS_exists_lift
import Theorems.hex_ab.hex_7f.Thm_GlobalTheory_DegCnt_LiftS_dual_congr
import Theorems.hex_2b.hex_98.Thm_Formalism_HermitianLatticeCounting_P_e_mem_Xa
import Theorems.hex_46.hex_8f.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_left
import Theorems.hex_67.hex_0e.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_right
import Theorems.hex_8e.hex_08.Thm_Formalism_HermitianLatticeCounting_P_lastVector_mem_jointSpan_left
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_hermFramePairNormalForm_geometry_summary
import Theorems.hex_4c.hex_94.Thm_GlobalTheory_UnipStab_mem_R
import Theorems.hex_c0.hex_04.Thm_GlobalTheory_UnipStab_pow_eq_zero
import Theorems.hex_05.hex_bb.Thm_GlobalTheory_UnipStab_sub_mem_II
import Theorems.hex_33.hex_42.Thm_GlobalTheory_UnipStab_symm_mem
import Theorems.hex_fe.hex_70.Thm_GlobalTheory_exists_integer_add_star_eq_one_of_isCMUnram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
namespace GlobalTheory.DegCnt.LiftS
section Ideals
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Ideals
section Abstract
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
end Abstract
section Flag
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
end Flag
section Conc
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
end Conc
section Lat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} (N : NF H r)
end Lat
section Main
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
end Main
private theorem smul_e_castSucc_mem_P0_of_lt_j {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
    (N : NF H r) (a : Fin r) (ha : a.val < N.j) {t : K} (ht : t ∈ N.aa a) :
    t • N.F'.e a.castSucc ∈ N.P0 := by
  unfold NF.P0
  apply Submodule.mem_sup_left
  apply Submodule.mem_sup_left
  apply Submodule.mem_sup_right
  exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha (mem_line _ ht))
private theorem symm_smul_e_castSucc_mem_P0_inf_of_unipotent {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
    (N : NF H r) (𝔫 : Ideal (𝓞 K)) (s : V ≃ₗ[K] V)
    (hun : ((s : V →ₗ[K] V) - 1) ^ (2 * r + 1) = 0) (hc : ∀ x ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'),
      s x - x ∈ (Ideal.span {(N.T : 𝓞 K)} * 𝔫) • (N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'))) :
    ∀ b : Fin r, ∀ t ∈ N.aa b, s.symm (t • N.F.e b.castSucc) ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F') := by
  intro b t ht
  refine symm_mem s (2 * r + 1) hun _ (fun x hx => Submodule.smul_le_right (hc x hx)) ?_
  exact Submodule.mem_inf.2 ⟨hermFramePairNormalForm_smul_frame_mem_referenceLattice N b ht, (Submodule.restrictScalars_mem _ _ _).2
    (Submodule.smul_mem _ t (isotropicSpan_le_jointSpan_left N (e_mem_Xa N.F b b.isLt)))⟩
private theorem exists_mem_smul_P0_T_smul_eq_sub_z {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
    (N : NF H r) (𝔫 : Ideal (𝓞 K)) (s : V ≃ₗ[K] V) (hc : ∀ x ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'),
      s x - x ∈ (Ideal.span {(N.T : 𝓞 K)} * 𝔫) • (N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'))) :
    ∃ h' ∈ 𝔫 • N.P0, ((N.T : ℕ) : K) • h' = s N.F.z - N.F.z := by
  have hzQ : N.F.z ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F') :=
    Submodule.mem_inf.2 ⟨hermFramePairNormalForm_anisotropic_mem_referenceLattice N, (Submodule.restrictScalars_mem _ _ _).2 (lastVector_mem_jointSpan_left N)⟩
  have hz := hc N.F.z hzQ
  rw [Submodule.mul_smul, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hz
  obtain ⟨h', hh'Q, eh0⟩ := hz
  refine ⟨h', Submodule.smul_mono le_rfl inf_le_left hh'Q, ?_⟩
  rw [← eh0, ← algebraMap_smul K (N.T : 𝓞 K) h', map_natCast]
private theorem sub_mem_smul_P0_of_congr_T_mul {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
    (N : NF H r) (𝔫 : Ideal (𝓞 K)) (s : V ≃ₗ[K] V) (hc : ∀ x ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'),
      s x - x ∈ (Ideal.span {(N.T : 𝓞 K)} * 𝔫) • (N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'))) :
    ∀ x ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'), s x - x ∈ 𝔫 • N.P0 := by
  intro x hx
  have h1 := hc x hx
  rw [Submodule.mul_smul] at h1
  exact Submodule.smul_mono le_rfl inf_le_left (Submodule.smul_le_right h1)
private theorem lift_congruence_lemma_6 {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
    (N : NF H r) (𝔫 : Ideal (𝓞 K))
    (hn : ∀ x ∈ 𝔫, ∃ y ∈ 𝔫, (y : K) = star (x : K)) (τ : 𝓞 K) (s s' : V ≃ₗ[K] V)
    (hF : ∀ x y, H.B (s x) (s y) = H.B x y) (hun : ((s : V →ₗ[K] V) - 1) ^ (2 * r + 1) = 0) (hc : ∀ x ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'),
      s x - x ∈ (Ideal.span {(N.T : 𝓞 K)} * 𝔫) • (N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F')))
    (hs'I : ∀ y ∈ N.Ist, s' y = trans H (s N.F.z - N.F.z) N.F.z N.T τ (qI N (s y)))
    (a : Fin r) (ha : N.j ≤ a.val) (t : K) (ht : t ∈ ipow N.𝔡 ((r : ℤ) - a.val)) :
    s' (t • N.ist a) - t • N.ist a ∈ 𝔫 • N.P0 := by
  have hzQ : N.F.z ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F') :=
    Submodule.mem_inf.2 ⟨hermFramePairNormalForm_anisotropic_mem_referenceLattice N, (Submodule.restrictScalars_mem _ _ _).2 (lastVector_mem_jointSpan_left N)⟩
  obtain ⟨h', hh', eh⟩ := exists_mem_smul_P0_T_smul_eq_sub_z N 𝔫 s hc
  have hxI : t • N.ist a ∈ N.Ist := by
    unfold NF.Ist
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨a, ha, rfl⟩)
  rw [hs'I _ hxI]
  exact dual_congr N 𝔫 hn τ s hF _ (symm_smul_e_castSucc_mem_P0_inf_of_unipotent N 𝔫 s hun hc) hzQ
    (sub_mem_smul_P0_of_congr_T_mul N 𝔫 s hc) h' hh' eh _ (mem_Pst N a ha ht) hxI
private theorem sub_mem_smul_P0_of_eqOn_V0 {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
    (N : NF H r) (𝔫 : Ideal (𝓞 K)) (s s' : V ≃ₗ[K] V) (hc : ∀ x ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'),
      s x - x ∈ (Ideal.span {(N.T : 𝓞 K)} * 𝔫) • (N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F')))
    (hs'V : ∀ y ∈ V0 N.F N.F', s' y = s y) (x : V) (hV : x ∈ V0 N.F N.F') (hP : x ∈ N.P0) :
    s' x - x ∈ 𝔫 • N.P0 := by
  rw [hs'V x hV]
  exact sub_mem_smul_P0_of_congr_T_mul N 𝔫 s hc x (Submodule.mem_inf.2 ⟨hP, (Submodule.restrictScalars_mem _ _ _).2 hV⟩)
private theorem lift_congruence_lemma {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
    (N : NF H r) (𝔫 : Ideal (𝓞 K))
    (hn : ∀ x ∈ 𝔫, ∃ y ∈ 𝔫, (y : K) = star (x : K)) (τ : 𝓞 K) (s s' : V ≃ₗ[K] V)
    (hF : ∀ x y, H.B (s x) (s y) = H.B x y) (hun : ((s : V →ₗ[K] V) - 1) ^ (2 * r + 1) = 0) (hc : ∀ x ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'),
      s x - x ∈ (Ideal.span {(N.T : 𝓞 K)} * 𝔫) • (N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F')))
    (hs'V : ∀ y ∈ V0 N.F N.F', s' y = s y)
    (hs'I : ∀ y ∈ N.Ist, s' y = trans H (s N.F.z - N.F.z) N.F.z N.T τ (qI N (s y))) :
    N.P0 ≤ (𝔫 • N.P0).comap (((s' : V →ₗ[K] V) - LinearMap.id).restrictScalars (𝓞 K)) := by
  apply normalForm_baseLattice_le_dualSpan_sup_line N
  · intro a t ht
    exact sub_mem_smul_P0_of_eqOn_V0 N 𝔫 s s' hc hs'V _
      (Submodule.smul_mem _ t (isotropicSpan_le_jointSpan_left N (e_mem_Xa N.F a a.isLt))) (hermFramePairNormalForm_smul_frame_mem_referenceLattice N a ht)
  · intro a ha t ht
    exact sub_mem_smul_P0_of_eqOn_V0 N 𝔫 s s' hc hs'V _
      (Submodule.smul_mem _ t (isotropicSpan_le_jointSpan_right N (e_mem_Xa N.F' a a.isLt))) (smul_e_castSucc_mem_P0_of_lt_j N a ha ht)
  · intro t ht
    obtain ⟨m, rfl⟩ := Submodule.mem_one.1 ht
    refine sub_mem_smul_P0_of_eqOn_V0 N 𝔫 s s' hc hs'V _ (Submodule.smul_mem _ _ (lastVector_mem_jointSpan_left N)) ?_
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ m (hermFramePairNormalForm_anisotropic_mem_referenceLattice N)
  · intro a ha t ht
    exact lift_congruence_lemma_6 N 𝔫 hn τ s s' hF hun hc hs'I a ha t ht
end GlobalTheory.DegCnt.LiftS
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.LiftS
namespace GlobalTheory.DegCnt.LiftS
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ 𝔫 : Ideal (𝓞 K), (∀ x ∈ 𝔫, ∃ y ∈ 𝔫, (y : K) = star (x : K)) → ∀ s ∈ N.R, (∀ x ∈ N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'), s x - x ∈ (Ideal.span {(N.T : 𝓞 K)} * 𝔫) • (N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F'))) → ∃ s' ∈ N.Rs, (∀ y ∈ V0 N.F N.F', s' y = s y) ∧ ∀ x ∈ N.P0, s' x - x ∈ 𝔫 • N.P0 := by
  intro K V _ _ _ _ _ _ _ _ H hK r N 𝔫 hn s hs hc
  obtain ⟨hNF, -, hcompl, -, -, -, -, -, -, -, -, hPi⟩ := GlobalTheory.T.hermFramePairNormalForm_geometry_summary K V H hK r N
  obtain ⟨⟨-, -, -, -, h0, -⟩, -⟩ := hNF
  obtain ⟨τ, hτ⟩ := GlobalTheory.exists_integer_add_star_eq_one_of_isCMUnram K hK
  have hsR := (GlobalTheory.UnipStab.mem_R N s).1 hs
  have htop : N.Wt ⊔ (V0 N.F N.F' ⊔ N.Ist) = ⊤ := by rw [← hPi]; exact hcompl.sup_eq_top
  have hU' : ∀ y ∈ uPerp N.F N.F', s.symm y - y ∈ II N.F N.F' := fun y hy =>
    GlobalTheory.UnipStab.sub_mem_II N (N.R.inv_mem hs) hy
  obtain ⟨s', hs'R, hs'V, hs'I⟩ := exists_lift N h0 htop (τ : K) hτ s hsR.1 hsR.2
    (fun y hy => GlobalTheory.UnipStab.sub_mem_II N hs hy) hU'
  refine ⟨s', hs'R, hs'V, fun x hx => ?_⟩
  have h7 := lift_congruence_lemma N 𝔫 hn τ s s' hsR.1.1 (GlobalTheory.UnipStab.pow_eq_zero hsR.1) hc hs'V hs'I hx
  exact h7
end GlobalTheory.DegCnt.LiftS
