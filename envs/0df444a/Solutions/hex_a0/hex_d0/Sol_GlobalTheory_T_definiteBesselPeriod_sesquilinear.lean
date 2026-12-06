-- Prove2me | solution 1 for GlobalTheory.T.definiteBesselPeriod_sesquilinear
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:33:16.153267+00:00
-- url     : https://prove2.me/submissions/b7cce8d8-7be6-4882-a9aa-8d83bce83b97

import Mathlib
import Definitions.hex_ae.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBesselPeriodSesquilinear
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_ad.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBesselPeriodSesquilinearStatement
import Theorems.hex_5c.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_isTopRing
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_BesselConvDefinite_convergesDef
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_37.hex_97.Thm_GlobalTheory_Mem_AutSpace_mem_AFs_iff
import Theorems.hex_f9.hex_93.Thm_GlobalTheory_Mem_Th_CuspS_le
import Theorems.hex_83.hex_18.Thm_GlobalTheory_PosLinVec_annihilator_subset_compact
import Theorems.hex_6c.hex_1c.Thm_GlobalTheory_RootExch_ExStruct_mem_Ex_iff
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_RootExch_Mirror_basis_castSucc
import Theorems.hex_2a.hex_a9.Thm_GlobalTheory_RootExch_Mirror_conj_apply
import Theorems.hex_29.hex_6e.Thm_GlobalTheory_RootExch_Mirror_fix_of_isK
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_RootExch_Mirror_hD_basis_e
import Theorems.hex_d1.hex_70.Thm_GlobalTheory_RootExch_Mirror_hD_basis_succ_f
import Theorems.hex_fe.hex_cf.Thm_GlobalTheory_RootExch_Mirror_sum_single
import Theorems.hex_8d.hex_37.Thm_GlobalTheory_RootExch_Mirror_suppAt_of_isK
import Theorems.hex_4f.hex_21.Thm_GlobalTheory_RootExch_PosLinear_eqv_moveL
import Theorems.hex_45.hex_0a.Thm_GlobalTheory_RootExch_PosLinear_eqv_perF
import Theorems.hex_32.hex_68.Thm_GlobalTheory_RootExch_PosLinear_exL_left
import Theorems.hex_6a.hex_19.Thm_GlobalTheory_RootExch_PosLinear_exists_K
import Theorems.hex_e0.hex_7e.Thm_GlobalTheory_RootExch_PosLinear_isAutFun_star
import Theorems.hex_76.hex_6f.Thm_GlobalTheory_RootExch_PosLinear_isK_unique
import Theorems.hex_f5.hex_77.Thm_GlobalTheory_RootExch_PosLinear_isK_zero
import Theorems.hex_86.hex_13.Thm_GlobalTheory_RootExch_PosLinear_isLocallyConstant_of_lvl
import Theorems.hex_6f.hex_c7.Thm_GlobalTheory_RootExch_PosLinear_lvl_exL
import Theorems.hex_b0.hex_d9.Thm_GlobalTheory_RootExch_PosLinear_lvl_moveL
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_RootExch_PosLinear_lvl_perF
import Theorems.hex_c8.hex_ae.Thm_GlobalTheory_RootExch_PosLinear_moveL_smul
import Theorems.hex_cc.hex_59.Thm_GlobalTheory_RootExch_PosLinear_perF_add_left
import Theorems.hex_c3.hex_02.Thm_GlobalTheory_RootExch_PosLinear_perF_add_right
import Theorems.hex_b2.hex_ed.Thm_GlobalTheory_RootExch_PosLinear_perF_indep
import Theorems.hex_28.hex_21.Thm_GlobalTheory_RootExch_PosLinear_perF_smul_left
import Theorems.hex_4d.hex_17.Thm_GlobalTheory_RootExch_PosLinear_perF_smul_right
import Theorems.hex_7f.hex_55.Thm_GlobalTheory_RootExch_PosLinear_period_eq
import Theorems.hex_3d.hex_ca.Thm_GlobalTheory_RootExch_besselDatum_auxiliaryVector_orthogonal_image
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_bd.hex_25.Thm_GlobalTheory_RootExch_dual_perp
import Theorems.hex_52.hex_a8.Thm_GlobalTheory_RootExch_hA_add_right
import Theorems.hex_45.hex_e1.Thm_GlobalTheory_RootExch_hA_herm
import Theorems.hex_97.hex_d7.Thm_GlobalTheory_RootExch_hA_iA
import Theorems.hex_95.hex_ad.Thm_GlobalTheory_RootExch_hA_mt_left
import Theorems.hex_84.hex_92.Thm_GlobalTheory_RootExch_hA_vec_iA
import Theorems.hex_f5.hex_65.Thm_GlobalTheory_RootExch_iA_smul
import Theorems.hex_26.hex_99.Thm_GlobalTheory_RootExch_mem_GfC
import Theorems.hex_be.hex_19.Thm_GlobalTheory_RootExch_mulVec_mul
import Theorems.hex_f2.hex_df.Thm_GlobalTheory_RootExch_suppAt_of_mem_Ex
import Theorems.hex_5c.hex_b7.Thm_GlobalTheory_RootExch_suppAt_of_mem_ExGe
import Theorems.hex_29.hex_21.Thm_GlobalTheory_RootExch_toPos_rTr
import Theorems.hex_d2.hex_58.Thm_GlobalTheory_T_besselDatum_adelicVector_decomposition
import Theorems.hex_de.hex_39.Thm_GlobalTheory_T_mem_besselExchangeGroup_iff_rootExchange
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch.Mirror
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc hD_swap_zero)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem fix_of_ExGe (d : BesselDatum A B ι) {ε : AE D} (he : IsSplitIdem D ε) {p : ℕ} {l : Fin (d.ρ + 1)} (h : l.1 < p)
    {g : GA D B} (hg : g ∈ ExGe d ε p) : g ∈ fixGrp B (vecA B (d.aux l)) := by
  refine (Subgroup.closure_le _).2 (Set.iUnion_subset fun i => Set.iUnion_subset fun hi u hu => ?_) hg
  obtain ⟨t, -, ht⟩ := (GlobalTheory.T.mem_besselExchangeGroup_iff_rootExchange D A B ι d ε he i u).1 (Subgroup.subset_closure hu)
  exact fix_of_isK d (fun e => by rw [e] at h; omega) ht
end GlobalTheory.RootExch.Mirror
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
end GlobalTheory.RootExch
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
end GlobalTheory.RootExch
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
end GlobalTheory.RootExch
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch.Mirror
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc hD_swap_zero)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem mirror : ∀ (D : D7) (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : BesselDatum A B ι) (ψ : AddChar (AF D.host.F) ℂ) (ε : AE D), IsSplitIdem D ε → ∀ (j : Fin d.ρ) (t₀ t : Fin A.rank → AE D) (b₀ k : GA D B), ε • t₀ = t₀ → cA D ε • t = t → IsK B (vecA B (dual d j.succ)) (iA ι t₀) b₀ → IsK B (vecA B (d.e j)) (iA ι t) k → SuppAt ε B k ∧ ∀ b ∈ ExGe d ε (j.1 + 2), b * (b₀ * k * b₀⁻¹) * b⁻¹ ∈ d.N ∧ SuppAt ε B (b * (b₀ * k * b₀⁻¹) * b⁻¹) ∧ d.psiN ψ (b * (b₀ * k * b₀⁻¹) * b⁻¹) = ψ (Algebra.trace (AF D.host.F) (AE D) (incA D d.θ * hA A t₀ t)) := by
  intro D A B ι d ψ ε he j t₀ t b₀ k ht₀ ht hb₀ hk
  have h1 : ε * ε = ε := he.1
  have h2 : ε * cA D ε = 0 := he.2.1
  have h3 : cA D ε * cA D ε = cA D ε := by rw [← RingHom.map_mul, h1]
  have a1 : (ε + cA D ε) * ε = ε := by rw [add_mul, h1, mul_comm, h2, add_zero]
  have a2 : (ε + cA D ε) * cA D ε = cA D ε := by rw [add_mul, h2, h3, zero_add]
  have sk : SuppAt ε B k := suppAt_of_isK (a := cA D ε) hk (by rw [← iA_smul, ht]) a2 (by rw [cA_cA, a1])
  have sb : SuppAt ε B b₀ := suppAt_of_isK (a := ε) hb₀ (by rw [← iA_smul, ht₀]) a1 a2
  refine ⟨sk, fun b hb => ?_⟩
  have sb' := suppAt_of_mem_ExGe hb
  have hn : b * (b₀ * k * b₀⁻¹) * b⁻¹ = (b * b₀) * k * (b * b₀)⁻¹ := by group
  have hfix : ∀ l : Fin d.ρ, l ≤ j → b * b₀ ∈ fixGrp B (vecA B (d.e l)) := by
    intro l hl
    have hl' : l.1 ≤ j.1 := hl
    rw [← basis_castSucc]
    refine mul_mem (fix_of_ExGe d he (by simp; omega) hb) (fix_of_isK d (fun e => ?_) hb₀)
    have := congrArg Fin.val e
    simp at this; omega
  have hact : ∀ x : B.V, B.hD x (d.e j) = 0 → actV B (b * (b₀ * k * b₀⁻¹) * b⁻¹) x =
      vecA B x + hA B ((mt B (b * b₀)⁻¹).mulVec (vecA B x)) (iA ι t) • vecA B (d.e j) := by
    intro x hx
    rw [hn]
    exact conj_apply hk (hfix j le_rfl) (by rw [hA_vec, hx, map_zero])
  refine ⟨Subgroup.subset_closure ⟨fun i => ?_, fun x hx => ?_⟩,
    suppAt_mul (suppAt_mul sb' (suppAt_mul (suppAt_mul sb sk) (suppAt_inv sb))) (suppAt_inv sb'), ?_⟩
  · refine ⟨_, fun l hl => ?_, by rw [hact _ (d.ee i j), ← sum_single]⟩
    split_ifs with h
    · subst h
      rw [show (mt B (b * b₀)⁻¹).mulVec (vecA B (d.e i)) = _ from inv_mem (hfix i hl), hA_vec_iA (d.eA i)]
    · rfl
  · exact ⟨_, by rw [hact _ (hx j), ← sum_single]⟩
  · unfold BesselDatum.psiN BesselDatum.simpleSum
    congr 3
    have e : ∀ i : Fin d.ρ, hA B (actV B (b * (b₀ * k * b₀⁻¹) * b⁻¹) (d.aux i.succ)) (vecA B (d.f i)) =
        if j = i then hA B ((mt B (b * b₀)⁻¹).mulVec (vecA B (d.aux i.succ))) (iA ι t) else 0 := by
      intro i
      rw [hact _ (hD_basis_e d _ j), hA_add, hA_smul, hA_vec, hA_vec, hD_basis_succ_f, d.ef]
      split_ifs <;> simp
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hb' : (mt B b⁻¹).mulVec (vecA B (d.aux j.succ)) = vecA B (d.aux j.succ) :=
      inv_mem (fix_of_ExGe d he (by simp) hb)
    have p1 : hA B (iA ι t) (vecA B (dual d j.succ)) = 0 := by
      rw [← hA_herm, hA_vec_iA (dual_perp d _), map_zero]
    rw [_root_.mul_inv_rev, mulVec_mul, hb', hA_mt_left, inv_inv, hb₀, p1, zero_smul, sub_zero, hA_add_right,
      hA_vec_iA (besselDatum_auxiliaryVector_orthogonal_image d _), zero_add, hA_smul_right, hA_herm, hA_vec, (GlobalTheory.T.besselDatum_adelicVector_decomposition D A B ι d).1, if_pos rfl,
      map_one, mul_one, hA_iA d.isom]
end GlobalTheory.RootExch.Mirror
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unitaryRootExchange_mirror_identity : ∀ (D : D7) (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : BesselDatum A B ι) (ψ : AddChar (AF D.host.F) ℂ) (ε : AE D), IsSplitIdem D ε → ∀ (j : Fin d.ρ) (t₀ t : Fin A.rank → AE D) (b₀ k : GA D B), ε • t₀ = t₀ → cA D ε • t = t → IsK B (vecA B (dual d j.succ)) (iA ι t₀) b₀ → IsK B (vecA B (d.e j)) (iA ι t) k → SuppAt ε B k ∧ ∀ b ∈ ExGe d ε (j.1 + 2), b * (b₀ * k * b₀⁻¹) * b⁻¹ ∈ d.N ∧ SuppAt ε B (b * (b₀ * k * b₀⁻¹) * b⁻¹) ∧ d.psiN ψ (b * (b₀ * k * b₀⁻¹) * b⁻¹) = ψ (Algebra.trace (AF D.host.F) (AE D) (incA D d.θ * hA A t₀ t)) := by
  first | exact @GlobalTheory.RootExch.Mirror.mirror | exact GlobalTheory.RootExch.Mirror.mirror | (intros; apply GlobalTheory.RootExch.Mirror.mirror <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem exch_finite (d : BesselDatum A B ι) {ψ} (hψ : IsStdChar D ψ (-1)) {ε : AE D} (hε : IsSplitIdem D ε) (m)
    {β : GA D B → ℂ} (h1 : Lvl β) (h2 : Eqv d ψ ε β) (i : Fin (d.ρ + 1)) (hi : 1 ≤ i.1)
    (l : List (Fin (d.ρ + 1))) (hl : ∀ j ∈ l, i.1 + 1 ≤ j.1) (g : GA D B) :
    IsLocallyConstant (fun u : d.Ex ε i => exL d ε m l β ((u : GA D B) * g)) ∧
      HasCompactSupport (fun u : d.Ex ε i => exL d ε m l β ((u : GA D B) * g)) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D B
  haveI : IsTopologicalRing (AE D) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.isTopRing
  haveI : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField D.host.F
  obtain ⟨e0⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := D.host.F) (E := D.host.E) (AF D.host.F)
  haveI : T2Space (AE D) := e0.isEmbedding.t2Space
  have hL := lvl_exL d ε m l h1
  refine ⟨isLocallyConstant_of_lvl hL _ (fun u hu => mem_GfC hε (suppAt_of_mem_Ex hu)) g, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin d.ρ, i = j.succ := (Fin.eq_zero_or_eq_succ i).resolve_left (by rintro rfl; simp at hi)
  obtain ⟨U, hU, hk⟩ := hL
  obtain ⟨K, hK, hKk⟩ := exists_K (ι := ι) (cA D ε) (by rw [cA_cA, mul_comm, hε.2.1]) (d.eA j)
  obtain ⟨K₀, hK₀, hK₀k⟩ := exists_K (ι := ι) ε hε.2.1 (dual_perp d j.succ)
  have hmem : ∀ t, K₀ t ∈ d.Ex ε j.succ := fun t =>
    (GlobalTheory.RootExch.ExStruct.mem_Ex_iff D A B ι d ε hε _ _).2 ⟨t.1, t.2, hK₀k t⟩
  have hopen : IsOpen ((fun t => g⁻¹ * K t * g) ⁻¹' (U : Set (GA D B))) := hU.preimage (by fun_prop)
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 hopen
  have h0 : (0 : Fin A.rank → AE D) ∈ V := by
    have : (⟨0, smul_zero _⟩ : {t : Fin A.rank → AE D // cA D ε • t = t}) ∈ Subtype.val ⁻¹' V := by
      rw [hVe]
      have e : K ⟨0, smul_zero _⟩ = 1 := isK_unique (hKk _) (by
        have : iA (A := A) (B := B) ι 0 = 0 := Matrix.mulVec_zero _
        rw [this]; exact isK_zero _)
      simp [e]
    exact this
  obtain ⟨C, hC, hCm⟩ := GlobalTheory.PosLinVec.annihilator_subset_compact D ψ hψ ε hε A d.θ d.θ_ne V (hV.mem_nhds h0)
  have hcl : IsClosed {t : Fin A.rank → AE D | ε • t = t} := isClosed_eq (continuous_const_smul ε) continuous_id
  have hC' : IsCompact ((Subtype.val : {t : Fin A.rank → AE D // ε • t = t} → _) ⁻¹' C) :=
    hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC
  refine HasCompactSupport.intro (hC'.image (f := fun t => (⟨K₀ t, hmem t⟩ : d.Ex ε j.succ))
    (hK₀.subtype_mk _)) fun u hu => ?_
  by_contra hne
  obtain ⟨t₀, ht₀, hu₀⟩ := (GlobalTheory.RootExch.ExStruct.mem_Ex_iff D A B ι d ε hε _ _).1 u.2
  refine hu ⟨⟨t₀, ht₀⟩, hCm t₀ ht₀ fun t htV ht => ?_, Subtype.ext (isK_unique (hK₀k _) hu₀)⟩
  obtain ⟨k1, k2⟩ := GlobalTheory.T.unitaryRootExchange_mirror_identity D A B ι d ψ ε hε j t₀ t u (K ⟨t, ht⟩) ht₀ ht hu₀ (hKk _)
  have e1 := exL_left d ψ ε m h2 (j.1 + 2) _ l hl _ k2 (u * g)
  have hn : (GfC B).Normal := MonoidHom.normal_ker _
  have hU' : g⁻¹ * K ⟨t, ht⟩ * g ∈ U := by
    have : (⟨t, ht⟩ : {t : Fin A.rank → AE D // cA D ε • t = t}) ∈ Subtype.val ⁻¹' V := htV
    rw [hVe] at this
    exact this
  have e2 := hk _ hU' (hn.conj_mem' _ (mem_GfC hε k1) g) (u * g)
  have e3 : (u : GA D B) * g * (g⁻¹ * K ⟨t, ht⟩ * g) = u * K ⟨t, ht⟩ * (u : GA D B)⁻¹ * (u * g) := by
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
  rw [e3, e1] at e2
  exact mul_right_cancel₀ hne (e2.trans (one_mul _).symm)
end GlobalTheory.RootExch.PosLinear
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem exchangeFinite (D : D7) : ExchangeFinite D := by
  intro A B ι P ψ hψ _ μ 𝓕 _ ν 𝓝 hν s hs φ F _ hF _ ε hε hap m _ i hi
  have e : (fun u : P.bes.Ex ε i => P.bes.toPos ε m (i.1 + 1) (P.period ψ μ 𝓕 ν 𝓝 s φ) (rTr B (u : GA D B) F)) =
      fun u : P.bes.Ex ε i => exL P.bes ε m ((List.finRange (P.bes.ρ + 1)).filter fun j => decide (i.1 + 1 ≤ j.1))
        (moveL P (List.finRange P.n) (perF P.bes ψ μ 𝓕 ν 𝓝 s φ F)) ((u : GA D B) * 1) := by
    funext u
    rw [mul_one, ← period_eq]
    exact congrFun (toPos_rTr P.bes ε m (i.1 + 1) _ F) u
  rw [e]
  exact exch_finite P.bes hψ hε m (lvl_moveL P _ (lvl_perF _ _ _ _ _ _ _ _ hF))
    (eqv_moveL P ψ _ (fun a _ => hap a) (eqv_perF _ hψ μ 𝓕 hν hs φ hF ε)) i hi _
    (fun j hj => of_decide_eq_true (List.mem_filter.1 hj).2) 1
end GlobalTheory.RootExch.PosLinear
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem exL_add (d : BesselDatum A B ι) {ψ} (hψ : IsStdChar D ψ (-1)) {ε : AE D} (hε : IsSplitIdem D ε) (m)
    (hm : ∀ i, (m i).IsHaarMeasure) {β β' : GA D B → ℂ} (h1 : Lvl β) (h2 : Eqv d ψ ε β) (h1' : Lvl β')
    (h2' : Eqv d ψ ε β') (l : List (Fin (d.ρ + 1))) (hl : ∀ j ∈ l, 1 ≤ j.1) (hs : l.Pairwise (· < ·)) :
    exL d ε m l (β + β') = exL d ε m l β + exL d ε m l β' := by
  obtain ⟨_, _, _, _, _, _, _⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D B
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext g
    show ∫ u, exL d ε m l (β + β') ((u : GA D B) * g) ∂(m i) =
      ∫ u, exL d ε m l β ((u : GA D B) * g) ∂(m i) + ∫ u, exL d ε m l β' ((u : GA D B) * g) ∂(m i)
    have hi := hl i List.mem_cons_self
    have hj : ∀ j ∈ l, i.1 + 1 ≤ j.1 := fun j hj => (List.pairwise_cons.1 hs).1 j hj
    obtain ⟨a1, a2⟩ := exch_finite d hψ hε m h1 h2 i hi l hj g
    obtain ⟨b1, b2⟩ := exch_finite d hψ hε m h1' h2' i hi l hj g
    haveI := hm i
    rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (List.pairwise_cons.1 hs).2,
      ← integral_add (a1.continuous.integrable_of_hasCompactSupport a2) (b1.continuous.integrable_of_hasCompactSupport b2)]
    rfl
end GlobalTheory.RootExch.PosLinear
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem moveL_add (P : PosDatum A B ι) {ψ} (hψ : IsStdChar D ψ (-1)) {β β' : GA D B → ℂ} (h1 : Lvl β)
    (h2 : ∀ ε, Eqv P.bes ψ ε β) (h1' : Lvl β') (h2' : ∀ ε, Eqv P.bes ψ ε β') (l : List (Fin P.n)) (hl : l.Nodup) :
    moveL P l (β + β') = moveL P l β + moveL P l β' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show toPosF P.bes (P.ε a) (P.m a) (P.p a) (moveL P l (β + β')) =
      toPosF P.bes (P.ε a) (P.m a) (P.p a) (moveL P l β) + toPosF P.bes (P.ε a) (P.m a) (P.p a) (moveL P l β')
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have hap : ∀ b ∈ l, (P.ε a + cA D (P.ε a)) * (P.ε b + cA D (P.ε b)) = 0 := fun b hb =>
      P.apart a b fun e => ha (e ▸ hb)
    rw [ih hl']
    refine exL_add P.bes hψ (P.split a) (P.m a) (P.haar a) (lvl_moveL P l h1) (eqv_moveL P ψ l hap (h2 _))
      (lvl_moveL P l h1') (eqv_moveL P ψ l hap (h2' _)) _ (fun j hj => ?_) ((List.pairwise_lt_finRange _).filter _)
    exact (P.one_le a).trans (of_decide_eq_true (List.mem_filter.1 hj).2)
end GlobalTheory.RootExch.PosLinear
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem rTr_one (F : GA D B → ℂ) : rTr B 1 F = F := by funext x; simp only [rTr, mul_one]
end GlobalTheory.RootExch
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem period_eq' (P : PosDatum A B ι) (ψ μ 𝓕 ν 𝓝 s φ) (F : GA D B → ℂ) :
    P.period ψ μ 𝓕 ν 𝓝 s φ F = moveL P (List.finRange P.n) (perF P.bes ψ μ 𝓕 ν 𝓝 s φ F) 1 := by
  rw [← period_eq]
  simp only [rTr_one]
end GlobalTheory.RootExch.PosLinear
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem posLin : ∀ D : D7, PosLin D := by
  intro D
  refine ⟨GlobalTheory.BesselConvDefinite.convergesDef D, exchangeFinite D, fun θ hθ ψ hψ A B ι P hA hd => ?_⟩
  by_cases hex : ∃ μ 𝓕 ν 𝓝, ∃ s : GA D A → GA D B, IsVolPair D A μ 𝓕 ∧ P.bes.IsUnitPair ν 𝓝 ∧ ∀ h, EmbRel B A ι (s h) h
  swap
  · exact ⟨0, fun μ 𝓕 hμ ν 𝓝 hν s hs => absurd ⟨μ, 𝓕, ν, 𝓝, s, hμ, hν, hs⟩ hex⟩
  obtain ⟨μ, 𝓕, ν, 𝓝, s, hμ, hν, hs⟩ := hex
  have a1 : ∀ φ : AFs θ A, IsAutFun A fun g => star (φ.1 g) := fun φ =>
    isAutFun_star ((GlobalTheory.Mem.AutSpace.mem_AFs_iff D θ hθ A φ.1).1 φ.2).toIsAutFun
  have a2 : ∀ F : CuspS θ B, IsAutFun B F.1 := fun F =>
    ((GlobalTheory.Mem.AutSpace.mem_AFs_iff D θ hθ B F.1).1 (CuspS_le θ B F.2)).toIsAutFun
  have cv : ∀ (φ : AFs θ A) (F : CuspS θ B), P.bes.Converges ψ μ 𝓕 ν 𝓝 s (fun g => star (φ.1 g)) F.1 := fun φ F =>
    GlobalTheory.BesselConvDefinite.convergesDef D A B ι P.bes ψ hψ.1 hA hd μ 𝓕 hμ ν 𝓝 hν s hs _ _ (a1 φ) (a2 F)
  have ad : ∀ φ φ' (F F' : CuspS θ B), moveL P (List.finRange P.n)
      (perF P.bes ψ μ 𝓕 ν 𝓝 s φ F.1 + perF P.bes ψ μ 𝓕 ν 𝓝 s φ' F'.1) =
      moveL P (List.finRange P.n) (perF P.bes ψ μ 𝓕 ν 𝓝 s φ F.1) +
        moveL P (List.finRange P.n) (perF P.bes ψ μ 𝓕 ν 𝓝 s φ' F'.1) := fun φ φ' F F' =>
    moveL_add P hψ (lvl_perF _ _ _ _ _ _ _ _ (a2 F)) (eqv_perF _ hψ μ 𝓕 hν hs φ (a2 F))
      (lvl_perF _ _ _ _ _ _ _ _ (a2 F')) (eqv_perF _ hψ μ 𝓕 hν hs φ' (a2 F')) _ (List.nodup_finRange _)
  refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun (φ : AFs θ A) (F : CuspS θ B) =>
      moveL P (List.finRange P.n) (perF P.bes ψ μ 𝓕 ν 𝓝 s (fun g => star (φ.1 g)) F.1) 1)
    (fun φ φ' F => ?_) (fun c φ F => ?_) (fun φ F F' => ?_) (fun c φ F => ?_),
    fun μ' 𝓕' hμ' ν' 𝓝' hν' s' hs' φ F => ?_⟩
  · have e : (fun g => star ((φ + φ').1 g)) = (fun g => star (φ.1 g)) + fun g => star (φ'.1 g) :=
      funext fun g => star_add _ _
    rw [e, perF_add_left _ (cv φ F) (cv φ' F), ad]
    rfl
  · have e : (fun g => star ((c • φ).1 g)) = starRingEnd ℂ c • fun g => star (φ.1 g) :=
      funext fun g => star_mul' _ _
    rw [e, perF_smul_left, moveL_smul]
    rfl
  · rw [Submodule.coe_add, perF_add_right _ hψ.1 hν (a2 F) (a2 F') (cv φ F) (cv φ F'), ad]
    rfl
  · rw [Submodule.coe_smul, perF_smul_right, moveL_smul]
    rfl
  · rw [period_eq', perF_indep P.bes hψ hA hμ hμ' hν hν' hs hs' (a1 φ) (a2 F)]
    rfl
end GlobalTheory.RootExch.PosLinear
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, PosLin D := by
  first | exact @GlobalTheory.RootExch.PosLinear.posLin | exact GlobalTheory.RootExch.PosLinear.posLin | (intros; apply GlobalTheory.RootExch.PosLinear.posLin <;> assumption)
