-- Prove2me | solution 1 for Formalism.MainStatements.RankOne.KD.kDense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:16:52.301578+00:00
-- url     : https://prove2.me/submissions/d7469243-1648-48e6-9137-a4aca872a8b2

import Definitions.hex_67.hex_a1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_ParametricIntegralSmoothness_IntCommute
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Theorems.hex_12.hex_09.Thm_Formalism_MainStatements_RankOne_KD_approx_id
import Theorems.hex_fc.hex_46.Thm_Formalism_MainStatements_RankOne_KD_finAlg_sep
import Theorems.hex_3d.hex_a1.Thm_Formalism_MainStatements_RankOne_KD_dsW_int
import Theorems.hex_74.hex_da.Thm_Formalism_MainStatements_RankOne_KD_fin_of_finAlg
import Theorems.hex_26.hex_79.Thm_CompanionTheory_D_Upq_Sm_continuous_orbit
import Theorems.hex_87.hex_df.Thm_CompanionTheory_D_Upq_Sm_dsW_sub
import Theorems.hex_a3.hex_7a.Thm_CompanionTheory_D_Upq_Sm_ex_mem_of_lie
import Theorems.hex_b0.hex_c1.Thm_CompanionTheory_D_Upq_Sm_repOn_of_conj
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_63.hex_22.Thm_P2M_CompanionTheory_D_Upq_Sm_dsigW_eq__320e841fce93
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply



set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne Formalism.MainStatements.RankOne.KD
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm
open PI.UpqRep
namespace Formalism.MainStatements.RankOne.KD
theorem _root_.solution (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Mat (2 * r + k + 1) → (H →L[ℂ] H)) (hlam : Formalism.QuantumDeterminants.IsHCParam lam) (hσ : IsDSHpk k r ε lam σ) (v : H)
    (hv : v ∈ smoothVecs (k := k) (r := r) σ) (Ws : List (List (Mat (2 * r + k + 1))))
    (hWs : ∀ w ∈ Ws, ∀ X ∈ w, InLieHpk k r X) (e : ℝ) (he : 0 < e) :
    ∃ v' : H, IsKFinHpk (k := k) (r := r) σ v' ∧ (Ws.map fun w => ‖dsigW (k := k) (r := r) σ w (v - v')‖).sum < e := by
  have hKS := CompanionTheory.D.gk.admitted.k_finite_smooth k r ε lam H σ hlam hσ
  obtain ⟨P, ⟨⟨hP, hPJ⟩, -⟩, -, -, ⟨⟨h1, hm⟩, -, -⟩, -, -⟩ := hσ
  have hG : PI.IsMatGroup (UH (Hpk k r)) := PI.QuotSetU.UnitaryGroupMassFormula.unitary_hermitian_group k r
  have h : RepOn (UH (Hpk k r)) σ := repOn_of_conj hP hPJ h1 hm
  set K : Set (Mat (2 * r + k + 1)) := UH (Hpk k r) ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set _) with hKd
  have hUc : IsCompact (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set (Mat (2 * r + k + 1))) := by
    have hcl : IsClosed (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set (Mat (2 * r + k + 1))) := by
      have : (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set (Mat (2 * r + k + 1))) = {a | a * aᴴ = 1} := by
        ext a; exact Matrix.mem_unitaryGroup_iff
      rw [this]
      exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
    have hb : IsCompact (Set.pi univ fun _ : Fin (2 * r + k + 1) => Set.pi univ fun _ : Fin (2 * r + k + 1) =>
        Metric.closedBall (0 : ℂ) 1) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    exact hb.of_isClosed_subset hcl fun a ha i _ j _ => by
      simpa using entry_norm_bound_of_unitary ha i j
  have hK : IsMatGroup K := by
    refine ⟨hG.1.inter hUc.isClosed, ⟨hG.2.1, one_mem _⟩, fun a ha b hb => ⟨hG.2.2.1 a ha.1 b hb.1, mul_mem ha.2 hb.2⟩,
      fun a ha => ⟨⟨(hG.2.2.2 a ha.1).1, ?_⟩, (hG.2.2.2 a ha.1).2⟩⟩
    rw [Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.1 ha.2)]
    exact Unitary.star_mem ha.2
  have hKc : IsCompact K := hUc.inter_left hG.1
  have : CompactSpace (MG K hK) := isCompact_iff_compactSpace.1 hKc
  have : T2Space (MG K hK) := MG.isClosedEmbedding_mat.isEmbedding.t2Space
  have hL : (0 : ℝ) < Ws.length + 1 := by positivity
  have hW : ∀ i : Fin Ws.length, LieW (UH (Hpk k r)) (Ws.get i) :=
    fun i X hX t => ex_mem_of_lie (hWs _ (List.get_mem _ _) X hX) t
  have hj : Continuous fun g : MG K hK => MG.mk hG g.mat g.mem.1 := MG.continuous_iff.2 MG.continuous_mat
  obtain ⟨p, hp, hb⟩ := approx_id (haar : Measure (MG K hK)) _ finAlg_sep
    (F := fun (i : Fin Ws.length) (g : MG K hK) => dsW σ (Ws.get i) (σ g.mat v))
    (fun i => (continuous_orbit (hG := hG) h hv (hW i)).comp hj) (div_pos he hL)
  have hfin : IsKFinHpk (k := k) (r := r) σ (∫ g : MG K hK, p g • σ g.mat v ∂haar) :=
    fin_of_finAlg hG inter_subset_left h hv hp
  refine ⟨_, hfin, ?_⟩
  have hle := List.sum_le_card_nsmul
    (Ws.map fun w' => ‖dsigW (k := k) (r := r) σ w' (v - ∫ g : MG K hK, p g • σ g.mat v ∂haar)‖) (e / (Ws.length + 1)) (by
      intro t ht
      obtain ⟨W, hW', rfl⟩ := List.mem_map.1 ht
      obtain ⟨i, rfl⟩ := List.get_of_mem hW'
      rw [dsigW_eq', dsW_sub h hv (hKS _ hfin) (hW i), dsW_int hG inter_subset_left h hv _ p (hW i)]
      have := (hb i).le
      have e1 : σ (1 : MG K hK).mat v = v := by
        show σ 1 v = v
        rw [h.map_one]; rfl
      simp only [e1] at this
      exact this)
  refine hle.trans_lt ?_
  rw [List.length_map, nsmul_eq_mul, ← mul_div_assoc, div_lt_iff₀ hL]
  nlinarith
end Formalism.MainStatements.RankOne.KD
