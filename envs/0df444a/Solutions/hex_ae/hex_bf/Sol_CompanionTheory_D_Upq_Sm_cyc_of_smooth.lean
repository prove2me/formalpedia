-- Prove2me | solution 1 for CompanionTheory.D.Upq.Sm.cyc_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:54:41.483218+00:00
-- url     : https://prove2.me/submissions/8254c30a-2f2c-49bc-9ab6-36ff37556322

import Mathlib
import Definitions.hex_36.hex_bc.Def_Formalism_PeriodIntegrals_LowCyc
import Definitions.hex_e4.hex_bd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LowSmooth
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_be.hex_03.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_IntegralMemOfIsClosed
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Theorems.hex_63.hex_22.Thm_P2M_CompanionTheory_D_Upq_Sm_dsigW_eq__320e841fce93
import Theorems.hex_09.hex_bc.Thm_CompanionTheory_D_Upq_Sm_conj_facts
import Theorems.hex_82.hex_06.Thm_CompanionTheory_D_Upq_Sm_apply_mem_orbSpan
import Theorems.hex_a3.hex_7a.Thm_CompanionTheory_D_Upq_Sm_ex_mem_of_lie
import Theorems.hex_b0.hex_2d.Thm_CompanionTheory_D_Upq_Sm_exists_approx
import Theorems.hex_b0.hex_c1.Thm_CompanionTheory_D_Upq_Sm_repOn_of_conj
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Sm
open PI.UpqRep
namespace CompanionTheory.D.Upq.Sm
theorem _root_.solution (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Mat (2 * r + k + 1) → (H →L[ℂ] H)) (w : H) (hσ : IsDSHpk k r ε lam σ) (hw0 : w ≠ 0)
    (hw : w ∈ smoothVecs (k := k) (r := r) σ) :
    ∀ x ∈ smoothVecs (k := k) (r := r) σ, ∀ Ws : List (List (Mat (2 * r + k + 1))),
    (∀ w' ∈ Ws, ∀ Y ∈ w', InLieHpk k r Y) → ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ) (c : Fin N → ℂ) (g : Fin N → Mat (2 * r + k + 1)),
      (∀ i, g i ∈ UH (Hpk k r)) ∧
      (Ws.map fun w' => ‖dsigW (k := k) (r := r) σ w' (x - ∑ i, c i • σ (g i) w)‖).sum < δ := by
  intro x hx Ws hWs δ hδ
  obtain ⟨P, ⟨⟨hP, hPJ⟩, -⟩, -, -, ⟨⟨h1, hm⟩, hiso, -⟩, hirr, -⟩ := hσ
  obtain ⟨hc1, hc2⟩ := conj_facts hP hPJ
  have hG : PI.IsMatGroup (UH (Hpk k r)) := PI.QuotSetU.UnitaryGroupMassFormula.unitary_hermitian_group k r
  have h : RepOn (UH (Hpk k r)) σ := repOn_of_conj hP hPJ h1 hm
  have hiso' : ∀ g ∈ UH (Hpk k r), ∀ v, ‖σ g v‖ = ‖v‖ := fun g hg v => by
    obtain ⟨b, hb, rfl⟩ := hc1 g hg
    exact hiso b hb v
  have hwm : w ∈ orbSpan (UH (Hpk k r)) σ w :=
    Submodule.subset_span ⟨1, h.one_mem, by simp [h.map_one]⟩
  have hd : Dense (orbSpan (UH (Hpk k r)) σ w : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    refine (hirr _ (Submodule.isClosed_topologicalClosure _) fun b hb v hv => ?_).resolve_left
      fun h0 => hw0 ?_
    · exact map_mem_closure (σ (P⁻¹ * b * P)).continuous hv
        fun y hy => apply_mem_orbSpan h (hc2 b hb) hy
    · have := Submodule.le_topologicalClosure _ hwm
      rwa [h0, Submodule.mem_bot] at this
  have hL : (0 : ℝ) < Ws.length + 1 := by positivity
  obtain ⟨y, hy, hxy⟩ := exists_approx hG h hiso' hw hd hx (ι := Fin Ws.length) (W := Ws.get)
    (fun i X hX t => ex_mem_of_lie (hWs _ (List.get_mem _ _) X hX) t) (div_pos hδ hL)
  obtain ⟨N, c, g, hcg⟩ := Submodule.mem_span_set'.1 hy
  choose a ha hag using fun i => (g i).2
  refine ⟨N, c, a, ha, ?_⟩
  have e : ∑ i, c i • σ (a i) w = y := by
    rw [← hcg]
    exact Finset.sum_congr rfl fun i _ => by rw [← hag i]
  rw [e]
  have hle := List.sum_le_card_nsmul
    (Ws.map fun w' => ‖dsigW (k := k) (r := r) σ w' (x - y)‖) (δ / (Ws.length + 1)) (by
      intro t ht
      obtain ⟨W, hW, rfl⟩ := List.mem_map.1 ht
      obtain ⟨i, rfl⟩ := List.get_of_mem hW
      rw [dsigW_eq']
      exact (hxy i).le)
  refine hle.trans_lt ?_
  rw [List.length_map, nsmul_eq_mul, ← mul_div_assoc, div_lt_iff₀ hL]
  nlinarith
end CompanionTheory.D.Upq.Sm
