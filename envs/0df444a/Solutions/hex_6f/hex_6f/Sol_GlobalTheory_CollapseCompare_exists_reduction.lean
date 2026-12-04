-- Prove2me | solution 1 for GlobalTheory.CollapseCompare.exists_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:40:43.913417+00:00
-- url     : https://prove2.me/submissions/01588239-6fff-49cb-a0f3-85c33b5f0b96

import Mathlib
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_3d.hex_e4.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_FlatOmegaSeries
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCompBlocks
import Definitions.hex_82.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemNormalizerOfTri
import Definitions.hex_0a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulFrameMulFrameInvApply
import Definitions.hex_dc.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoreIffCollapsesWith
import Theorems.hex_9c.hex_fe.Thm_GlobalTheory_CollapseCompare_Adapted_mem_N
import Theorems.hex_21.hex_bb.Thm_GlobalTheory_CollapseCompare_Adapted_inv
import Theorems.hex_ed.hex_2c.Thm_GlobalTheory_CollapseCompare_Adapted_conj_mem_R
import Theorems.hex_dd.hex_57.Thm_GlobalTheory_CollapseCompare_Adapted_exists_map_volN
import Theorems.hex_1c.hex_d4.Thm_GlobalTheory_CollapseCompare_Adapted_isQuotInt_iff
import Theorems.hex_2f.hex_c5.Thm_GlobalTheory_CollapseCompare_adapted_frame
import Theorems.hex_35.hex_ba.Thm_GlobalTheory_CollapseCompare_simpleSum_frame
import Theorems.hex_22.hex_1f.Thm_GlobalTheory_CollapseCompare_exists_rescaled
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8f.hex_8c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FlatOmegaSeries_oneCoset_iff
import Theorems.hex_f8.hex_04.Thm_GlobalTheory_RootEx_Radical_Uni_inv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c3.hex_73.Thm_GlobalTheory_StepData_mem_Cgrp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_StepData_mem_stabLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.IndefiniteRowSideFullHecke.FlatOmegaSeries
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CollapseCompare
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
open GlobalTheory.IndefiniteRowSideFullHecke.HalfPowerSpherical (frame)
variable [MeasurableSpace k] [BorelSpace k]
namespace GlobalTheory.CollapseCompare
theorem _root_.solution (β : kˣ) (ν ν₀ : Measure k) [ν.IsAddHaarMeasure] [ν₀.IsAddHaarMeasure]
    (ψ : AddChar k Circle) (μ : kˣ →* ℂˣ) (J : Subgroup (GL (n ⊕ Fin c) k)) (lam : J →* ℂˣ)
    (bas : GL (n ⊕ Fin c) k) {Φ : Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k → ℂ} (hΦ : Φ ∈ SB _)
    (h1 : HasTargetType μ J lam Φ) (h2 : OneCoset ψ ν μ Φ J) :
    ∃ (t : GL (n ⊕ Fin c) k) (r : ℝ≥0), ∃ Φ₀ ∈ SB (Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k), Adapted t ∧ r ≠ 0 ∧
      HasTargetType μ (cjJ t J) (cjLam t lam) Φ₀ ∧ OneCoset (ψ.mulShift (β : k)) ν₀ μ Φ₀ (cjJ t J) ∧
      (∀ m : Measure (GL n k), IndefiniteRowSideFullHecke.FramePositiveSum.rescale ν₀ (t⁻¹ * bas) m = r⁻¹ • IndefiniteRowSideFullHecke.FramePositiveSum.rescale ν bas m) ∧
      ∀ (μX : Measure (GL n k)) (μG : Measure (GL (n ⊕ Fin c) k)) (κ : ℝ),
        Core ν₀ (r⁻¹ • μX) (μG.map (cjG t).symm) (cjJ t J) (t⁻¹ * bas) (ψ.mulShift (β : k)) μ (cjLam t lam) Φ₀ κ →
        Core ν μX μG J bas ψ μ lam Φ κ := by
  set t : GL (n ⊕ Fin c) k := frame n c fun i => 1⁻¹ * β⁻¹ ^ i with hdef
  have ht : Adapted t := adapted_frame _
  obtain ⟨r, hr, hI, hV⟩ := ht.exists_map_volN ν ν₀
  obtain ⟨Φ₀, hΦ₀, hfl, hom⟩ := exists_rescaled β ν ν₀ hdef hΦ
  have v1 := hV (stabLat bas) (stabLat (t⁻¹ * bas)) fun u _ => by simp [mem_stabLat, mul_assoc]
  have v2 := hV (Cgrp J 1) (Cgrp (cjJ t J) 1) fun u hu => by
    simp only [mem_Cgrp, inv_one, one_mul, mul_one]
    exact ⟨fun h => ⟨ht.conj_mem_R h.1, h.2⟩, fun h => ⟨Subgroup.mem_sup_right hu, h.2⟩⟩
  refine ⟨t, r, Φ₀, hΦ₀, ht, hr, fun j => hom μ j _ (h1 ⟨_, j.2⟩), ?_, fun m => ?_, fun μX μG κ H => ?_⟩
  · rw [oneCoset_iff] at h2 ⊢
    intro h hh
    rw [hfl] at hh
    obtain ⟨x, hx, j, hj, e⟩ := h2 _ hh
    refine ⟨_, ht.inv.conj_mem_R hx, t⁻¹ * j * t, ?_, ?_⟩
    · change t * _ * t⁻¹ ∈ J
      simpa [mul_assoc] using hj
    · rw [show t⁻¹ * x * t⁻¹⁻¹ * (t⁻¹ * j * t) = t⁻¹ * (x * j) * t by group, ← e]; group
  · rw [IndefiniteRowSideFullHecke.FramePositiveSum.rescale, IndefiniteRowSideFullHecke.FramePositiveSum.rescale, v1, ENNReal.smul_def, smul_smul, ENNReal.coe_inv hr,
      ENNReal.mul_inv (Or.inl (by simpa using hr)) (Or.inl ENNReal.coe_ne_top)]
  intro V' V A _ _ _ _ _ _ π σ θ b hθ hb φ v hv f hf Ξ hΞ z
  rw [← ht.isQuotInt_iff hr hI]
  refine H V' V A π (σ.comp (MulAut.conj t).toMonoidHom) θ b hθ ⟨fun φ g hg a => ?_, fun g φ a => ?_⟩ φ v
    (fun j => hv ⟨_, j.2⟩) _ (fun h Ψ e => hf _ Ψ (e.trans (hfl ψ μ h))) Ξ ?_ z
  · have := hb.1 φ _ (ht.mem_N.2 hg) a
    rw [simpleSum_frame] at this
    exact this
  · have := hb.2 g φ a
    rw [← ht.comm g] at this
    exact this
  · rw [hΞ]
    funext x
    have hr' : ((r : ℝ≥0∞)).toReal ≠ 0 := by simpa using hr
    simp only [xi, hfl, volNat, v1, v2, ENNReal.toReal_mul, mul_div_mul_left _ _ hr', mul_one, mul_inv_cancel]
end GlobalTheory.CollapseCompare
